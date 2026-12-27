import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2470909 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13422420040) (lf 155653) (lf 155653)) (lf 97318121824393) (lf 1695943) (lf 508966138500743216)) (node (lf 1302663) (lf 132503030849705) (lf 15101272217) (lf 1157564759124345024)) (node (lf 396330512580509704) (lf 69823350956091) (lf 9445746397716005126304) (lf 3178833)) (node (lf 53330676293649) (lf 1468220762757857351) (lf 1925227) (lf 125355600674856))) (node (node (node (lf 4630585349) (lf 15436734566) (lf 4630585349) (lf 4630585349)) (lf 129204227498147) (lf 123709085556937) (lf 679987)) (node (lf 11879587985) (lf 3959873587) (lf 6510321755) (lf 3293449)) (node (lf 10404369013426501148690) (lf 106115691405495) (lf 486445941139456036) (lf 3309935)) (node (lf 11208532131) (lf 3837319128084159954952) (lf 68727060930637) (lf 16107536496))) (node (node (node (lf 1630343) (lf 138553498501216) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 14765719748) (lf 8255135803)) (node (lf 172051) (lf 34088551759894) (lf 69825498701915) (lf 3195163)) (node (lf 2080595991) (lf 9371810785588751483038) (lf 1908841) (lf 15033491552)) (node (lf 125905424130181) (lf 1794253) (lf 139104127590605) (lf 105565599039546))) (node (node (lf 92919001391241) (lf 8781505959783715651750) (lf 53332287348809) (lf 69827176415294)) (node (lf 10256777044239291965458) (lf 549473243359494186) (lf 9371954918371161129118) (lf 3277119)) (node (lf 1318945) (lf 1630403) (lf 7584161833) (lf 123155503644696)) (node (lf 100617059377319) (lf 7315496973) (lf 110621361574202983892762670) (lf 117660629778496)))) (node (node (node (node (lf 1204357) (lf 125357748158536) (lf 1204357) (lf 1204357)) (lf 128105521160329) (lf 53331750395977) (lf 141303419314385)) (node (lf 1695919) (lf 132503030833321) (lf 6376104027) (lf 3187075)) (node (lf 88520954929289) (lf 69823350956079) (lf 7181475939) (lf 3342675)) (node (lf 106113677861009) (lf 7896134315035445444742) (lf 7315742763) (lf 139649252048936))) (node (node (node (lf 4630683653) (lf 16913129596) (lf 4630683653) (lf 4630683653)) (lf 129205167022243) (lf 123709085524113) (lf 2089143)) (node (lf 1204243) (lf 409636) (lf 8389402717) (lf 3244301)) (node (lf 119857371898002) (lf 106115691372719) (lf 127558718357668) (lf 3219847)) (node (lf 1351717) (lf 8560262142083443769540) (lf 132507057873125) (lf 105565330604086))) (node (node (node (lf 40134925950981) (lf 138553766936676) (lf 40134925950981) (lf 40134925950981)) (lf 4228243499) (lf 14765555860) (lf 8389607516)) (node (lf 10268876947) (lf 12282290327) (lf 69825364451415) (lf 3195173)) (node (lf 6375596055) (lf 4362584112) (lf 57731273498665) (lf 16912539772)) (node (lf 1368103) (lf 1794243) (lf 9298240007368016167116) (lf 13893058618))) (node (node (lf 7379454313395251101828) (lf 62126769446959) (lf 48934106505241) (lf 1153061708313116862)) (node (lf 100615985504407) (lf 104466155389082) (lf 436900847076180000) (lf 3227973)) (node (lf 35736342749209) (lf 1459208065542299652) (lf 128108608659657) (lf 138548666662936)) (node (lf 1384489) (lf 14832738501) (lf 132507192058031) (lf 131954281152576)))) (node (node (node (node (lf 1335431) (lf 139651399532616) (lf 1335431) (lf 1335431)) (lf 8560118005452542083208) (lf 62128917192777) (lf 9445818464107209818288)) (node (lf 2214731785) (lf 106114751733905) (lf 8255168603) (lf 3260675)) (node (lf 119307817394313) (lf 69823216705591) (lf 1876069) (lf 3318163)) (node (lf 864779649745617040) (lf 44535120453701) (lf 16040960235) (lf 1597612))) (node (node (node (lf 13221601413) (lf 125358687682646) (lf 13221601413) (lf 13221601413)) (lf 11879686315) (lf 8855378520966094717072) (lf 8523849851)) (node (lf 3422740499) (lf 294932) (lf 16980353243) (lf 3260687)) (node (lf 6241394709) (lf 140200686117023) (lf 61029808365639) (lf 12214919222)) (node (lf 6778331173) (lf 8560262142083443753096) (lf 130307900350637) (lf 13893025846))) (node (node (node (lf 40134926082057) (lf 139653412798566) (lf 40134926082057) (lf 40134926082057)) (lf 7449600047) (lf 47834326425623) (lf 17249050845)) (node (lf 30238247673875) (lf 101717107875993) (lf 105785658223678075989245982) (lf 3309863)) (node (lf 10805829783) (lf 12953575601) (lf 7047274569) (lf 100065759117336)) (node (lf 56628540153895) (lf 1679437) (lf 69826572574827) (lf 126456320278586))) (node (node (lf 112159850864772) (lf 62126769446929) (lf 6510288921) (lf 141304358904033)) (node (lf 7895918115861830975622) (lf 16980123821) (lf 123710025179345) (lf 3260743)) (node (lf 4362346521) (lf 15369576645) (lf 128108608430249) (lf 102265856147496)) (node (lf 26940786647049) (lf 14832738445) (lf 9372022478413690945710) (lf 1597519)))) (node (node (node (node (lf 873787397950718084) (lf 15034081376) (lf 873787397950718084) (lf 873787397950718084)) (lf 1342130966160039970) (lf 101553310987325458780586000) (lf 1007699)) (node (lf 5436088337) (lf 450611) (lf 14967070875) (lf 3350935)) (node (lf 7969822186296669536392) (lf 69823216672799) (lf 55531981545509) (lf 3309933)) (node (lf 2885984291) (lf 3837319128084159971396) (lf 68727060930667) (lf 14362706006))) (node (node (node (lf 7231862348606289805445) (lf 139652339056726) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218125) (lf 1522266157846519826) (lf 8523833451)) (node (lf 10403111059) (lf 34638307581975) (lf 16980353229) (lf 3211543)) (node (lf 50579682525196) (lf 140200551866527) (lf 468430992672604198) (lf 13422878792)) (node (lf 125905424130211) (lf 876635) (lf 132507057823917) (lf 126456051843126))) (node (node (lf 84122371432581) (lf 12819226795) (lf 396364601467912214) (lf 69827243663423)) (node (lf 47832446984211) (lf 101717040758936) (lf 140202833862871) (lf 3244337)) (node (lf 12819095707) (lf 17248559281) (lf 62129454227497) (lf 109961363914776)) (node (lf 10847144907794660253730) (lf 5436448781) (lf 69826438324327) (lf 13087801408))) (node (node (lf 1216014783430770704) (lf 97318524526761) (lf 14564384921) (lf 141304224686273)) (node (lf 48930482233367) (lf 1564735) (lf 141302345474209) (lf 3244363)) (node (lf 6510092321) (lf 15369543813) (lf 132506789159081) (lf 11274936360)) (node (lf 468400752277372936) (lf 647239) (lf 62129722499121) (lf 15436636262))))) (node (node (node (node (node (lf 286725) (lf 13893173320) (lf 286725) (lf 286725)) (lf 101716168335497) (lf 1827023) (lf 132507191877809)) (node (lf 1433735) (lf 132504104607919) (lf 14564270233) (lf 1157564759124213952)) (node (lf 396334361072549896) (lf 35738356211759) (lf 9445746397715736690848) (lf 3211601)) (node (lf 106113677910169) (lf 1468229558850879559) (lf 7449976939) (lf 126455112319016))) (node (node (node (lf 1409392645) (lf 16107044943) (lf 1409392645) (lf 1409392645)) (lf 129205167038635) (lf 132506252353741) (lf 67076786634802)) (node (lf 14027071633) (lf 3691405347) (lf 8389369947) (lf 3326217)) (node (lf 102815008776339) (lf 106115691405487) (lf 468429893160960036) (lf 3342703)) (node (lf 11476967587) (lf 128106595147913) (lf 68726792429645) (lf 16912842876))) (node (node (node (lf 1122313) (lf 139653010145376) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 120960776175764) (lf 2072701)) (node (lf 204821) (lf 12819308727) (lf 69825498701911) (lf 3244315)) (node (lf 4228112411) (lf 9371806279240076607646) (lf 62129454243941) (lf 15301927012)) (node (lf 125905692565637) (lf 1925325) (lf 139104127590573) (lf 13087752250))) (node (node (lf 110512261177481) (lf 1450033) (lf 6510288983) (lf 69826371108926)) (node (lf 87421443301523) (lf 549473243359494170) (lf 9371950412022486253726) (lf 3326271)) (node (lf 2214846489) (lf 1613893) (lf 62129453998121) (lf 125354526933016)) (node (lf 127005338443943) (lf 14027432133) (lf 132507192090855) (lf 123158187999296)))) (node (node (node (node (lf 1335429) (lf 126457259802696) (lf 1335429) (lf 1335429)) (lf 6789194545579406164104) (lf 62127843418185) (lf 9445818464107210014928)) (node (lf 927837191354318982) (lf 106114751766673) (lf 6241869907) (lf 3195139)) (node (lf 119307817394327) (lf 69823350956063) (lf 6778806307) (lf 3211615)) (node (lf 123705863905425) (lf 8486430125394151096454) (lf 7449960547) (lf 12215222326))) (node (node (node (lf 4630814725) (lf 17046683727) (lf 4630814725) (lf 4630814725)) (lf 1053937981860438178) (lf 132505178546321) (lf 1892567)) (node (lf 1543675923) (lf 409620) (lf 8389369933) (lf 3162383)) (node (lf 2214813717) (lf 106115691372703) (lf 129757741613220) (lf 10201653272)) (node (lf 2751766563) (lf 7969930299079227113608) (lf 139104396091627) (lf 13087719478))) (node (node (node (lf 22541666230281) (lf 139653278580836) (lf 22541666230281) (lf 22541666230281)) (lf 7449468971) (lf 1761367) (lf 68727664902236)) (node (lf 10268876933) (lf 855785096552431766) (lf 69825364418591) (lf 3227941)) (node (lf 6375858207) (lf 4362584096) (lf 7584161895) (lf 17046757502)) (node (lf 30239321546787) (lf 1925315) (lf 8855504637150434525356) (lf 117660227125306))) (node (node (lf 1207006482650996740) (lf 35737416572945) (lf 5973401625) (lf 141304359002353)) (node (lf 118208171548823) (lf 12953542829) (lf 436900846807679008) (lf 3342661)) (node (lf 53328528793625) (lf 1459221259950268420) (lf 128108608659625) (lf 139648178307096)) (node (lf 26940786663461) (lf 15906480325) (lf 140203907735727) (lf 138551351017536)))) (node (node (node (node (lf 1335443) (lf 14362001487) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 53331750363153) (lf 9445818464106941382832)) (node (lf 3288473609) (lf 132504104607913) (lf 6376087579) (lf 3285391)) (node (lf 6789122479188201341064) (lf 69823216705583) (lf 59930430972003) (lf 3342687)) (node (lf 1008911880453079184) (lf 40136939708425) (lf 130857723322538) (lf 13423181896))) (node (node (node (lf 11074183301) (lf 126458199326806) (lf 11074183301) (lf 11074183301)) (lf 11611234469) (lf 8855446076609906966672) (lf 8389615723)) (node (lf 5570224147) (lf 1499191) (lf 15101305037) (lf 3293455)) (node (lf 17593931038732) (lf 105015911309487) (lf 61029808136231) (lf 12483354682)) (node (lf 6778298373) (lf 647245) (lf 139104127639725) (lf 117659958689846))) (node (node (node (lf 9740061028098951421956) (lf 138554572243056) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 11879702699) (lf 52232641372183) (lf 16980484317)) (node (lf 30238650343447) (lf 106115288604825) (lf 123710025195735) (lf 3326247)) (node (lf 12819112095) (lf 17248559295) (lf 7047274537) (lf 102264782405656)) (node (lf 56628540137507) (lf 5436448837) (lf 69826572574823) (lf 131953878499386))) (node (node (lf 112161729912964) (lf 11215908654132681310224) (lf 5973286937) (lf 141304358904001)) (node (lf 7896026205551422750854) (lf 12886425772) (lf 123710025113761) (lf 3342663)) (node (lf 6509830169) (lf 13490495621) (lf 132506789388489) (lf 105564391079976)) (node (lf 216195324652584968) (lf 8707854109071898083468) (lf 1974385) (lf 14362894422)))) (node (node (node (node (lf 1089541) (lf 15301640271) (lf 1089541) (lf 1089541)) (lf 96218878664867) (lf 101553901283135817486237712) (lf 1007667)) (node (lf 5436219409) (lf 483379) (lf 122060556427418) (lf 3178761)) (node (lf 7969822190145161576584) (lf 96111964126363120197550110) (lf 59930430971941) (lf 3211631)) (node (lf 3422855203) (lf 3837283095438648967176) (lf 68726792478821) (lf 15033794656))) (node (node (node (lf 1122439) (lf 125359358771296) (lf 1122439) (lf 1122439)) (lf 8707655931444491223180) (lf 14832836805) (lf 8523833435)) (node (lf 84672462880915) (lf 34088551858214) (lf 1135030266232520908) (lf 3227927)) (node (lf 2214846487) (lf 140200551833775) (lf 495453140528185382) (lf 1105999)) (node (lf 125905692565667) (lf 1486246157188972620) (lf 139104396091597) (lf 131953610063926))) (node (node (lf 110510650499205) (lf 12819226791) (lf 423386749323493398) (lf 69826438225983)) (node (lf 47832447049751) (lf 105565532782744) (lf 140202833862815) (lf 3309873)) (node (lf 14966579355) (lf 17248559265) (lf 7047258185) (lf 10201194520)) (node (lf 96218610196643) (lf 6241755205) (lf 69826438291503) (lf 109964048269376))) (node (node (lf 1187975) (lf 106114751783085) (lf 123709622509721) (lf 141304224555201)) (node (lf 48930482233365) (lf 35738356244535) (lf 9445746397716005191888) (lf 3260747)) (node (lf 35736342700049) (lf 8412634141899923931268) (lf 1080992019110461640) (lf 13892911144)) (node (lf 468400752277356552) (lf 778319) (lf 508967238281003088) (lf 16107724912))))) (node (node (node (node (node (lf 141839281831940) (lf 117661166649416) (lf 141839281831940) (lf 141839281831940)) (lf 128104447402121) (lf 1958095) (lf 141303419347177)) (node (lf 1433759) (lf 106114751766697) (lf 123709622395033) (lf 1157564758318907584)) (node (lf 396334361072533512) (lf 35738356211743) (lf 9445746396616225063072) (lf 3244369)) (node (lf 123705863954585) (lf 1468229559387799623) (lf 7315742819) (lf 131952670539816))) (node (node (node (lf 2483134469) (lf 16107823216) (lf 2483134469) (lf 2483134469)) (lf 102816082649251) (lf 132505178579089) (lf 2089191)) (node (lf 14027202705) (lf 3691405331) (lf 68725987057741) (lf 3178765)) (node (lf 120407194820755) (lf 106115691405471) (lf 129757943210180) (lf 3252619)) (node (lf 11476983971) (lf 128107132035269) (lf 13429734148749317144652) (lf 17047060606))) (node (node (node (lf 22541666164741) (lf 126459138850916) (lf 22541666164741) (lf 22541666164741)) (lf 7449485359) (lf 14765719700) (lf 68727664902236)) (node (lf 1677893637) (lf 105015642742935) (lf 53332690001951) (lf 3277083)) (node (lf 6375596059) (lf 1581121) (lf 7047274597) (lf 15436144742)) (node (lf 774711505958748292) (lf 1794255) (lf 130307497500845) (lf 109963645616186))) (node (node (lf 110512261243017) (lf 35737416622121) (lf 53332287348761) (lf 17114718399)) (node (lf 100615582834835) (lf 549473243359428634) (lf 1843297) (lf 3350935)) (node (lf 4362346527) (lf 55530505183301) (lf 7047028777) (lf 126454038577176)) (node (lf 127005875314855) (lf 14832771277) (lf 140203907735787) (lf 125357211287616)))) (node (node (node (node (lf 1597573) (lf 131954818023496) (lf 1597573) (lf 1597573)) (lf 8560118009301034123428) (lf 62128917192781) (lf 9445818464107210014896)) (node (lf 1187857) (lf 132504104607917) (lf 6241869851) (lf 3227907)) (node (lf 119307280507017) (lf 34638576148527) (lf 7181492323) (lf 3244383)) (node (lf 123708011454617) (lf 8486466157489704943750) (lf 8255299691) (lf 12483657786))) (node (node (node (lf 10000343173) (lf 17047347326) (lf 10000343173) (lf 10000343173)) (lf 1053944579064430763) (lf 132506252353681) (lf 1892535)) (node (lf 1812111379) (lf 3355738132) (lf 15101305051) (lf 3211535)) (node (lf 6241394715) (lf 140200686117047) (lf 1062977070777794724) (lf 11275395112)) (node (lf 6778298403) (lf 8560262138234951729288) (lf 132507057873069) (lf 109963377180726))) (node (node (node (lf 40133852274697) (lf 131956831289446) (lf 40133852274697) (lf 40133852274697)) (lf 4228243495) (lf 52232775720983) (lf 8389492828)) (node (lf 83572884127876) (lf 106115288719529) (lf 105784551419033653416149022) (lf 3211559)) (node (lf 3468267126628559306774) (lf 35738289045536) (lf 62129454243913) (lf 92369177608216)) (node (lf 30239724216359) (lf 1925339) (lf 1957999) (lf 123157785346106))) (node (node (lf 95117487743109) (lf 62126769446953) (lf 6510288969) (lf 141304359002337)) (node (lf 118209782161559) (lf 16980123835) (lf 436899747296051232) (lf 3211591)) (node (lf 53330676293663) (lf 13758963909) (lf 132506789404873) (lf 11544100904)) (node (lf 22542605918217) (lf 13758931085) (lf 9372026984762366017742) (lf 139650862661696)))) (node (node (node (node (lf 1597587) (lf 14362992726) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 62127843385361) (lf 9445818463007429755056)) (node (lf 5435957257) (lf 132503030800529) (lf 14967087323) (lf 3293443)) (node (lf 7969714099905612644488) (lf 69823216705567) (lf 59930162520133) (lf 3195245)) (node (lf 1335331) (lf 44535120453641) (lf 1941613) (lf 1409103))) (node (node (node (lf 13221666949) (lf 131955757547606) (lf 13221666949) (lf 13221666949)) (lf 15906218155) (lf 6107619411) (lf 8389615707)) (node (lf 10134659219) (lf 34638307680279) (lf 16980386013) (lf 3326223)) (node (lf 50579682574356) (lf 105015911309471) (lf 495453140528414790) (lf 12886007872)) (node (lf 10773348921001831055364) (lf 745549) (lf 139104396091621) (lf 123157516910646))) (node (node (node (lf 9740205143287027277828) (lf 139654083887216) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 12819243183) (lf 423386749323591750) (lf 140754468831452)) (node (lf 47830836387863) (lf 105565532897448) (lf 140202833862875) (lf 3309867)) (node (lf 14966595743) (lf 141300197744817) (lf 57731273269289) (lf 105563317338136)) (node (lf 56628540203047) (lf 6241787981) (lf 62129856897071) (lf 138550948364346))) (node (node (lf 253969) (lf 11216124826914795094032) (lf 15101272279) (lf 141304358772929)) (node (lf 1253401) (lf 16912957612) (lf 141302345474257) (lf 3162443)) (node (lf 4362346513) (lf 15369609413) (lf 132506789388457) (lf 13087604776)) (node (lf 468400752277372964) (lf 1695823) (lf 62129856946225) (lf 15033983072)))) (node (node (node (node (lf 1409359877) (lf 15302516836) (lf 1409359877) (lf 1409359877)) (lf 129204361732267) (lf 101553901350691461298487312) (lf 811091)) (node (lf 10805715081) (lf 417827) (lf 1810525) (lf 3211529)) (node (lf 7969822190145161560200) (lf 96114251527134608856825886) (lf 59930162274341) (lf 3244399)) (node (lf 6644080675) (lf 3837319124235667931144) (lf 68727060930661) (lf 15302230116))) (node (node (node (lf 1237127) (lf 126458870415456) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 14564237461) (lf 8523833403)) (node (lf 1220629) (lf 34088551858198) (lf 1826911) (lf 3277079)) (node (lf 4228128799) (lf 140200551833759) (lf 495452590436827174) (lf 1695879)) (node (lf 95119098552453) (lf 1695949) (lf 139104396091565) (lf 138550679928886))) (node (node (lf 92919001325701) (lf 16040452263) (lf 999917878962077846) (lf 69827176546398)) (node (lf 10256632915856673923090) (lf 1531963) (lf 140202699612375) (lf 3326257)) (node (lf 12819095703) (lf 9445602264933327044768) (lf 7047258153) (lf 13892780056)) (node (lf 100616656707747) (lf 7315497029) (lf 110620845065368920025317422) (lf 12885549120))) (node (node (lf 1302673) (lf 132503030849709) (lf 119311441666201) (lf 141303419248833)) (node (lf 144128933447761928) (lf 35738356244527) (lf 8302034753247350751392) (lf 3293515)) (node (lf 53328528744465) (lf 1630279) (lf 1049465172316979368) (lf 117659019165736)) (node (lf 92919941079177) (lf 909391) (lf 508967238281003056) (lf 16913031292))))) (node (node (node (node (node (lf 1106053) (lf 123158724870216) (lf 1106053) (lf 1106053)) (lf 128104984289445) (lf 1712209) (lf 132507057856721)) (node (lf 1695903) (lf 97318390276241) (lf 1794139) (lf 3162371)) (node (lf 84122774184073) (lf 69823350956087) (lf 6913040483) (lf 3342673)) (node (lf 123708011454623) (lf 127008023060679) (lf 8255283307) (lf 138549740404776))) (node (node (node (lf 2483200005) (lf 16912449615) (lf 2483200005) (lf 2483200005)) (lf 129204361715875) (lf 132506252353737) (lf 2089175)) (node (lf 7674638256168252833928) (lf 3422855189) (lf 6510321741) (lf 3195149)) (node (lf 102265185853586) (lf 140200686117051) (lf 129757943210148) (lf 3187075)) (node (lf 93469629776035) (lf 128106595131529) (lf 13429788191944845590604) (lf 102266795671606))) (node (node (node (lf 40133852209157) (lf 131956697071716) (lf 40133852209157) (lf 40133852209157)) (lf 3154468903) (lf 14497120404) (lf 8389607532)) (node (lf 172037) (lf 12819292311) (lf 69825498701855) (lf 3178789)) (node (lf 4228112407) (lf 35738356162593) (lf 57731273498697) (lf 16107233392)) (node (lf 1026915284114751620) (lf 1925327) (lf 139104127393965) (lf 12482895930))) (node (node (lf 7379382255801213173892) (lf 62125695688745) (lf 5973401673) (lf 140203773386943)) (node (lf 118207768879251) (lf 549471593488007194) (lf 436900847076180048) (lf 3178821)) (node (lf 6509830175) (lf 55530236715013) (lf 132506789404901) (lf 131951596797976)) (node (lf 8486322024707295297670) (lf 15906513101) (lf 140203907735783) (lf 126456722931776)))) (node (node (node (node (lf 1204359) (lf 138551887888456) (lf 1204359) (lf 1204359)) (lf 8560081976655523119240) (lf 53331750395921) (lf 8892402629997261095088)) (node (lf 3288473613) (lf 132503030833297) (lf 6376087635) (lf 3252619)) (node (lf 119307280490633) (lf 34638576148511) (lf 6913024035) (lf 3277151)) (node (lf 123708011454609) (lf 1646665) (lf 7449960491) (lf 12886310976))) (node (node (node (lf 10000375941) (lf 123159664394326) (lf 10000375941) (lf 10000375941)) (lf 1053944579064422562) (lf 8265082710607389065360) (lf 1761463)) (node (lf 5570207763) (lf 3355738132) (lf 139103322218715) (lf 3244303)) (node (lf 6241345557) (lf 140200686117039) (lf 1892455) (lf 1409159)) (node (lf 2751766533) (lf 8560262142083443769480) (lf 139104127639781) (lf 12214460470))) (node (node (node (lf 40134926016521) (lf 138553901154406) (lf 40134926016521) (lf 40134926016521)) (lf 7449468967) (lf 52232641470487) (lf 17249050861)) (node (lf 1237015) (lf 106115288719513) (lf 105785658228184424664121374) (lf 3227943)) (node (lf 10805829787) (lf 4362469408) (lf 62129454243881) (lf 11543969816)) (node (lf 56628003282983) (lf 1053962173398220994) (lf 62129856929895) (lf 125356808634426))) (node (node (lf 112711552868493) (lf 62125695639569) (lf 53332287234073) (lf 141304359002305)) (node (lf 6715326495144419672198) (lf 16980074669) (lf 123710025212113) (lf 3227975)) (node (lf 2214797329) (lf 125907840344261) (lf 132506789404841) (lf 100066832859176)) (node (lf 26940786663433) (lf 15906611405) (lf 8855513644349823500462) (lf 13423370312)))) (node (node (node (node (lf 1597603) (lf 15033172047) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 62128917192721) (lf 1007715)) (node (lf 3288604689) (lf 132504104607889) (lf 14832853147) (lf 3326211)) (node (lf 7969822190145161576596) (lf 69823216672815) (lf 59930162520101) (lf 3244397)) (node (lf 2617548835) (lf 48933703852101) (lf 62129722712165) (lf 1695916))) (node (node (node (lf 13221798021) (lf 138552827412566) (lf 13221798021) (lf 13221798021)) (lf 11879686285) (lf 5839151123) (lf 8389615675)) (node (lf 10403094675) (lf 30239992635415) (lf 139103322218701) (lf 3162391)) (node (lf 50579682574348) (lf 140200551866543) (lf 495453140528414758) (lf 1597575)) (node (lf 95119098552483) (lf 876621) (lf 132507057823949) (lf 125356540198966))) (node (node (node (lf 9740205152083120300036) (lf 139654889193596) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 11745452199) (lf 423386749323591702) (lf 2089087)) (node (lf 47832447000599) (lf 105565532897432) (lf 123710025195679) (lf 3178801)) (node (lf 10671579287) (lf 12953526433) (lf 7584161893) (lf 13087473688)) (node (lf 10846928735012546469922) (lf 7315529805) (lf 69826572574767) (lf 139650460008506))) (node (node (lf 385041) (lf 11216124835161333678096) (lf 14564384969) (lf 141304224686305)) (node (lf 48929945346069) (lf 16913006764) (lf 123709890896033) (lf 3195211)) (node (lf 6509830161) (lf 13758931077) (lf 128108474212521) (lf 109962437656616)) (node (lf 468396903785332744) (lf 663631) (lf 62129856716849) (lf 15302418532)))) (node (node (node (node (lf 2483101701) (lf 15435874383) (lf 2483101701) (lf 2483101701)) (lf 102815948431523) (lf 101553901350691461298454544) (lf 811059)) (node (lf 14026940553) (lf 417811) (lf 68725987057755) (lf 3227913)) (node (lf 1269787) (lf 96114251522628260181950494) (lf 486445941139456068) (lf 3285391)) (node (lf 2886000675) (lf 3837319128084159971336) (lf 62129722662989) (lf 15436447846))) (node (node (node (lf 1368199) (lf 131956428636256) (lf 1368199) (lf 1368199)) (lf 3288719403) (lf 14832672917) (lf 8255266875)) (node (lf 1677893651) (lf 30239925518358) (lf 53332690034775) (lf 3326231)) (node (lf 6375612447) (lf 7084410014100092207262) (lf 1071984270166769830) (lf 14362402902)) (node (lf 125905692598437) (lf 1679555) (lf 132507057627309) (lf 139650191573046))) (node (node (lf 110511187370117) (lf 16040583343) (lf 1777753) (lf 69827176546366)) (node (lf 10256777031044749778962) (lf 279255615845777434) (lf 8265145767599913156766) (lf 3244351)) (node (lf 14966841503) (lf 1614019) (lf 7584161865) (lf 117657945423896)) (node (lf 127004935774371) (lf 7315628109) (lf 110621361578709332567638062) (lf 13893107776))) (node (node (lf 1433745) (lf 106114751783081) (lf 15101272265) (lf 1157564759124345056)) (node (lf 396334361072549908) (lf 35738356244511) (lf 9445746397716005191840) (lf 3342667)) (node (lf 53330676293657) (lf 56630687899719) (lf 1080992019110232232) (lf 123156577386536)) (node (lf 128104447402149) (lf 1712335) (lf 508967238012370992) (lf 17047249022))))))
set_option maxRecDepth 524288 in
private def p2470909 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xffc217443387fe10ca078c03d01e103ce01e80f281df00f4077425784ae225a2f7c4050bdd079e01f81e689c3100c270437b86be0dea2f6c4050bd9138e20184e289bf100c26f438d86c20e321c4c361071117c620285f087170d841c5415b8806056a4f8c40307fe27c2502c32d0ce60d72501c5d31403141c29b49ff8fa215443e249fd865a27ee33a835c8d631ac403c49f981be2476002891d0d7127de14f829d035e1a324fac65f0bfa099c32e85fd029609bc370c6e1063527ce06b82be8d171a2c00249f189fa20624f7c5d30cbd27b60e881f693d715742b0884684ab028412a49e98c3e14824f3c0650fb51a1e00281b50d0e1c9c36349e58a42278e30f82ac93c322243e046f7851e09f404543f18776177437b87290e3500be03089a3023a0fc4017807293bf03b422e49dd8116276e01e803f059526763e4899c93b3127447349d78c6219124eac3e507de18424e9c5b90a5927461938668939f19cc2f3860c8723139c1c88454939b02f408a49cb8b7206fc29649c9934220b24e3c40307fe140a364c1b50d9a1ca436449c58d121b9a4e1c31d0dc31b8403c46b18e3e1ac24e0c2b908b126fe2298538937b06c43ce49bb853222424dcc7cd0fae130c3e549b785320aea4dac5bf0c2126ce2b685e70c2526c62f285ad0c2126be14c888a935b06a44d5c299055126a62ca852c934f12744d0432986560ca404548d5880a100c3d8877b104219a417c8890914b22942b285510f0522964528776867b0a4446a433b86760cf404549a581da046a4d1c061014d26863188648933f0a4c1ae499d8e66022a4cdc95b0229266610f81a6932f243c1554995886a12fc22a49938c6219824c8c7270d0e0012374c7250dd1263e06784588d3f1c9434f498d8a9a0dfc1cc48d9859a23624c5c3f100e1262617d89878fae0bbc3d249858c6e260e25486488dff1bfc1dd49818532257a4bfc5910c2525f614c82be92f711dc22249798962126a4bbc413073d25d617d834a92e71434287887892e3034c068868e92df1654295496d81ae0af24a2c37f0a7109ee145827b011521c6139887100f111be237894492d7035c07f46ad8d5a01e24b4c8890fad259e1bf89658a0e14d24b1c7d712c30a6c4afc0c305552576224895b817a0aaa4acc1b110fd255e0e8895292ab106c03c87010e4e1aaa4a9c2a105f60aea4a8c1c90575253e0bc834e929b159c293494b882213b237cc6f9077525260b8834a928f085c170494582e6250e0288104928315ac293493f8fda24f617887a48213042410546fb8af21852349c3bb0d261bea49dc1cd061a0aea0d2c257034a08ba49cc05108e60402453c185114d24de2b5820c926b07442aa81f6926712c42244497892e04a2498c18905220b4c1ae431f80f20c7c370c6b10e3e1b82497c59d0c8d24b61b885690a5124ae0e083790a5124a62d585e30c15249e33e818d0a0924960b0834a92470c1c1a442818502022a37ac5a90a490a5e065844680bf017c1b983ac85070a5c141808a8d131a2437a83ba9243174c2618662923f141c290491d8e521a2a24cc6310c8d056e0ad849909c1246e1ce80950731246631e82e0922f186c33049158bd60a04309491386220af2488c5d90cb9243e30d8648921b1dcc176877092171d4c175874e92130dc429249078dee0eea482c7e50b6a1fa2481c3110fd91a6635f83bb0d321bfa46ec29b055d0c8e19188dc9203130c330433383c20ccc16548ff884e121428248fd865e0cc404548fb8426068410a48f9851206fc10a48f78372084247ac5c30a4d23ce049834e91e316d429348ef851223b62de8614832313ec2828155032123ae1f583e90ca923a60f282108de31c7c37848e78c6e1922472c3710a51238e0ee820a91c3141c2a2852291bf00641af836107592376192808a91b3078446c48db83ba0b2a12ac25502a6022a46cc3290595235e13f81e10425235613f808a91a7063408a48d182421ae4360c7290d81233e467828505121fa2467c78f05261e82466c1bf0aee083a465c48301920462464c427075d1f0e3e187330031231e33687e2918b1f940c6883a91871ddc40485751019230614986128d6f1c9c35b48bf8622198245ec5d50b9e22ee03c83bb0d5a1ca437b48b9896a111245bc17909d122d60b8834e9167056424d48b183a214da457c46b100922b62ca864691570324222412d85c61924096834a915306a410a48a78316022a452c5531015228e149818306b9228603c80570d561c9c34d489f8a6e187c15f489d8b2a226e24e864c8d6b01e434c86b4913312a42744897834a079a44ac2890f25224e24e84448c9712742ca864a9123074415d488f83520aa2446c5b90a4d222e0d882a891130a6c155488782fe0d2a442c2fb110705e41a548818aea0a5410a809f0c291a3e00280790d161ca4356468d800a1a3c346487f85360aa243ec299055521ee14c82ac867f01f403f833e90f300141dd868d0e4a1be243bc4b50ca921d631b864690e701e413a88718d561c9c36b486f8ade079410943cb87960062436c1d10a6e21ae30f82ba90d307542ea853690cf036c262830510cb115c31082bc90c7103425384ec90c3128425f84e890bf217c231846d1009217e4178467100d217623184710ebd216e1b8844090b32164422854b108d21662ab85451099) (q (ReplayFast.packedGroup 6 0x2bfe05580dc95fb15341bf839e95f71aec06e4af98a86174c4b24a038a86280a4b3c5d312cd2bde05e844495eb185c3224af386c6147a578c41109d503be05a80ee95df27bc30b853482db0d34331890102da06042eb85d10c7622ec5128a1707be139a576c37f0a752b9e31c8ae695d707240f287a7060e245c15d4a3b8b2e28ea574c3670fed2b9e31d88ba95cb010c1cf4ae384c6082a570c61d0a692b7e258844495bb18ec32e4adb86e60a5a50bc417142d2b6606b846512da188422b446f818611ba515c1b114552b5e1be845a95ab0dfc29a4ad38822158c2ff4ad18986139a567c619155527ce0e889f2959b032c06487c295970dfc3e5497190d225c2564c3e90a592b1e06784bd084123c62ba88f0958b120c22344938d4e1acc011c493026e04d4011806a825304a41744ac3860a2b060b6834a957f0afc15d8691028e1af406f4295817a058408e4281852a0a0255ec299060e0af255dc8610df12ae62208445156f00d41bd4ab5895a135427f4ab38c36197a558c435086e21e24dac229034d0a8e15182a50d151096147842513692abe0e881f8955b0c1c3304aab89861972554c58b0c4522f630085fd082e103445e4aa785420c44448430f861e0c3434a4aa5827605242744aa3849e09140fa4aa1848a0fc254fc5090a3d24ee150893a953b187429c4a9b84ca0c241a44a9984a222ea54bc1ab0d151c66188865e877716941dd8718952b09ac0bdc17b069d2a4e423883b0ce2212a548c19d0c452a3e028839e951b0c041a54a8b84e20d3a544c6d704ed2a1e0bd8694950b05a41a54a8382e603fa540c3dd0c0129fe4148017001a00543ab4a7d8b6a195253dca190b761fa250dca1b14f316f42e38a77904a005c00680150031294653b85bd14a129de3d085b50f3929d60bf834e94e70c6418b86ac94e329c43e049e583622792538c2f10f1929be0b58a6d828e03fa535c1b1056129a60d8887a94cf1d54532c2f10e9d298e0bb84ec944b180451284170d592986136834894bf09b44a74a5d83ea007c0fc4a5b80a207da52cc26b069d295e337867b1085231e46387ec94ab295442a867710852956336866b107d294e1fb83fd0bfd29462e18846949f0fdc1fd84ea949b09dc0fa4a4b84da0d3a524c26505fa0d22523ca470fda19ac3f44a478cde19e442a4a458e161332521c91d01c128be31e8149145d04fe09e813f0cc129061fe83fb0cb928fe31e84c7145d289630085fd081a289251ec63d0626175c32f4a378ef628da51dc59f0df128e61808660946f003400b80150e2128d61808a269467106c2754a318ba61972517c3150cc10dbe1b785690a4928663ef8a18855b186c1564a2d86120c2c34a4a2b8a0e1524290468988361a2438045ef8c7a0c0448045918b2217ba514c7b1002e003400a8736944f18f44f74a1d8826102450e4a258ba21aca511c6950dde0e0a510c1d10a92287e2838538942700345094a1d8982131c45d4a1b8f2e1e842dd8a15801a285250cc017002a0034394463f8c7e0b8250bc40d11751b562c78219800a1b5410c4a15802a005c3844a13802e00543e140b982ae02e40794a11902e1a3a507c2690b3222ea101c1c9057e033c08a8203022d273614c87f10556033c4e64a0d89aa126a4eec28704f22772505c21f036e07740d34a098192039407181130666018404548af915e2062503c73d08d61c9a48fc77508e21cf242ec85d105e11ac3b049079086118c41c48af88c620523ffc7ad08e61d423fec76b08e620423fdc7fb115e1d623fdc46708e61d7a3fcc7f90ec211cc40347f988e211b43ac442188ba18ac1c543f386da108425983f28fef0a7414f868c8feb0fbc1f5844881c7038c09180ba8fe7193432384a3095618cc37c47f185320af23f7c35f08911f6601880708f57264434686c70df2168c0da479188da252a00cc74700311dd63a087aa8eaf1d243c8473d8e561d5a39bc7310ee91ca639a87288e4f1cfc39347258e8a1c9238fc7430e3d1c563a587148e231cb438847098e5e1c2237ec7390df90f3e39e83ce8dcb1cec372436180820d8212bc03f04ad0e36200838c871310041c4438b88020e2a1c2c3f907090e0e1fc838287030fe41c043cf8e6e0f3a00bc017079d003600683ce802b00541e740198ff600623d5c7f500311e463fe80188eaf1d5c00c47758f560062394c7d900311c9e3f980188e4b1fe400c471f8fee006238ac7ff00311c463ba80188e131e4400c46fd8fde0062372c7f100310f261e4801886c30d8400c43bf877e00621afc35f00311a5e37286968dc71b9437146dd8dca1b72369c6e50da51afe37286be8d471b9435143bb8e220eea03cc71100f1001638880048d431c4435046918e3e1a42367c7250d9d1b2e39286ca8d771c9435d46ef8e4a1bba359c729120d1a2e394868a8d5f1ca438a46a78e521a9a355c7270d5510e6384843887771bf41dd40798d6601e2355c6ab00f11a563578078800b1a5400246918d22001234bc69700090e46230839087e30ff41f848a385a6228a02fc48300bd244e2a2891e91f30a8448948d78aea23e244bc2cd11ad177e1fe85de88370fdc20d45dd87fa17722f0c3fd0bc113461fd84d0899b0fec26644cf87f6133a20cc3f7083110761fb841c883f0fdc20f4069807601a2033c03b00cd10c61ff8430885f) (ReplayFast.packedGroup 6 0x118c3e588f30f4e0a6456182ab01821a3434886950d7a09c406f87d3057e15e40e4820e91e7019424182d101da046446588db01961f0a28ac06502f20d3c131834b04861f1c47989290a2a1e9c168820b039214dc2bc87d30ba617dc18f814b09d514560bc834f0696090c28a49298f8e085416887a70a2b2b0c14c85150d2923ce032826302f209c404d87d309da15e42548215041e1f5416881c90b7a1e9c29b83070b9a1f5c335860c91df090c0bc80c308e229bc0828093163523b616880e9023521be168886e8a1704740a88118883f0e141c7819105520ac414c829d053e031c3d389910dce107c2a2862d0fa1107e291852107ba0da21c2c1910f8a156c1c2850b08da11cc3e6875305520ac405e852306c6107a285c50b070a1f142ad819105520ac4291829d053e02f406180c706c61a343a987c7083e1f340bc834b0d52127422446a9848613b4274809b02961a52285c3850f8a156c0c8894f0f9a0aa41588523017a030c1b18753083f1204221849d096a243c3ea43858f8a156c0c881b1035a06cc1c2841f0f8e0d3c1a4816502ea142c3d3862f0f960dfc29a853904a2075c36786948a170a6428585158556144e060868c8a170d3c1a4816502ea14261818694883f06cc0d6855b0322107c3e384670f9618bc31387a70fae0c1c1f9441f836606b42ad81910f8e107c05e80c10186001434587530da2142404d809307420e7c1b1837f0f9611e422345098322156c1cd81b3035a06c43e386ad07e60c2c18287d703ae14e43138aca883f0e6c0d981ad03620aac14c829f0fee001434586a90d861b6436881d70a6e107c1b280750d5a2d7403581650b9e04cc09c848d0df101d603a8175011e04cc09c848d0241107e28f85f516ba026c04983a087e70d2c0b2817507361a5434683b98fee2da21cdc245048214da1c2c1b10ee206cc0d681a90f8a1f1c3e8838504c60ee406080c30d161d4c1cd834b02ca05d4356826904821f4c4db856f0f4e0794168820c87371f44312862d16b21f5a1c2c3850faa0e6c1dcc23705550e6e0d881b3035a1f1c060868d069e1fcc098859b165e1eaa1c2c55b129e1f340d981ad03221f1c1a7817102ea1d4c1a48481096a08dc15580bd0182110c3468363145a147c3eb85950cda195211bc2990c5a1e9a0c8c61f0a0e142c0c882370f8a156c1c382ab0552030406180c70a321a2c376869d070a014c0ba88f2870b0e841cd8467070908de28387d1046e15c41c38770846f141c3e8861f046e1f340bc83870ee20d2c1a782ab0552098c06181a90ea6019410a82d10f4e0e5e18386250fad0e1e30f888a846f0e1c3e98427046d0e1e0c885070fa2142430f87c70aae2d9c15582a90e3a030c0d481b10a2e1d4c3b885fb0c020194122826304e218ac34a85e1041e1f2c2658aea846f0e5c3ea85070fa21f2433b8387046e24a45094237872e1f5433b83450b761854179823707e50e1e1cb87d50cee12bc3c685bd0ca9064620383970faa141c3e885090c3e1f1c5b382ab05521c1405e80c3036206443a9877107721f14241857100ca0ebc1c387cb088a12d43e68179081a118c55d43b9872e1f5430f82ab01861d4c5b38705032202f420887cd096a120422243978c2e191c289851511dd06463e985070fa20e5c3e2856d0a16187c1a2819102f20aac1a780c1018e026c346834b05521b641218b5c83231f143e6847f080e1f4c3e487330f9a107c33b84b5011a14140c8818505e61bdc4764397880e187c2ad83b908be11b41cb87cd11de1f5425a895b088923be30f82a90a2e2c8a1dcc5070fa2185c30f82a90362146428b87710f1a0ee42b787cd11de191c3ea48ef8cee23ba5afc1ad03661fdc5af4b6981820aaa5b3c61f0a160aac06080c70d192d961548b638c3e148a5b0c1ad0d192d7e155849381821a2a1dcc55b0f8e05e44a7834b04862d7c3c884ed09d21024209814b0d5a2d841dc849296bf156c4a781790696090c1a287c7093a12a425084a70faa2d7c20884130fa62d8418587d70cd619542de82f296bf090c27583a10296024c45d86ab153e142436b859716bd2d8645d86ab0a121b5c5afc52316bb06c413a4b5b8ace14925acc3070f4d2d5e04980950c012d56010836a96472c8c3234b5381b20dfc346819d0a71024604a809109d52d4654e8454969f074429d4b4d86fe11525a5c1970551283e18183050d561b5c507849f094a2c2c13a4a0f8d561b5c324864d0c6a283c13a4b498df2065c3464b47853225b25a2c5d911752d0e0d682a8968309c4507c5a1141d2cfe1bf845a8e171c2c2674b3d839a072c3474b3b85562c7c3244b3981ae11a41bf8b3885470a8c3564b39857e2cde3108458966b0c1c4db4b2b85322cac1a44b338b0621e2598c49f165f18d43244b2d8c92191c1ef849f0df12cae15d81eb05512ca61a4834f15860c0c0c088ba964f09ac0c0834e964b131425f88ba9647185c28f4b2181860ac258fc0bd11252c7615882a9018a1fda58dc6ad0d2a1a2c3fb80bf055527a64f482a89633166c37c4b1781460eaa2acc559036207d258ac1a905612c4e0d48b11817a0ac2587c4c914612c36184830b11752c062a78b00961316645844b0b84d2283c45d8b098c66191a2ebc5d70ba222ea4fbc2b113ee0aaa583c17311312c160e4853a96071534580c5d50bfd))) (q (ReplayFast.packedGroup 6 0xbbc3ec49c9813622ea457c3f5047f0a6c51f887f11120c0431e82e3004e0d241a580ad047d04fe5158825115e272409f8bbb018e0ac25ddc1b3035e20742ba877a827f2eec416849907be2094272813f05561fdc399870d0c620fd45eb413f977620b424c813f0f62139439983df0c6220941fa8bd305521fdc3868bd78df2160c5eb865f0cba0c2c2664bd387be20941fa862f102a2f5c1dd80c1172306b443c49c994562f04457c5411392206441289970c9a19244d0890f0c3218d43198bd1105a0aa43d88ac317a60c0c3128627104220544578b910572074422c877b06fe15e44014bd3804e0fd44db87f117a6065c05587aa93932eec4e448d58c4a235209fc3f5177620b431883071246198432f849913420d2c2c1824507be122409f809711752f5e2a085850b06166c40e85730ace200c56a88209777244c41283ff0806101433886110cd2098c5dd4b9187ea192448786170c320afc29c8b9108a61c8c27481810d692f4e4488bd297ab07441604bcd84c6253a5e5c4510a7128ae3ef8913104a0ffc2028bcb0cfa28aa5e5c913104a0ffc2028a2b103219cc33c882d14e220a2515ca2b0c212f0e2018405179928ae14687969227244c5e1881d0b2a2f2c4168a2b17a718944104bcb904a0f143cb8a1514fe2f262ca8498978720942dc8796938f06344e34913904a1e5c2dc881d078a285453f877b0b2a2f245e1882117961ec42a2850707ea244c32381ad036618d4319887d0a3e19341ed85138a261be25e5c59517a52f264128797078a285453f859517922f2c5e9c64717a318c45e7c62910592f361968668979710140e484030f6226dc17c866917952f260e488250f2e16e440e83c5142a29fc2ca8bc9179712644164bc987ea19c440c86470c9a278c30d8635094a0aa415586ff035a06cc31486970f622f1e05582be978b0dc41d44bc38ade2c2a4e8c403080a27425e0c4a910312ede1508bb6977f0c1c5a349eb93d61e125dec1b1108926664c8869a923b247457f41df83be26625ddc2f906912ee62d885c5002d25de0278976976f0c4415d4bb5896212e45144bb3869e0d2c15882a904d628b45d8c0c70fed2ebe0348114975b024c0824bab87c6110a1f3c61307ce18325d4c66104a21972025c04b02052e9e03c8720954706a45514ba58b52149a5d1c61b05512e862d18b9f894a19325cec1af03561a325cdc917112126660db899897330a640e882be972f17ac3064a7f8b7e16b453f4b95844616b42f185929727155c2ff4b5b89621952592c2d300c2044a504c00f14112c2e20084050a7d05b6261816c93eb29044fa4a5384e22c2a45eca5311790e4621a83908d53293c3544a1d87f628722ebc3fd0bad285e1fb8a16961f0fec5924a0985a22822580c63b161d29e641588ba92cf099c58045438a86259a506c4ad1419295e2da8b5a942b16cc53c48c794ae231a509c79714291f663e48a1281c70324071443187da1f621c6c04107190e2e020838a854720b40068430808b012c02282a29723188c29b858d0bbd19063208622971f02740344b8d86e2111a541c40709d9119606b846515052e2e208854d07310f861f08136952f0aac15480c7152d2ce60e88b38971316543264b8780fa0184079811a86cf0d9c0d98522886320b400b80150e29055e1f1843082530ba40ab8128970b15341bf8ae195c211625c1c371170315dc292438980820e2250fc54d0ba6126a2a3c547143d2dfe209818109d92df620984ea928b151c283894496f7278c5964b7988260e821b2c36506ce21e25bbc4c31202186422a4b758c621972571c1a915c52dce223844507d20dea5b8c1bd04292a7654e845896df0c242ed865e96db070410a4b6b8c6227ba5b3c70108352d6636e86fe965f131c3304b1980ca0852575c063042908fe0c0834705c2066411f868e959b03140238104917311d445c4acb80d2046a55dc225034d00b608b802d023529c6318898289370dfc26185350c2e197205bc0b7093529be00a800d0199278e319859b0c8d277625084c109d127360e4820a92531044273491581ca232a479c99711df06b40d980c10f5523a625485158186265a03ac7c700ea1f5436181ad0366145415580c10d1a1fcc2d1859b0df21cce2518b2e8a2b186c48787f70a291b0e15882a90182031c30d829d121e1a3428ac647094612ac58c44bf894213042734391897e0e4220fc441088a0d8c05e89e30a450fce4c886e706d10e5e2ce8498870b243c1544191870e148203aca71070a107c0d481b10ee201d43e8857103221d4c03283f30f9a05e411b87a7072e0d2a1f9c41f035a06cc0d481b10ee201d43e883850ae206443a98065046e1e9c3c684830e6624944e6423785a223a20c8c0c3055601d411b87d080eb107c3c681b10ee206cc0d681a9070a0e3c0c887c70a8a14543e683f30e661d4c061817105560d3c14f87f707361a2c361869d00ea015c58d814701f90fce1f983488e67019423f87c90e660be447787a705a223cc105827913ba229c47648f385a21f2439981e103ba229c566811c91df01943e487330f8e0a64182830706060aac3eb80bd01821a3434a8175069e098c13887d3084e15e4338820f122a229c10145158a8a107c3c681b10ee206cc0d681a9070a06443e3817906960d3c17c824304c623bc3a980650a2a) (q (ReplayFast.packedGroup 6 0x5c5f14be9880e0e625f3c1bd0f490a5e1bc829683870de40e1852a97cb06240c1808a91eb06fc47a4be3802a1cf2075c117023a03ac030808a97c32d8434a4bdf860609a41a44bdd801a005400b871e814b029430648f783ba23da5edc2f90b9a12f4334405980b20472550c58315412f66447820a97a30bc43cf4bcf8b5e14aa5e2c4b916152f0e5e188470ab620325e1c55f0aae20222c4c58905cd2f060f0808a977329ec2944bab897212c41514b9f975614123aec75d088d2d4e0068015002e1c9a49ec93d10ad2c2e00a800d002e1dd255bc9610fa929ee1bc837514df0f3c531c015002e0d7a504c015002e003439248b582e622d24f9c8e910ad27c61ba85c50a59274601a89c7816a03324dec373088523f600b86fc91ab1fa42d58a7a916b030c07f48a7828e040a416c243163520a606788218392207617c82ca9033165432a481585e21e2a401c4b914311f7e24e84428fb30d7c22047c9937a1db23d8c4ed091213423cbc6a906950cf60df888c810f021c19e477b810e2ee23aec08714dd0a060438280801b021c0064015810e005237bc087141109ee043827a802f021c00b4329810e0ca212ac08704a90cee043833a8d1f021c47e44f9810e1bda141c0870505124e04388a68647021c191408b810e022a246c5b9121110160d687aa806b110401a84448807110422288eb156d100604f80a504250ffe23b885a878b29443d185b910a504fe1b88442811313a41ea84ea810f02243e4808717b220a2044c3c501121f7c09f8301179e1ec21fac37f17150f1604487df010e20a41a5816102e205e43ae8819090212d44f8417b84e205ea1dec0950bfd06560c08a8a827f02243ef888910fe04fc17d834904e209a434740ef882e298a044cbdb010f021c40c80890fbe261424687c8810f021c41680890fbe19d4077875d0902271a077c087105a02243ef89d10f922f0c3d882a10806101433482f912da189c40a408781121f7c09f85f30cae190c1de867f010e063427284810f2d021e1fa813f0be6195c32183bd0cfe100404384030ef6065440187d909f2124c41083c5102a18bc22e80ef088906560ca840107fe15dc5e247d9827e17cc32b8643077a19fc3bd84e50f2f269c4f8477b87ea04fc2f986570c860ef433f847508fe205440183c50ef50fd61fa881c877b18c43ec87b105322cec1de881508ea1e5a3ecc3bd0c5e20523cbca7110311dee249882087eb0e5c09f43bd8c6204fc1fa8821077a124e31881950ad6124c4568526892706540df879687eb0f14401813f0ba618c41ff84031556206423f89a709f50f1609f85d30a9618c404487df032a119c1bf8b850a7627bc06781c905720be43d88249859a0b2a0cac2490ef50226044882d078a0c1c18583090f6220b43168821093220b409f85a10b320654318813f07ea28c41a7864909122d020cac82d068a0fd40b081951032060445d849f13410f16044882d0c6204fc124877b13de208431687b1093226dc2ce81c9103a15ac5854195905a190c09f85f307fe100c34089a70a01022609f86290f620f143cb826904e2098c14c83f5135621f4013868f060a1ab434a86250c4e208440a854b01120afc0cb84928113208401387b104921dec04482b90156035c5a9868b0eba200c0ca81ad00ca079c466881c8d1f009c1fa834b0fe226dc055813b0a27065c34743c78b422e7a1e2c349069e0c0c182887d02ea04fc58483f50d6a1ccc09886ff0b421932124c13f010e07a42b08249078a1ec41e387df04da0b541a7887d1246058405e882d13e61d743128627104203cc0e88bdd02250f1e46a813f078a1ec414c8b0910fa0aa40d781ab0f2e0bac3e483c70956239a246c2eb0f2d0f1609f83c50fbe09b446a8bd10c8617cc1ff84030c521a041a7864902c212742808bc0878b23545e883c4878f23541fa87330a250f163cb813f11aa0fd417587c905360f142d08599111222d415443c58c8e23521dec92f10390926054813f11aa0f141e383bd161209243ec879705d61f7c399826d14c20d3c09e8175091a22be2d084ab0c99123609f856107ea1be445d8b9d049a07d2124c13f11aa2c2405483f50c6e0a6c12488e70c8e0aa424685a1115d2f7602181f88493235431b813f0536222417382e316120aa40138199049208624f9c6290f620a643138625102a27cc41048d591aa1f7c5edc82905e21e5a515c17709d5235641488d514561ec43148bdb10592ec65d882b097b70f1c1e283bd06021f645ecc2ef0f2d2f4e15082ba9457298409f48d5856620a40f48299145620645e9882d0cda23525e9c13f04da248a515c82917a61e5a489c619146122d639980c1115f2e7437c4825819e116a09fc8af080a0ffc4898825027e183c45a879710321d74131828d14ea1f7a45ac913104a0ffc202813f0c1e182c33e87df115e1d7413188b4915f28ac20283ff1226209409f860b0c1e22bc33e8671090220a441687df04c60ffc20189a1069e12740b084fc915f1e5c412813f12260ffc202860f10320a344574a2b880a0ffc4898825027e182c30786790cee28aa5ebc6170a6d2f360e781f894572064457cbcd0fbd04fe09f8829115e244c412867710ed22be09f8829145620643cb88af0f622f4e17788850f912eee1838882915f20a440c83c5078e0ef4314882d115e) (ReplayFast.packedGroup 6 0x31c0d581770d2e277460849c585ba0ee43b987dd056603d431787e108c6130c5b48bf90dbe2a5c5d4890115560c6c2ec816713ba271254bc4630986186431c863b152e115c37c84a715492a362b9890894b30f741f943b9877218bc0bc8a8d0f8e126c3e54a398952265a1dcc3b90ef2126c50ec62f0ef9126e0bc84c308c60d3c560834b09d60224430849a93ff026c27549c581121be21dcc9c502f20d2c1a7826b14e2209c5d98a2d035e0ee45fc49c5856603d431782ef0f32220c3ca84c308c605e41858a5916f9208613586948e37187c154416d8e36177a00dc01b0fda210c316816d08f220e4428845f0906204448e845f10a2120c408837f132a15443a582d1019e0394074810d08b6116457084c50c3a14e40e489c517ce20824e2c85110220dfc2a8874b1056082c1088263050221542bd8411117a2e2c2e7851115fa0f744e28b54923b0dfc2a882d1056603d40bc8b6906960be416581c90a72187c30e850f0556115422c80c7098a2472478c4370156116245bc1970a71208638a87a50db706dc1058279050e022a2f7c1e10415006e00d87e30c5a20f40b682d10bde033c07680e9021a120c417845f0e82201c2a8837f08b22b84310861d0ba614e441f81c905022f622f7c83d08f2120c2f7469994161e6a2f7c5ef021e20bc22f82d103d20acc403855106fe032c06480b10eea0ddc13a81dd15c60d222f7c483105e117c40b82d103d20acc403855106fe2da405884c9099609d41bb834b069205840ba811300860e7c1ce83d3005625cc29c839b032e28421bbc2f90cb62c14165427596d20ac415480c70c36187c14e8b6f0a72053e34586cd03ad006e00d814f098611e43f0414f803618b43f3845f029e033c07687e109062cfc3ed414f803618b43f3816d05a2117c23c87e109061f6c2a8837f0163115430c861d0cc2208429c401b82da07a4316845f0036120c05880cf01da24442618c128163006c0b6862d08be11e41bb80a183d20acc07a85ef12220284538884e81430b4419982b301ea053c56080a101621aec13a80bd0556186c3108aab148211542ec837f165a203a13ac2d104ea0be446d89db116e01740898161149e13ac1a7809b145917be36d8a390bde2b0424c89a10c622dd405883df093e29042ec8698803705b4316801b019e03b424181e908be23c448884c313730bbc3cc49119222207c4058179069e2b041a58aff15e20c2443949118142115c22d8619086a0fe4330865d16de05e418585d9069e13ac04489c8814320140bc8aff014123c636d89b907f608fa36dca390db6198418087c5167e1f2a36dc6190c7a115c3e5401b8906006a24dc30901362b9c48888ba803705b4316801b06ef130c26083fb05a2117c23c8833100a15440bc8b6906960be4184865b0596072429b861f0a1a0aac50e80c709da129c4b9401b82da18b422f801b103e202c0bc8aff069e2bc4560834b145a21341848bb100f206a436d88f116ba211200dc16d0c5a117c23c801b11062b040bc89dd06020c2452784eb01121f143e589ff08262d1424d401b88be0b44199814f003602f4065837705f2236c16586fd0e4e07241bf855116a10dde48b82aa829f003c37b80e302c2022c04680a186960c2c1848089149e2b9c35a89dd0cba176437f401b85a20acc07a827505f20c2c18488db13b622dc00d805d0226058452784e909d6022424e844906c60de41bb803716ee02840c98155029e25e41a7800d0136160435886b50dfe1af421a80b108ad02860f4808d01421aac57382150d361c04518854100a6305420d4b77900a20c42098b6917c2238245bc7ef093a22da13ac2d103d2198433186390c760ff42e985db16ee044c0b0834d09d6022404d827496ef0b44199803b00ba0184045833511b61bf4393837f16ed30561bf839c9783282c3cc4b5993b62f04165427596b209d251cc7d10c7a28e2609ca71106d1e5e0bc84a9129e2da45fc879695f72bec5164c01812207ea0b6c62d08be0acc07a816d0fba1fb43b987e30fce154c23c87e10986120c3ed837f09362bfc22d84550bb6186421b8901028e1ac45fec6bd01b92a66262845a82db3004316845f02da20ac3c4885102f22da45fc834f069609ac132847909061a5441c8811098a051c59f416d88f218b422f816d0f061de43be81790986120c452877715fe126c560834b10c202242ec8a9882db11e4159816d17f9304604486fe82db117c261816d061603d40bc894f149e09ac5be416d898624045bb86630c7218ec1fc816d02f230425fec81302f22da44a7834b17f22ff2608c3f9069a0224608826506fe0fc2608c34d011213ac135868882db09b42b0816c981f16d42b98526981b170c2954c0b94e21faa604c8831085301e4d087a2980b0a6c31e8301151a222409582e2980701d43e74b7d96d22fe454b8ba90d292bfe0bb8b7c952f2da430d861905562a5c22b86b915fd2a8e31e8a3d06261fa432f8aa3129930064218bff902e1dfc54dca9b16d22fe45fd834f06962ff61358a2c97f705940ba869497f32e745d84b69853e2da25fbc7cd17eb0bbc3cd4ac186162b02058caff01ba02c41554a2387f2288a5d8cbb1055117be41b85ef0fa92fce5d483f10cb92fc631e829b06020b8a5f7c69f00a52fb61ce891b00a5205640a87a897d706a443f4be3801a)))) (q (q (ReplayFast.packedGroup 6 0x2ce00d86a50f520a644ad801b0d4a1ea423c84470d8a0dc43f2898f089626ac0d981ad0f1e0bbc3e0863d016618ac3f340b38532141c31187f10cc202cc247869708711b1600d86a508f2111424e87a908960a6407a87db08da0aac5b480c70552263c4db87f1032e2a944fc46a580361a945dd891c8d4b2eec50043d98d5a1a545af8bb0826b13b404d86b10d561b143528121026a04dc06383d900d5280600d87af047e27fe3d382ef0f1526fe02e811892cb15144b245f787fa0fec3314523837e149a058c0b100361ed43bf85230fc50ee60648ac0869b11842aa837f16a107362618461125102c62fb8c0b0bee0d343f0801b0ee61ea43ee898f08c6130c4808865077226dc33180b10c3218e431d80db039a11541f88a2b1445103e5638660869b006c2fb87730f520d34207898f862225565d987c0881f006c3d480f5081e126e05e887c881f112c2228447093a126c20787da89370a642368b69055626ac01381ab0d161fc435c849a881f0dc44d787e487e3285c2ee83f10e46103c35a4921896229ea48eca710f7917de00d85f717761dba0a9c5d302a5244e2eb8ae70cbd24460e88a00920f09041228ab30575238e0fc805594ba0152454c24f05750d361a68ae28d3312c45e2434d88f2120c22f801b069a1f743d487730fc21f6c2618aff0162196618c831716ed02c62618aff10ca240448b86630162036c15d824f094e2b9a1a6c48308f2117c00d85f70ef21dbc3be877709860c1c0bc8aad0c360aec433834d15fe02241208ae68bef006c5dd87af153502c63308b9b122e198c27389290c7218ec15d8409016100c6018837a8a470c1c595449b954a037a1dcc1d10aa62e6c5ea886b137d0dde04b89fe816307341f840a38c46196429b40a196e600dc223401b8c5a02843f6801b06ee210c0bc82d107720194317838d069e098c05180bd0192032c15887150352238a051c06505a21d2c08c811d0a1603940c980a307560dcc3d280b10e290ee64288179102211b4317883906fe0d2c17c83b905a202f406480cb05561c54310898f11b50ee60bc855108da0d2c1bf8b69129e247406784590c42187422282ab055214e424e80c7032e1a3435443778c5a0dda1d1c1b1070e0aa415885230a420a7414f802914b10dde05087890c5e241c41c80a10fda210c4158377071e05e41a7834b14962a5c59382650d521c1434a84a7098a28ca1bbc0a10fda210c428855310562044236862f10720dfc4bb8179069e0d2c54b82650d2a13140a3845a852b0e8c1c541538a6e185c51840b183ba1b6a050c62d0142205c1dc82d100360a544208631016218bc1c6885f00ca202c41d86470b3a1e6c41f86c30af20a2445440b18fc61d041dc82d103d2006c24c815300ca02c407680e501d20e3424d880b107e167441d4153907a205c40381530c5e20ba14ac0a1107a1f8c3a083b905a2006c1bb862f071a0a5442f4377907a1f8c3a0881707720b440f4801b0c5e20bc1c68153100e0a5605880e501d2126c41f8a3517ed09d64898456816301941688119119602f406580b10ee9054e5b482b30aa20dfc5ba82750992054c021839d073e0f4c01589730a6a14e42ec8b4882a72dd41bf855102a6033c22c8ae10c42196c15582950695054e1bb89248163222434c87cc814302c4605862d01620ee400d862f0142118c60940a183d2304c261815300ca0284067891082a7304c261888306120c2c16881e902a6033c074891108ae116c1c786210c320fe41558aab017a04740b08193069e13ac044808d0bee25520a9c2d10232046c06580c902c2220c17c84e913b6236c24e87d8816302c4316873507720b4400d87e70c5e0e343f084c308c62dd43ed8adb15f6019439a82d10236232c39488db05f2054c490849b0fd12bee06780e501d2115c24d861914621fa2560c0cb0e5102c631680b0893701945ec40b189360ee457d8463098602c440f817909d60224560834f0696026c18489dd145a1aac5738bb10dae2aac2e88b5c8163130c23182d10a8a02c25ecc5790502017c5f34afb8c5e204c11f89b993721f2a55dc0651015126e317838d0772006c24d806517b2202e1b885770759126e317885f0c5e07a415980f50936207c419880b09862bfc0bc891116d22b0457d834a8937126c31782d11062204c14b823f02f2253c3e5834b04c60be44ed8bff00c2304407280e905921c9c04581b91575304616888db16b2038c3934bff852e18bc1688bff01ca0b2439381b904152ffe168811911b62fe60648726893705e4527849a97c300ec08c4a3f8af228fa058cbe101612f9e47d88de97c30fe424d4bd9908a206c24d883096eb15441bf80b0904b287c37e40b1904a02c251fc42b075d0ee61dc8ae2900712c440143b996ea0ee43f3877317b22f8451f8c0a9547085c0d34a3f8f821e3c51f829b0fba2a5c15481a903621f9449685c30a56149c3ed894d06c615043f48aa308221a5402783a097c32ecc6054bd988c618bc3f04bb385de1e3a5c5c14708ad2df604881f896eb2dd41dc862d0f052dde54b869496eb0ee43168b45903e2a6a1dcc3b915c72ffc3f14a9796d22fe24eec08910c222ea4e2c1b107750ea61b8857307512496492811a87730ee43b989c50f8228fc14d863d0fba0acc07a862f0fc2130c2318aab0bb222245b482a916fa) (q (ReplayFast.packedGroup 6 0x298a05bc47f096a111405b88eb017a30aa58ac371162a14aa4c4c74f12c21e32475c47f0cda21dc47580bd0c520aac14c878a91d719b425a88eb0b661f624b4c9890f1d02de05e80b70cda30aa2ddc61f055502de25a847f10b600d41e683c1017a16ec43b85cb05de25a426a8ab512f202dc0668185024d16ee25a847f0cee21dc2dd85ab18c21f661e78017001a00543ec4c6188fe12d433b842710ee16f427d84d50f492c6e0138b1a98bf17540e7853a98bb013c13781f8881f0c4420747198c7a1c624c4c5b31311316e0d488cf0429316643f87c0958f15545634bdb81ae25b45708bdb08b5315e1378267117519163198644981b0c042fa4aa1981a1d4a2fac6311326197c1a484990bea2a8262ac4c308b52af63b0875b047e2af2606c2ef0e9d2af63a98a710e9e0bbc3b44aa3860e2af2330c6470c920f7c60683ba862b0a8415d82e103922a8a0a2c31505c605143304c0b8b9e302a629c73306920d2c0b28a529747031c060859d0c8e2e8c0d6868d0fe531462ce8c4e86270c4c170824b0cbd313e5d18646989b11d42204c4b896a1102624c45708aa036c5114c478cba198c1218ae6988b077436d4a018aea280253ac17f08e213a40a58a4f09da193432483d70c6622ea4e4c17f08e212a453a82430e6619343248b0709da293c1eb8633029627225f0c03d17c1310e238876481e305440784c4191c21f3a61fc1490fe124460c58be50035229e1bf85510a71105609e88a68817102c20a8910974f0ff45d385de96c31e8c3c58c3f0c4e31043ca879b16c2221a620c0f510ba1e543cc879b01ae05fc6204a85860a2a1207cc34b01f21fc261fc7a30c4e139432b8c430f161e843cc80d708d605ec0b88bdf0f2a0d3c1a583050d621c3c61f86470e662d02621c5f30f2a1e2c3cc80d708d605c4620c103069e0d2c0498303060a21ca61fc6190c6a133c22b4c3d8b6e185261dc0d7106d30e62d885268df71bec1554c378af206fc1b889d2910306fc2dc857511ae2204296837900cd30d606784bd08b5304653d8c10986706e41064c318df218d45964b6194ea06545074aad893a0ffa50dc1b316c10a061408289001e001c0088708942b285450d85ab0f411bee30d892e885710ac37d45bb8b762ab2617c29905361e9a616c87d0f7530ae155829b130d23ae25b85c70ca9170647585c10a4930a62a58536984f21f43de4c258f9a0bec3da4c2385f61ef260dcc1b020929b609e8a6c9843168c3264bad975a0d3a60fc9e30f39209e5208631104d30760ed81a69837024c43949e58b2a29442ae89e498331e8460bc2ef0fa525464a8820e98271d345f9c75b15352d9e00780070e79291652086b3148a2fca56cc4c315b129be01a844106da29ba044c08916ce13aa550c49913420f7c2448aa0883b1aac380841c982316dc2924c0d8b06302e286853492db035c4b64b37963a2e7405f89f6881f18f420788f892db2cdc4b64c0989122ffe21a845487d709a40b4403180620dec1f5823a97fb15dc47249bd819626f25f3c37917cd2fde1358ac097cf032c2214bd98ba6153429a4bc5806e0d7a5ddc69117f92e7e05e8ade904301244104b9b8196006202cc0cb00b12d8e154836316c52dde255864896e715442a28808833f0a845db89190cbe093c2c7819f0bba1b4c3914b5f8b46147a5a8c83701da1da2592cb250f19067e150863d033e2eda0a0c1450282245c15e48f58ad623d2592c5410aae23d43e749dd8376303209ac2430269244e52789dc922317dc48943f187fa0fc22a4c54912211b6e00886da95b712cc5cf4a3f89062b6a031c063147d0cf62b3833c891b159c2464a7f83122c9234cc4b50d310f1628883c487db16f453f403187da00c25a4c29f05552bee2b081f895df17f42ff83d708312bae1388ac182ea0d3a55ecabd069621f456089aa891f0d241a5827104d2123a571c6cf03ad2a1e2e08a1291fb005400688fc82d305a4543419f85c2067c0ec4ac780a207e2560c13b0a252ace2bc8281156607841064ab38af20a04575808a955b12dc32a4aa580c20472541c093073d23262bc88c8946711ec4ef4a018b7218524fcc0510aca07ea322c59b0c8926a65418610931f093429b49898b8e2862477c6a30e0d1b16048810286d31ba41b442978126007c58d40b3835226a200dc0b30fda006c3df88430d8a215c25488431056263c14b884b135e265c4d5864d13c61ccc4774297852e26243c4498f853220ac1558ac31356239c32485130c6a0c0c4c742979086117c2368811052e15dc1b884470a5203240dc8714931f05e45b48135069d144e01387f10156144a4c4c98f131226bc425498f8952210a4c4c843053220ac4cb8b2716562b0c4d583030c9219340d481ab035e1ab434a86330c6a165434686b30156168415f885503a225344284821809e2cf2362c0b30fda006c3df89891811144e1a4834b136e025c12085128d4b0d3c54b8820891f05941ec44398ba62bba059c0b300361ed43f18299060e26ac3f88b3506920d2c15580ab032e09040b28097018e2842059c6a518161a9400d87a9131e1a9405987e108c6006c3d484c3016226dc4808663039218642e6845506fa14cc3f3853f0ae21f6c352801b0f5202cc3f0846305321f7415582a9131e009c26189b70fe2198c0cb80d901b6093c3458aff0d59) (ReplayFast.packedGroup 6 0x4b4040807b01062674314874b000e003c4ed8313064603d421f82cd0e5a0334061850905da1d22284c5530e7626844fb82ab0e661274255861f088a1be423f85d915aa1ce221fc62f0e7e0c8c314874b0022003c003872908d61cec14b432393b618a43a5873b0022001c007872b059e0b443948a9b0e590c4e39889db0c520c4c39582cf00350c4e398862f0e7e18a43a58011000e003c3ba84c308c60c4c58387488627020403d8083033f2674177872e825b04b43f38bd10a12310c41e843f025a1f9c0c687450d92213433e86fb124e23fc216819f064602f4065887d0f720b3c18943238df61424222419f8d92213421f8c43107a04b43f3818d0cfa1bec2848927085a213c3a282d305260d7463d8323033e1f4237dc12d0fce127463846c9909e1c9440f85f310661ee414c887d055202f40d480270d921e0c5de879f108a1bec4284845909e1424621883d087e04b43f3818d0cea0bac55a8adb0fa228244738c39093a04fc2bf46fb8f3e0a6436a88770fa11b260d482990a12310c41e843f025a1f9c0c6874503d20b4c101820b0df6045c030859d019e022c15f823d032e1b240ec48338e4a207c4278c43107a04b43f3843f059e06344fe88510c6214243cf8c9716751c963cf8725093a213c09687e711ce3202392c5f3109e1424621883d087e04b43f3818d108a214431889fb0fa20a6c39287b9062202b2392c07d109e1424621883d087e04b43f3818d0e8a0b3c19480e9005a045c064872511b62464623883293f71e7c43bc12d05d61f9a422c67509b613fa40fc12d0fce1d1463b46fb988620f421f812d0fce0634323849918f627ec428419f988620f421f812d0fce06343a281e905a60d7417c83290d1e1ee40cf88508a1310fc6218481107904b628487d110ee213c09687b90c5230344284509868a21dc17b86fb150a1ee440f884513562da45ce8b2b17ee0c1428448458f062c6c422888d837e15d44464b1b90ee213c40f88f393c61ccc43e89ab018e030447981ad095621e2542c34510ee0bdc427881f16361e0c5058b69172e1ccc24e84ab150a211436189e313492c6e5a28c948df721dc427884d103e1bec44087828df72c6c3dc8877068a0bdc5058877109e207c5cb849d150a21145d186fa972f21dc42789a119292c6e43b8c93109d2a1621f8c43107a12045f388ab0e4921de64187d1180a21443cf881f150a213443b85c3108a18a43dc82fb091d21de6028851188620f43368876950b30144288c43107a19b4636879e84fb09f45cb47658c7a0a6c056c889015a21fa21fc43f19321f9c3b28c9b05ad20ce42d88448ecb20cc3c18c990fce1d940618171056221f41a787b903e231a4082443f887e213a440cb090e6622bc6374833910232643f3843f109e1d9440f8c1b10a2189c419817b190a0a6454289ab01ae2f7c43e82bf032e2c6a440cc43107a10fc4278c990fce07a43b2884d193a211460d88510ce2189c1c6816f110218a45b04c9d8eca3274650c61b12bd327621f884f0eca207c64e8c9f8186166c2d18c6105560ac414e81b310f2128c4cb4c9d887e191c4274c9b8eca306c64ac62910a110fe3cf8c9512c21d92180c301087d32663b280c305561e7c64bc29b190131c642788e718e21f4223ec06501da11f446c8be48dab18f436a4c9585de1f4221fc63d015910ee21d843f0239324e40f8c2a988f21342ce85110f062ef462744bf882212fc0e684c3094e13ac57f81670bae311c2ff4c9188c605e44a7819515e209a426283d8991f12a432642af86d600a401582ae929709a41a3894b15e2127c0a588ba82172f9408588d8991b120c55d4c8b80ca0b4c10a49a594361be223ec47d13492db602e8b6c986707746194c8988f21112173c29b05cd310e62187e70f3e0bc4427898519030bac3e84c43990213941a286571886006c3b2881f052d32066408850990f030c4164c819902321631487b8905b0aac14e82b102fe03fc082834b069e051c049801f10593206640881f154532064288c8111060bec3e88c8385de1e7a640cac3129e220c40f884f025a05e464084630c4e20ca640c4a916d21ccc09a4c7f8392069a63ec66b0ca922fe31e88be82df109c23f83a8809705bc0254c7b8c6e18c43e8832710a131e620984ec98ef09ec3cf49c99392220a63ac2fb1586144a096c63705f60a840964c7386220b8a638c2eb0f3d310e41e801b18851dee3bd852a98df2a5c37c4c6d8b7a21da635c1bf17f90a5e0b880c312920aac1a7830b06120a7415882970209306e40f80c302e22524183830b06121ee463489a1069e12ac2518a9b14a6306a634c46b0c5e20ca3aec4ad0eb92c7650d8b1c87d728b41a583eb0691319e2dc82f4869b15441bf8bda809315940e8837f069a229c4ca853b098a187c287850d10d60afc12880d90091319617c87f098c706ac14e82a898c302fc5a44b5f8916188a479c64d0c9218cc39988f29597099c13786b0809325dc45d86ad08121a2c024839e862701a41948313023524660168aca862703a4141835c8433188c1b38437086a2ac41b28b5e81bf0afc15d814701bd02b6189802712320b8c32f858f033202b410c46d58626009c18888f9176e246432f80ab032e1b52615cbdf115e2b041828c5295832c2439988af1176294c5604a63985e0aa2475c37306da))) (q (q (ReplayFast.packedGroup 6 0x191c30b851f0a4222bc3f9802b06d11d160c48aa48e87147c28384e08e8309442ef43e987d20f941d8473f86e201945fe81b90382124c39dc0c9088d004603080108e7303a448c47358b6a15c2398c465058502de05b879a8d331a64537472f8a12164a396c5af17051cae328835c8e4b13e408d40b7816e1f8c17888408e33030c4a142298bca15e424180650c1a0a040718593147e08a424946fb8a0e0bfc1ec82fd07360d22372c9610ec102de4208bf50f9a222443f86e50c5202da17fc2ff02ca0d2a372c3450036030c3b0456d8a8215142b646c986520d72362c2cf14091a3e4d587b48c5b033c3f8435585a60d54043862b81d20b2a312c5d30a960dfc58285e68be3174c38c40b7902e1ed461280b68a2703a404540838106144a23ec20d03c6022a112c22518390a4614889a2800f001c23e410b800e042a2f6c007122117a600388ea881f001c20745e3800e2f122ecc007156513e60038be481d7001c0754087800e021a13dc00704f50d7e003835e8793001c1e44493800e237a210c00708410ca6003832884ab001c12a433b800e0cea202c0070d1d0f2e00384f88507001c14143bf800e124a045c0070115033606685d90ead033620280cd077e265c05e83ca880b033407a85ed13421c52066c007093a1fbc07a80cc8797001c2ec87570e2a1b941af87ef0c52127439b899713563184324864d018a06a431986350b2a14ac38f89af08090efe1a285e9000e1d5c372835f077e1c9c4d0849d189a1fbc3ba80bd10590efe00383bf0dca0d7c1e483cb09322efc2ca89a10e6e12743ec87ef017a20b41588775035211fc29586fd0e3e29ac2f1838a8bdb189c50345e98e52176606180f50bb21b9414b87150c5221f439b45e786fe15442e98b85019e207421c45e38ab60dfc4a2850706ce14d42ed89490cb6115431084371686053a2ecc00706be117c625891e8b2317ac1978668825b2504096452f8a5e16422bfc86f025915f647a812c852b14bc14a433d867a04b2246c48d025915ee5ca812c83bf077c0964571929a04b22b7ca57025908de11b812c86df0dbc096456d939e04b22b5c52f114915a64d9812c8acf24b409641e383c604b229fc5e9025914262f1812c83cb079409644e18c4a04b224bc62b025911962b7812c887f15ac09643cf8ae204b21c6c52f0af90e2e316812c864715a409642f78ada04b212bc52f04ad079e29781e6858714fc096419f8a5e17b20adc52f10b104ee2f3812c826b14bc1c640818a5e17c203dc52f0af500fe297838a807b159c096403b8a5e15fa008c2d30415003e14985750c29001e09a834501020b0c14c803f007600f415580bd01861cac240811502c20d2c17c807b000e0ba42228223096a0bda003c03f05860a6409a8007001e004415580bd0e762a8c38a80c30e56120403d8a0d079e12cc22241358e6a0b0c14c803f055602f401d803d01861cac24088d2816f144c3f8808382760d2a040c007001e00443e182c3053200fc01d8011000e00f400789610e560aac24080bd022a05840c689750e5101ee040800f02b501060fa809303ed00fe01f87490d9201ea01fc2c305320aa40d4807b00820c8c23c873f09061ce40088007001e1dd401f84a90c92185c38480830356065c0d6872d114e1d0c1698285126e1d12041c2c3016e0a6415482ab004e1ccc5b484a90c9a19243198011000e003c53887150e761eac02486250e8901ee020832308f21cfc0088007001e1dd4394807b0e921cec16180b705320aac1548c7510ce144c0bc894f10c212a409a407b810201ec041873b05860a6415582a918ea067a09acb6902690c8e1618299087d08ae02889ec82fb05f4362415b892e1112020c011000e003c3ba832316ce010439f80c308c90106020803d08ba12f41618083010201ec313874b09c2056c45f83cd133a08ac4c986fb0e9108ae161808300220be4183873505d20bac115446588ca0b0a226c0d302d603fa191c2c305320aac01d803d017a04545f0808100f60d5c0c940b7858602040208011000e00f4007845f016e1dd448f84630e7e117431384e1092a03de24d8c88816f02dc3a4845f0586010401d8011000e00f4007832316ce281c239845d0e7218ac31384bd025a1d2c3188a310e8e23240b7872d0e860a640e88a6901ee0afa191c0b70e92117c16180410e760044003800f06461ca422681e915461c54313873f08ce23cc39c8abb0e85113619182c30532117c15982d512b62f82191c2c30532117c01d803d031a266a05bc2c3064602dc39c84670a121cfa05bc323016e0b0c0088007001e176439f86fb0f8622fc22688f88df70b0c39d8011000e003c1768aa30e5117661618509893622e2191c45f0586020c040807b00820044003803d001e1dd448f84630e7e117431384bd0e96006c45f82ed13390b0e39886290e960b0c008800f000e0c8c602872886471cc401e803f0a120b2c17c82c30c521d2c31e862f0e7e0a6c2ec8322815b18f405646c985e21cba2ecc03b007a0aac05e8113120206343a0443f802210fa284c2c305361cc400882cf087f257c5b3432380222d9c4b082c28627136451942c38e62020403d8083133a18a418982f906420b0c008800f000e1ca4191801b087d0c8e0088323087f25245b34323807600f4240892486271cc4317873f0c5a) (ReplayFast.packedGroup 6 0xff41fc80c50a7a15440e488010aea0c54189816e862b004418a875b08e21d6c00883fb07ee05cc2754315862a0a243ca431580ca23343ca43138aea121439f428f860e17da0b7c16f06e211fc259844082df0dc40b7847f0dea04d43ae83fe850f154c062427d8aa6031414388230aa60fe41fb87950b7209f43ad8a8d100211cc547427d850e208c3ca85b90aa60fe41fe853b03a21ebc30b83fb0cba20ac30e828f002209f401f880105c20c4c40942e188ce2d3213ec6710b72109c24285730c2a09f41e583bf09b6140a147c28f151a2002147c61f07f20fdc236839f03da0aa2143c55307fa0fdc13685fe818b0fe41fe853480af11c40ca849f094a05fc527834f110e20b4618894b14a6031434f8057082907be27684e901362c3a05bc409094a13b200dc01b002202dc3aa87ed0fba073e6308471116a2584061817305560414158887d0c360a7400f81cf1486130c480809117521b820e7ca6d165d02de00880b7029305fc2388a4f190d02de00d8abd0ed502c64d283ba802302dc058883b002210ac3bf40ff86220c52058c79b05c220fc05885b90ae206a41c5868e816302c441782e100221dfc2a9883f102e03fc3f181ef152e2fec13281cf03ea0d240d481b104a220ec29d837f0e8e201a07fc149016e0b84008877f107e205c33988430c6203fc14387cd1112239c43a83df05361ccc0978589138903fe3cd887f01fd07be0588149016e0b84008877f107e1e6c32188170fc61a0c1a781ef0eea06a40d8883b0b722a3437287c28457154c30d861f121e1fdc32385370e2e0f7c2c185a483df154c0f881ef05520ac430d861f053a0a7c487801d0c8e14dc25584a3166502c6317828f100e02dc008877f0aa61ed40e88393136e0a6415f814701621d843fc805104562b1c06881af0356090c4c88a110dce026c1d0836b07ba0f6c32640b18f6a00443bf81d101610e4e008877f0f6a0a3c40381b10726238219dc1b111c10a3e2c884dc829300443bf8149105e0a3c0e883b4851f00443bf84dd0292154c417879b05c220fc2dc8817051e117c23b8479100e1d840288ac703ee06a4313862f0a56210c3da83630742026c32c89b6851f00443bf84dd0292154c417879b05c220fc2dc8a8d100e0a3c3b087f900a22b1c0fb8263035214ac1b183a1080e18442e685370c3e185c19d80cf057e0ed631787b48677108425e86270cba210a147c149105e18bc3da80b18c4e1e6c008884301622edc07f414989ba14442c8880706fe05240d4828f0e36229a147c0110efe154c05b82e1102e07443da8629108618c439986608293137422580110efe154c2c8880706fe217c147833b06c60e6448d8148867713743cd82e1107e16e4295414980221dfc0e887b5039e0f4c26e844b0aa61644403885f0f360b8441f85b9016e205c20381490b9a0cec308414986fe14d4570861d169a052420e86b5076a0f5c1ea871313ae133a19dc2e1107e1e6c146862900350a3e1e984dd089600443bf85530b22201c1bf885f0f360b8441f85b9114e14ec30e85cd0a562d341b184bd0732101c308828d051e0f2c3f1801b0cd20ce419d874a8dcb0d8c29543d389ba112c008877f0aa61644403837f10be1e6c170883f0b72205c3b08051073e0e741e983630dca1e0e0d4852a8dcb101c028837f0aa627e40fb82630482026c308841d0b9a035457045918f360b8441f856d8b722a321c9c9350726288226ec83b00221dfc05b842b902e0b9e0d886c285c302dc008877f102e2202143c2eb0f35066614382790115042627c81e10212236207fc2eb0f99004605b8011107e1e0c3e6863703d2205c323859d0b42166432487330df21b2c31b887f1112031c0978199036900463c187cd17d603fc3f187830f9a0b84173801101fe1f8c3c187cd0f361b94142818900c208e410a8607014d0b9e173879b002216b42df8b0b0f7220ec07f87e30ce61e0c3e68285080a138437282d30862228c11a8807011616442f584dd0f3e0982008c0ff0fc61e0c3e6801105c30b4c37240118f3603fc3f182e70022189c31487b5050a0b84202867306ba10c445184f90b2217ac26f8611078210ba008c2e70c4e20bc31487b509c203fc3f1879b050a1ee441d856d0ce610ac403885f06fe25145ed81c900221d823dcc88d0f350b9e3c187cd01fe1f8c3cd87b90fa20a6c41d81bf0b720aac061876105a60b9a3e8c7830f9a02dc40b829b0c6e191c15585a30b36031c060887f0e662e423dcc843107e02dc3c187cd0f3621d439988af072e165441d81bf025a289c18887b511121e6c41d81bf102e031c060897317fa18bc403882f06fe2f623c1c79b01fe0bac3f142e193021d8210bc2a105760b840e4821704c103fe1a280ff0ec2006c05b8783107e205c61587b88f071e6c44687828f87201c2a8882f10be3052041c29913560aac04182bc8f0720ec1a280ff0ec2006c3c187b98c521ed23cfc1c9128a20ba3c1c0b703d2205c47947758c521a3a3a5c7cd0f6a30945e944318af22c62173c28911ae15d45d2806113a6083421881a5834a08ea0ccc19905cd03fe05b81710186205c3a4883b01fe03d40f4879b132e0d3c1a587330956090c0a38a5310e620fc0498c370ff2041207fc0b701ea03fc4cb885d155a1fe23a4c0c30556186c64f86468e8f15cc47243698aae)) (q (ReplayFast.packedGroup 6 0x14cc16183f10a82139c43b867b00f231243a5869b0da20f6c1d0876100a6000c0ec48778986118c480863b0cc618e443280db122e0aec127861908aa14cc1f88a2a90eb104449485d707b60e82439c4c306ee2df2438c3ef031a0d721bbc4c306ed21be183808290c312745bf83be8e1f09ac55746938d261c3a062cc4f0b360aa45b28ae90189217e4e682be90bb1e9417587d690b3006c26e485192c20bb43eb484f8c861f0a426c6470c36185c31986350556147c32680c107b60d941f947c390ae1f0c422c6c30f8f168c2cd859d0e662da405847c390ae313c0d687c710220da43e188548f8f156c323861b0c2e18cc31a82ab0a3e03041b247c383621e2442b87a50f8e1dac06182ab186e186c42587c30c8d1f1e3d282890af201943e387bf05a2085446b81a90d86212a3e3c7a503d230dc3e3884a9087019440848418c66191c41fc5850b06208a41ec6490c6607ba41dc579084e0ec2419c24f174d05b6347816c905f1ee43f6402b805600a4158482d81620aa2415c3bf0ca90b065618b270cea09941818348808b0b0415f8305008920a62e98ae1087220a429d4827952e19d2411c55115a9208617d80828df7151437d481f8ba628c42fd84bd080e134a40ec46709862dd240dc46b12d50f2e1e58610830f061c0c7808a896f12dc26940f9860e03e240bc427075d204e2168010900f020403f842e900309dc0fd47f988ce0dfc4a281c915ca082a2a7c5790a9d02be50d8517053e188c05782aa8b530f7c2c183ba838b14245d286f50b52164c2bd81c50346178a39cc07d0e7114f61f7818f030e14f23f9cba517711fc6256885a8fdf0dc41ff86f50fcf0fec25682a28fc725844c346f18de21c3a3eec6e90ced1f461fd84ad145103160628c308163031405842e7818a0b9a3e6c0c51101020e06280828f8f03144794749818a1d221b4c0c506d11bee06286fa8f87031464f4297818a0a5a1f5c0c507d512fe06284be8f73031461547b5818a32423d7c0c51059012606280488f570314565479f818a28ea3cdc0c518ad086606282188cc303143304689818a1a223cac0c515811dfe0628c528ef3031443c448f818a123a3bac0c516191d86062882082d303140b443d9818a0f623aec0c510e51d6e06289c48d4b0314352474b818a2b9a3a2c0c5153508fe062823e8e7f03145fd4045818a011238dc0c510e11bfe0628b7a86cb03141b246c3818a1b0a37cc0c516591b960628b3c8dc3031459446c7818a283a35ac0c515611ace06289c28d6303144b846ad818a2892187c0c5061d1aae0628a2c8d3303145394695818a22ea1ddc0c507751a4e06286928d1f03143594685818a1bfa341c0c50d6919fe06286b08cfb03143564079818a01e233dc0c50d5519de06286f88ceb031434a4671818a1eaa336c0c51681196606287f28bef03144b9431f818a0c7a2f6c0c5114116461fe84ce838b002400981c4839f03140e742b78c3e0adc29c4589830e022a2b6c47b13bd158e0c6811686470c8c48444fd89fa16ac32a454f884e185229ec08b050614fc309452f890a063426743698b3a0da2171c63705c50d36234834c828b18f40a2450583d22d82281c637125d14061e08c1082130b4c08444ff89061cfa27ec28f0d3113ee2a78c5e89ef158c62e44f585a61d12148c1890521001e167800689e701fc2f644f18aea272a277c4831379006e33c801a89cb139433f44df89ca1a0a0c9c4e5032512ee27284ba89bb1394342442f89ca10ba219c4e50865136e27284de8023140c00844d989fa004226bc5010021135627f801089a713ec00844cf8a0a00420c5c18b0021063e0c78010830b06140084187830e004225bc4d3002112be2578010895b12b4008418d831a004223ac475002111ee23d8010890b121400844b589ea0042259c4f10021127e27b8010885b10b4008448189e60042214c4290021109e213801088ff13bc008442b89b60042211c4d70021107626a8010882b136400843fd884600421fdc4b300210fe625b801087ef19c400843ef8cfa00421e9c48100210efe25a8010876b19dc00843b38cda00421c9c67500210c4e33d8010851f11fc008428787de2b220c8c55d0362064200dc66b0cee006a13ec5af1211064632a8595032106d60df812c818b03140da84e1105506d606281b50fba0a3c1c587ae836b209c520863d050d05be09882aa818b0ecc1fc83f7018a141c28781b5002205bc400855108da0e641cf802106d61b9c5b4899082df05bc41580c50a0e206c1fe83f907ee0dc418988230a9614ec2fd859517021de40e886290f5d06d60628507103606d4411827d062715b43ca427d818a05bc415861d07f620041708627102506d606285071036143c30f83130fba09f415482ab004e06d436380c113210c4e062861f0626257c3ad431590fa0aa401381b48627152c1fe83f9062a1ebc18982d307250c4e18a87af031a05bc41586750be60314283881b0c3e0c4c04284db066219a4297862710260ed444783f70a56149c1b185771002119c4c643b58a960ff41fc8393969e1de2189c3130726033c632439382de20ac062861f06260be420288910ef2256c53f431386260d7218ac16f0c5220aa189c27b0f2905be0628617148103160b7881b0a8a03120b7c16f1046152c062428785da1f1a0b7c2870ef2) (ReplayFast.packedGroup 6 0xd6424f4531819e2d44407852186fe229c30e8458894b15d4327847c893f0434164820a88fb18a427283d288af214c42b880f0c4a20da1eec0cb0ead0c06438848500f509fe2a6837f08ce20a211fc65f0c7a1e320f1c2d10416042403086c882af110c0ab807d013e047408a88ab19120b3c079403994da0c7a012c0390ece00944b087d2804b1e8401281e2807300e41e987a1004a214c60b802510a600e414d887f111202f456f8a1510560c0452a423781861eba01cc02510a61e8460b80390f7608fc22b40c58c92156c25286470b36031405786f8804b00e43dd80250c62115a012c983004908ae30d898283370dfc41a4025846e1d9c012898107161eea012c2370ece1d24423822b0f0a030c15881a9004a15445fe880c804b030c155861f0c360ac40cd896118c226043a48171069e191c4cb86870736252439985a9003e009429b80fd0266075c0a386cd0d820482115c2370ece05c406181e904fe14441ee82ab069e0ac40d781eb04550f7611b8767018605c401c81e904fe258415881a90ace203449c8473069e0d2c0a3829704d6099418f43b187ba0f5c1cc4237876208dc23e80b9017a30b4288880d0c5e20d41c58997055615441bf84a30c36198223ec49d00721eec4d084578c52215222ac20307d3062c1dbc18501150ec611b8847178606621bbc62f191a04d41c5423780721eec3d08377046e0664635884683330664361437787a61e1413f8371152e19642ca852b035206ec1c282c30fbd09fe3c282e7108d08de2a0827f00ca0b4411b8915037a06dc00c419d942a20aa01cc29913560aac01c88210fa500e601380bd0072144406082e90f0a1a1c0ce8197166a2152174ca9701060c0c182873f0d4906763d0819d03c70bbc429419d807214440f4868713021d9c0ef81a917fa20343d08595036a06740cb88a70c4e20d20efc64d093a12a405cc3d3088900e614c8847007202e442982a9033306b40d987c7109902e64108c18807327ac5e183b7106a115401c87d305f602e45a38766817321fc0d48889017a0bec2a0829900ca254413180b90c5a045205cc161069d00e622a83b7106a2f0c4f5815b0a82211c3d08299068a0acc0ef89810ece019443e82a9017a03040d48a1b007200640718199041e07240f1808b011a25f44db80db060619d201cc541001213bc1b983e900720ec40368433095a127c53b8377044602e4079815d05d111561db88351786117c241828f0ece035c45a441b84821d721dbc15b092d0e0e0dd82c3088d0df6067897c86ef046c08a82d5058609fc0ef42c381922e6a13fc54109fe056a13bc28f084e133a0fdc3d3077e22aa056c311015907ce18385f4800729c403c800306220c1c3f581cb8faa0bac3d1417d84fe13e2051c48310b501e60018311060e01e44868003060e0c444aa800305f20c1c18880a302fa072c0f982ed0fa611944d6827683e707cc3aa41cb88c6072c0518003062e0c6426181fa83e70bb43a941cb80f205f4051800306220c1c17c8541039606a40f987710ea61f0413b8b250fa509de16986790526228c498847c83e7000c0be8079060e072c0d48541014607cc31d82c305da09dc15a855b13ce316a161c2d317650ad63f487e5120a15c213bc5570fca15f43c741f385da1d520e5c00308c6130c15a82a880f3028c00183170632130c23182b5039615842b281f30cf601e462487010e42186455585dd076e106c273816f09d507ce0e5846300060c1c261837701220b0c555861908ae0ae413b81f28587072c261846301220ddc00180a30a82173416181f3060e09da161c1c905722b5c1614277835215842ae854114a2149c2ae87e505e21e720e5c4630146000c18b83190986072c0fdc1fb082e28aa0fdc4c3097e288c6248995159e17442eb8a17094e139a0e5c1fb08c6130c0be80a300060c64188827710e60ae40e5845708b610dc21a837d0dda2bfc1c1437d8d821a2c0908027004a28ac04c813284ef130c15a831706320c1c34c867b0dae0df4290845708aa036415c827714ba07e43458395033a139c31184a70e95148633a843717390df618c83170cf61b5c34d83071446315415c827711c507ee001831706320c1c1be867b0dae293400183170632118c261837d01460ae422b845b086e07ec511437d8986118c1bb8c0083f7000c18b8319060e118c3b081fb06ee073633d8a8882fb028c001831706320c1c261846301ae0ad422b845b02fa0afc30c8437086a0df4511867b03922aac36b85cd058615040e680510dca24e443a80271001073626180d708c6116c1be8003056a0afc0e480a308ae186455585cd0586150418b831902fa01e439086d1144610d430e830703b2065c29081cd0bae0f7c38d86ac8a4315042ee85830a4214c43c08465108d14c621f803d0f09028e00184c308c6028c06b82b508ae116c15f86190a662aaa051c0030986118c31c81d10aa614c405182b58c420ad422b40a381460afa298c4c30c3a14c422a40a39796028a298c6170a622aaa31cc00306220c1c17c84c308c618e413a854b0572054a31cc4c308c618e43b887530f821f4c16982930cf20d740b0807509d21f3c24e8a7c8c770bb43b9463985da2eca1f8c06509060472001cad90986118c43289010cc6245c06d80d90c3218ec31c85cd057611540e4824f06fa))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc05d8839021207240cb82cb029e056411e83408213229c4a2850f0d0d03b607680ba80f7018407282d10c5213cc064811280e701cc03d80c901ca02ec08f80070fb60b4432b8bf10f8a1bdc27980ed82460ccc04540a184f217ba039c07300f718a4408407380e6203401b82d10cae174c317880501421bf402e80cb01da13cc08481fd04160844131807b0bfa0de44b741098392078408483b681db044c08e80cf08be056c1e940a1800e1f6c51a87c514161e4a039c0070fb617cc0f48073118600dc31488110142066440740a18f260bbc60287c480e70b4444a879300da1bf40ee81b7041901b602e8b70806f0b442a0854b0aa215144068809006e235c3c94037806e06fc3c9403780ba00b437e80e500c20b4406480bb006e2d6409287f2806f0184168803702b208340f0808a806f03941408159019202ea016c2d103ba06e40d38c3304a60a0414480e905960cd45d2822c800f001c03280ed020e00b401b81b9021a028201bc02d000e03b4083810d01ca00be2f184468033138c24a8329085a133a003c007006e00b41c582d10c5e00bc00c8033037a05f406780e9010e084c0e48799045e1e4a01bc02d05a206840d288fa80630cac315401980620f4c017810f071618bc3938037052600643148152806f00bc01883d305a2084c0e4810f071618bc39386fd05a208bc067817d0c5201b2018c02f021e0e2c317889709f20b4409488ed019e021c47d82130dfa1c9c0e4822e805f0e2c3178135021e225c27c82d10906017c4768493010e23ea003c38b005a0b4401780070af204d401b8483122a01cc1d58129019e00c43148189033e1c9c00c819b0e29067e27a80bd005a0e2c0db819f05f20c840f181a30f49078e01681a911ba1f4a0d1c5d3047d067e49884e50ca211020c4c43307ca1102018c38b000e04d424183ab031a10a41948031096a1102094c2d103c501ce1688915090615dc2bc8007005a07fc10383630bc60e941b681a3036e080431482d1122a001c1c5802d035201cc0c484f90652236413085cd033e0f3409488e1109620c43e7863d155501ce241838b005a06a416883f1017a01cc14883290062139417688dd188108061c582d1031a23b421d84cf09b201cc1c984e305220f34194808b033e098201bc135006e00cc24184ef038213d41d583e5086500be0878201005e086c3148714843700b40db810b8c521e92017c201021e18bc085802d005e1c9c0db8798805f195c087838b0c5e00b40ff820705a2119c10d818d07a623b401783c909c609d42f3801884eb063443883ef10260ca2017c18d005a081c1c582d1036e06e403d887107de0ca4216802f099d086e1c582d110390806085802d05a200cc0e0802d0c5206f410087a4840b2a744198ae084030e2c01681bd0c5e0b4440e8798838306341e9811c821700b408782010dfa07040854201805a06e4085410f81ca03240be410b871618bc402802d040e0b443148811040205f405080cf058e042c1e9835d14e2043a100c03301921bf40db879283fb06f43c941e391b21c920bec2d111b213e408940ed805a0b440fe806106520b2a071c0c9043500b6076817d05a200b408d80e307a500b60f180ed005a0b4403082010d9105f60f181e1005a05f20f1c02d05a2078c0d2c08706a218aa0bec0e9058a24c40454153904a1c52071c0ed0c5200b41c582d102a6078c1ae81dd06520b140308a7f01c6046a0a9c0ed0c520e2c168808706a203a446d82cb040223b408980e38906038a084c4c302a503b60be810880630b441ae88ed010d00b631780ed005a18a441c402d806206940f084f901da00b416482d10c52210c08d402d81da0e2c01881a503c2081427c81dd03920b4411780cf0c5200b40648714845f119c29040ed834a0b2401881a503c2081427c81dd05a2046c016806501da032437e40ed834a0784168803101da0e2c10281dd08ce20741f78625058503b601881a503c2081427c81dd05a203b4016862f17f103b601881a503c208140ee80e501da086e0658726840b13e416884f50a26045a0d2c38b05a218bc1aa820b00ca0174030862906520b2c0728109020e03a404580f50062010c0d282050c62224c32442058e2a069c10d87a4834b0d140d288391022215c2338313148e104457e41a5819e043c5a8872b0889043e087880f0cf20c4c406819b88c6056e2618274821f119c087881d07de115a087c81d0625038e065806d8c5e038a018c48305a20d4c31783590716042c22f80f5040a00c407280e9021a082c10a81c903c20774180807b01161b1433c8609134610f40368531021e1e4c4a2881d1095043e53888388063081408782d10c520d4c46d862f07160f4c01880cb01c7032421e403187a60d4c16882cb039218a446d88d90c5e0d641c5810b08be044c53f804300ba10f4018872b0cf211240ad836301c620344048a031021038e1d0839d0822066a018c08b01c60bd40d2844906f600c41e1822e834b022c1af898b07860692087c35305a218a446d88d9040a18bc1ac838b0c9e11f44388605042a0174030810f01161fd41bd844906be10f639386fd103a1c521afc0bb024a12ea102c35905a208141068c33042a2db40f080610116149c294864f06be11f40718c66840b0b441a9810b094a127c165852b040a10f4089449f85a2) (q (ReplayFast.packedGroup 6 0x5643d280c501ee1e6407a823f05be141c1648363058d0b263d0855f0592206428f42df82b213843d242c98f42004c3c5855f17be0ecc2088867032a0e8433a89af135606cc5f742c7818a1e8412980f70f32110c3da83d28433147c54f85070bc10566288838f01ee1e64009878b00f205640cec3130f1e0c1c00980830f1505661e98402818b03142f9838f01ee1e64009878b054a006c3ce855b10fa02f410c87a500f20f4c0ac819c843317cc32a8595142a24cc0ffc3630e850316009878b0f4607fc3ce8299135e21f415481ad043203144f18635004e323c162c0c10ce10866009878b01ee1e643d181ff0f3a0a6411f855b055208643d281ad10fa009c05e89af01ea0f4c221836309c20dfc060899917d908660d6855b0c6212644f1851704310b0e25e82e083ff1e8c12985f303fe13843d28a71017107fe28880f70f3208fc2a8837f03fe1ccc42083b107750a9600d8a7c84f3094c221423f854a08fc13c87a4854b119c3cc84730e9e03de00980f70f1509e6236849d077e301a129c01309361e2a11fc467047b189c3cc422f869a1e62116c0130f1611d41e98799069a1d3a0f5c6330c6a19da0a2c01d004e07da078c2a5178d01de2fe823f0bf5017e35c826f03d619f406f80db057d00d62a988b08063159452d40138c52004c02f83210f1a0be43b287a4802718a43d2805f068a01dc00987a30062051400388cf059a1d3c0e783bf051e03c401a88d8828b01dc3d080130f46006c31487a5006205140cdca7d0ae60dc425c84b10dea284a0a2c76d0c521e9403b80130f4600c41c7879d0f9215740cf40318f42006c02f879303361db401882cf0e9e030c23789e5105500c63c9819b0f42017c1a2814504c60a0c018874f039e08b2018c7930eda159402f818300621ce40e483d308f207d43cc81a90f92207439a41458eda006c02f82ed06ba1e340b0829b03ca1d3c0c684f908da08f45b482a90f922e740a28a7d0cea127463c41e588e61c620cdc05f000e0bb44c4401380ee1e8431487a500be0d140f2819b000e233c166838b04a61e4c2a8862f0f320dfc117881d0a8e14441f781c90025094e02f8345119e1e84003874f0b2a23a4108c3ef0a9d066e0f286290f4a01dc3b6819b05ce1e720cdc7a10b2a1db41c58a8d0a221e842ca82110f26066c117c46706fe20fc1d883bb09922ffa108c5650aba1e4c546879c83cb18a424c87a480ef18a43d2805f04221e8c3188345056608bc1c5862f16d6174c518879902962aac26481e504a616842cc86850d1e1b8c381831b00ee0934121853b06fe2bba129c9f50bfa17ec121823f81361c6a0f2c7a305362cec1e981e4845f152c1c542118c5208443d2422d877e0bb43c6896105361d3c10dc2ab07a62bda108c05f071618bc2a585d30f32084431e8aab077e0c4c32a859512c2207c1e9874e8423017c176878c840f0dfc3cc42018e662a5c584867683ff191c30d82ab017a030c0ef874e83fb1674361865916d2286a0f2c9610e9d078e50a8a1309721952085c37f0761017e3c7805f0e8a042a0f0c3710a55071e1fb8568834b094412283488347141c2a2847308d623840d981ad18c2068634586ed0d9a0e04087c5350a72093c0eb405f80be1d3c087846b033718bc3cc410f80be042c3c782970e9d03965b5830b06121e5205dcc61029e0a745a5409993921d3a02fc10b00be1e743b6809906ee1e4a04cc0bb0eda02640f081dd05e6017c3ce838b005e0b4440e83e90dee24ac38440bb8eda017c3ce838b005e0b442bb85750f261e8423386290c4a1e9204cc76d00be1e741c5802f05a218a43d280990aee15d43c987a108ce179a04cc05f0f3a1db416882f31256026405d80e901ca022c38481b9044902ee19980bb059502663b682d100be1e74179892b0c52018427988f70dee1c2202fc38b0eda043c3c98065005e112c168878f0566151409a86290f4a120c02f819b0af21e8450185d3033e06a40d6820b04c60d3c1a48b9301320c2457186aa833f0aa45b289e9053a0a7c0158a58833708441d681a916c5017e03282d1122a00bc22581350392077450187090f4215e402f410f8eda00bc2ad82b30336187c14e829f06ce0e2c4a2810f1045066e3b6802f08ce0acc15582a9004e06b41c58507128a0dfc41188f1021d062617e83d882fb16bc543415b88d20dfc6048459169a1a3c06a870a82b312c4201415387a6158a0a8c3ef030e0d72078c31301e216241ae40f1831e0c4c1ae4035806a271c2224013859a0b2c1ae80f1031e05440048013038e082c2ec8066821b15e4086405989060dcc58b80588047128401184e88253168c34a412586c62fa2091c6d30d0904360328485102d03b616f861b05c9038e030818b023500be317802e813b04d40f2402f8c52001c3f08839005e0f4c5388c05137220da017c0070fc220e460287cb05a200bc07280c90dee046404e80ec805f20e4168810d01d2048c39380e300ba04740b084f3069e022c13181e1005e082a091cc0517821f2a086c2d10246236c17c834b02c2046c08b8061017a222408687ca82471c9c07189be823f0dfc23384590c4210dc15580c7153a2b8422c824f029e18845a5410f849e053a086c33301770cd4045407b80e60b44072807b0c52032407687d7111221fc07280a9000e0b4415981e9018e) (ReplayFast.packedGroup 6 0x4a052c0a5085d043608b8b8f023103de20880f681ff18f407f40c5853618f4639409987a22862035c16b063201aa03cc1730f21008e2f988cf0af21832009c07900261e2c14c80990f46008c1b8887d017a24cc154817d0f05008e011878f00f2004c3c5829910fa02f4061874f0552120c0d487c905a601942858119010e033c42f409980f2004c3c58299055206a404c87a1018a19342ca859d03c21e72062c0130f1602643d0829905560aa40d480bd00f20e3c24e80c506d21e72062c0130f16159c09f83ff17fa120c3cc876d0e9e02be06b8b988133004c3c58299055206a403c87470be6004c3c58299055206a4155807900461e3c3e488cf0af2322c057407981321e9427080790f46004c3c58793047e15440628b0905320aa443e802701321e940f1849d0c92193431a859d0b421a1433b86a30dd20dac0ac80f50402189c1038bec820706b431a8364818b004c3c5879310fa0314011878f01321e943d0867300261e2c3c9823f0aa221f405e8103045a030c313874f0f3206341bf810d06c6111a086c399073a101c0218011186a0452081c49d01321e94009878b05321e4c11f8551055221f401380790f46192431980c3018206643a740798f2608fc04c87a500261e2c14c8103055221f406180c701821d3c03c849d09620efc25c8a130b0213840868199847a06a4011878f00261e2c024810906fe1db40cb8995119e0b4c343877908121fe2086c0130f1621f406080c705320aa43c8817702ce189c3cc80490212065c0ea83d90d0d040e3d2855109c10266009878b05320aa443e80990f460a6436a878d00460bb43c7409980261e2c14c80990f3a21f44d0849d12ba0dc43c980c5818a02be061874e8133004c3c582990c6212642cd85a305522684057851716be19da022c59d0aae2c8a011c04500461e8c009878b0e66307c04c87a5060e18c449189a10bea0d2c5b784ab012e059434a40998c4e02643c980130f1601143ce80230f46040c08683070f4a1384094c54503310436009878b00461e8c3dc87a10952109c147849d0696058413b84d907ee12f44c987a482071e6404c879300461e8c009878b008a1e743dc8103021a0d241a5809702ca04a412089b6825304a43ae410d80261e2c022879d00461e8c3dc87a1060e0c1418187a502521db42708505026a04343a7410382f2118c6478883069e168c181883c8133008c3d180450f3a156c0cc404580461e8c009878b008a040c3a780990f261ee44a487a1060e1e941fb8627045e1382085c475088902660818371008a0a3c3a780130f1602640b883ff08861e6405e881a8207144401187a300261e2c0818793047e031424e8649134218cc31a87a50f7219341dd86270f32042c2704103808a0f4c1b882790133008c3d180130f1602645468102813312740118b890f450116022845f08da1e4c1b88252808b008c3d180450f26066c06280988337004c3c580230f461274561864d0c92066c2c386350f4219b42d086e0833717cc24e80230f460674288864d0c92161c31a83bb07a212ea085c5510215011601187a3033a14441b88045093a066c3d085730dea284c1e887331306193431983ba808b008c3d180130f160114081c7b90f410116009878b00460ffc3cc80030f4a0dc40ce857301461bd43a78a130a0a05fc06b85b706de1db45ea810303a20c0c022419d80461e8c15e819d0b2a323a129c253088d067615e819b090e144401187a305921e4c11f819d093a1924326863302f202dc1dd42c983361e84009878b0ae60dc44d6852c857b12b40ce8793048b0a3c3f841e3833a1e4a0cdc0230f46004c3dc878a829b16345544141860622a209bc86903aa0c0c4354121860a0af202ac05515f5034e1a380828047066c011801b0f4101ae0698141098e0532011c1e300261e2c041819b00261e2c14c82c9060e0c1418187a5076605e412282ab069e292c5b480c704e21db433e82a910c61a9c36081a900d6008c0908bfd026e1e4c24e819c848b0ecc11f84630f261e6432883fe83c7004c122878a8337004c3c5819b048a078c415819b02f2195424e87910f262e0c525876c83c7066c009878b03c61e4c4c082290e9e1e7403c84b102f9078e0cd80130f16078c0be82458f3a08a62478aeb17be0c141ec41e3833617cc009878b07820f3425885cb014609120cdc0130f16066c3d2830703c62854258819d0f2625243a7887d09062e7a0f1c0130f16066c3d28307110620aa0cdc7a100261e2c16e8c7d10562d6c24e817903c6066c3c9823f129e020c12183050d4a2dfc3ae419b85921e34009878b033626ac43e87c9018608a43a742dd80261e2c14c859514a2194c27085450a0e2bcc4ae42c985ba0d14179412997ee19344f1873302510b1e311848b0c9109164c0874e83ff0a644ae419d818a05663a7801313021e2a07bc36303fd014e20885fb048a0e7c5ab81f100a61a6c33d80db1531031606287a100261e2c11f855f04a603dc3cc815906c611141e98003082207fc3d2415782ae133a03cc07902b3094c224407982b21e7407b879900261e2c12982c70f4a01e41e98adf02fa067432a42c784a60d8c06287a10abe03dc3cc823f088a0f4c20881ff87320dfc2704159818a1e842af80130f1605643d282c70f1e19bc32a859510fa02f40ff8448858f))) (q (ReplayFast.packedGroup 6 0xa8444881d1057e255c06c8755016a035c31387e081b3034c4c280d912c21da206cc96114c9034e150889105f207445db8957006a173406980f101b225843b540d985420afc5db80d90cd21054096896106d904b661d876881e3034c0e882a1057e033c44889570aa621fc0d8887d017a03c43f5811b81ee1f92078c01310fe06c40e881e9031a08bc4248a9707a60c3c08a808d008607e41378853078a2a3409840d9918e0e4c3f540d3806a07445db893b0f9a18dc39986470c92160c255816c816b0bec48140ab83a2024614c80f103560aa201ac3d1006a112c0d74055823602d408e404f86e221f4020c0bd088d00d601a80410aa6074402781f904da024402f404f8082013c1e880f503a2154c055853b03ea17fc1ca805511de2bba055c035008209b40f88013015604b43f540ab802600d443f81fe80bf004c41b82f10fc100d6020804f07a203d40e8855300be00d429d889f0c3e051c06981f70f561af4135837f01be02ac06c426b80be07442a9889f028e07d429d83d101ea013c0fb82670d061c1c01a850d04d617ec2d083e684d717e420c83d515e907de0fa85fd0bfe16841ca841911de01520fac26f077903661ca85ff03e221ea069c3d10aa6074407a804100be227c0a380350c3e07e43d586bd01a6154c0e8804103f20246133805f113e051c137867503ee03645ce4041812204d402083d1035f03d40e880350a1e03c614c82a910fa06bc1f24041802603c40fa80408263070c034404187a2013c2a981d115da04c43ed818d01e2152440485b907a607a44be89bb019e051c06c8041173a0bac0e187c510fa0c3c05e808d175d04c62a981d100be0c145eb813083eb013c1e881d1090a109c1d4897d137600d42a481470c2e04c43f283ef03e904c614c82ab0606192409886a483eb013c1e887e503ea0bac4258aa70f9d07d621387e506320a3425683fb13622f72078c55307a207445768549108e013c406848506e209140098095070614aa04ac5b10b8a29da048c135009e0f440e88553012220dc4298aed101e1214213854907522122048c091004a1094009409186a2013c1da40898a221f6c3f587e9120a2a32027c1d10aa6227c0278463006a187c1e880f508da14ec1c086f30d7e034a02fc55310d9013e0e88553113e00d429d886d028e143c02f8303009e012406c8453012209b413583470cf60222048ca5d03f21a340488674809f154c436805f006a143c30f81d1113e14ec1e880f506060c1c0a381d10aa60254027867f0d7a034e06f80ab10f902560698a5d05820aac078868c809f1c3c04a804f028a1bc41c041458f6213aa020c1f50082090c0e6405f881e00d4286850f0c2e187c0e8855310da15241e880f510fa0aa40788145173a1a2c35c80df00921be443e80f1055206a4009805f078a105c212c85305e21fa220bc417151a203a20bc2f1181e1f6a200c85705e21fb202fc4010486017a207c0350c2e152420789831091103e2a9886d0a9208bc3f282fb080708fc3e7440195a607e42fe85ff012a0f5c02a85a70d5e1a721fcc1ff00250f464c083d0857b0efc15e416b82d61f821f3c7330f350f461e883e70ed21f341f385110ed200d454b87330c2e143432c8b7707750f9e550895714cd0f960788abe87a315243b142238446004a0f0c5070ba62be443481e107021bcc37786dd0f3e17ec2fe841704e50f2e1af8754874b130c31e8a3086db0e941d983130ed60db43aa43a5845e0efc1d28655079316cc00943a58eaa0edc3b383a50caa004c2e182ef0ec61d4c575848f03130bfc0c443b786a20ed61da882a86b30d3c1318358874b12bc1d243ad86fe25921d5c5bf00250e961fc8be286e71094009435f86e60d7c3b443738c62260c1b6c35f0ed20db4184c63116de0c242fa436d86be1da424c836d06960c2c3ca8bf30e9a21143b384990b2a004c1a0876286db0d7c3b486310c92128c24c83df0b2a004c0b281750f2a1a0c34a87670e26166c2c187630cba13346098c37036a21043ac436b851e216a1b4c5c700250d862be801286bf30145504359893a19444d4430d86fe25da123c30d136e091c07643558b72004a1a9c82b06a316f4009434d8796004a1a0c5750a450cd61cf8b5507310c862468012863715bc4908a7c8633109c297430187de14f430a84d708460a0a17ec1bb00250a2e1458357014d0bce00b800d002a0d820dfc1bf00250b9630983e7013f10bc200807f013e0b8647d81e685bf13145c542dd86fe119c30b86191382229a164c42707ee134a15ec427096e13f215ac9d300250436067810c84f30a34009425385d6004a11fc2ef002508f6051864b121108be1788012845b0a14009420792c2300a0ffc2eb05e21f520f6c7dd06d5078e21a862309222d320cec19d09d907862608adc833b1224275419b84a2263a0ccc24d03ad05f60878bed0d421b420acc475081d04b643f82ef0f8103de09f8159025a004c17789ad0f820a6c1df852b0a4e26ac4f080f70daa05ae31387ec81ef15043ed846d0a221f8400187ed01ee1fa415a857500921dca07bc46d01ed04b60ac87db027e0acc32a801305de1f0400d87e90abe07fc43e8363017a030c222875508be32241e98a630fc210440d4839907420dfc0968773152e07b4027830f136d05661b881ff100626b45e7413f8b86) (q (ReplayFast.packedGroup 6 0x212c6288045020624ba023c019006e1dac04e828d10ae02cc3fe8b0918c220443c480c30e6622bc15589970cee186c31086bb0fee191c56680470b2a06d40b1810102b60382059c019006e1dac42b8789109e212c2bb80c30556186c1b8864701660ac201bc85705d600643c4803706ee1efa01bc2ef0f7e00643c4802f10ae204423382ab132e186c30f829d0c8e0f7c1c5803706fe21040878c0902450bbe3df80190f120e0c40880bd05de1f5c1c58037071600bc16883d3040a0ccc067811e87071efc00c8789005e112c42b848500ca0e2c42781351016212a177c8570c6e192424e80b8840b0fa408e811700c2144a0d0c363028711841fa40198f7e050c42580190546215a0a1c7bf0032215c0a18855054a0efc3df801910ae050c42a85b5152e0a9424e82ef013a2eac2c08a8d102211b45b48c63034218bc41c837f132a25dc33b840909ce0e7c1cc84c500422eec10241a18b6a1cd40d0872e85df15742b2884b102216d4546414382861efa151c23f0701050e00c8857127e006442b8a9714961cfc524898680331f340f48855013a1dac0a187ed059e0a8c24e84a907de063413b83d30c5e0062151c1430fda05be473885c82872154427884b02860994524894f06920d3c3eb825102de0e1432481a90c2e0c642a9819a82df12740b7861f0545050e5fb8855152e1964399884f10961cfc33a834b05fe050c3eb838305de19dc24e84a90b521614151c09d0ed60f4c1518be71156204438a856503b60e2c17e8c7f0a6d0e0e25583e08703256403a436f825a17f41208243136d0d1e0b48bac8683104423683a0867b065434a433b876620aa18cc3550ae10c4e0c1854e85f709945e642f587de0c620e6cb9d006a07444dd871d01221d042c588a68063104c01889f904820732177c649121e1934319875b055104a612987c4813b027417787ec813b05c404e89f3013a04a4178c0c310a21ebc3f642d787fa30f204ec09d102204a42f982ef0fda0d3c16b834a85df030c444885c85af030c15ec24312860414536804d0eb9027607a838f084e0a8c42582bd013a112c24b85450a0e31840cf81a9036206b40d987890d16060c37686cd070214d429c810f0b9a07241598613041a0fbc16b42bd871e15042bc83a30f110276151884b051e109c061812910fa1efc1588105035206c4021878903060ebc04e820e85470a3c213857306e20ea412287ef0dea0a8c09a85b706dd04a607a847108d61ff441c81290ae61fba094c45f08e203d43fe846b107204a415e885705d7213c42542e184a6081a094c0c30036215c07a87fd08e204a44cb82b1093a06c41b5884a825311c400d885701ea1ff42358839092e1e242bc87ef0252212a162cc61163a1bfc5d081ea84eb0d54292412181b60482034c00900d2015200cc18d0e720a0c438801904e90afe01787b2855b155456a429585c2084a146c0c50f0907fe3f6876b000e1e220ccc5450a0e147c326864707b607aa00bc1b1035a06cc2838545053e1fdc34586d90e3a1b3400b834906960e6c04b8b5c802f1d040cc8536801b005c00640cd83fe164a04ac5751749005603881bc801b005400680cd0e79004e04a80128517100400942898682004a142c28b002501b603680128143028400941c38386004a0dac1b5002509f62bd801284f73114009426f9402004a135cc390025093e2788012847b30dc009423b93ba004a11cc9f1002508d619e801284670fb4009423184f6004a113ca0b0025088646b8012843b0874009421f8462004a0ffc221002507e611c801283ef08d400941f58b62004a0edc21f002506f611d801280df01bc00941bb8b8a004a0dbc5ad002506be0db8012834308cc00941838512004a0a0c035112205041828ba6818b004c062802505d61fa2062c0c50fa606840c140c5818a1eec3e9816d000e25843b3415380ba0702062c7d302da06bc05e80c30ece0b4c0a980cf018a0e4c47c8854818b05b40d780bd01861d9c0c682d307e206ec42983d309ea1f4c17a828506ba101442a88e7025e03120ddc18d07a60efc1898156835f1f4c15082aa834308bc0b64183930a214a0b6c0250fd104c60ed8227034d03ae1698085030603aa096c24f04a226da08ac14b187d03c6238846d0ea21eb451f846d0f5a11c43a881150ede03c43de811b0f6e12a43618645132e193439981ad03660b1208dc57709fd03c608a876f01e2118c3d9846d0f5a046c5da872d0f6e04b443f89fe825b151428381ad0366004c1778c2f055603040d0411b92f602f400982ef0259045623187b308da1eb408a811b0f7a04c43db81b101e2117c0b68b11088d04c61ff827d1769046e078855308da1eb4238875108be0e8c3db8b8d11ca08f405e81a9055904560f484630f6611b43d684710ea2117c08d81310e6e039c064811511960d5c16a413181e2154c23687ad08c61ecc22f86270f7e05b409887bd00260e8c4ee87b682db0d8c1b8833b0f6d04c64d38440825b30bc155411b88da1eb4238875108be0e9c39d8737088211b43d683a701e20a542a984630f6611c43a8845f088e041c22e849500260e8c3db81bb0ef503c623184970f65036636d801281a706f400940b58f5200bc3b9404981a6261405a80f503a2255c43f81b10122118c02480d91092203c027c483009d0366117811a816b) (ReplayFast.packedGroup 6 0x230a047c17f06d6005a012c01701ea11c40dd81b8802f030c012801700320a5c07c846b03ea05244248171011d005e0128171018603d40a4884911d2005c1a789490072090c1588105057a29b40f8801f012617b2012c171069e04cc235847102e2030c07a80fb004a0edc00b80190e8a03e4155834b053a0a7c121830b0eba024c15880fd0366290a07dc47102e2030c07a8149002e03ec00c413382e2030c4a48243020a29b404983d8811f0d3c00c817106960c2c0a7896104861d7404780930186318407e81390266038425188d0807326040b880c3069e05ec14b8949055609a414d803883eb05c407d88310c5e1eda0ddc245001a07d200bc1b90376005c0fac0c31629005e23580170c4e20c20ddc46b0376005e00b8627106d06ee22f81b9051600342ca82a6801b06ec0fa800c854f2124650864685170f041e684ad048a107416485c882af055c0a4c149027e011a0a4c23f0291055e1af80190c521d4411f88210ea505260a4833b0032258403a8157052d08e61d98018846f2a5c16041a5818e03043bc41a3878614020ccc50f185105a61e38b0916622b0c19e414f86122a5459b81690d560d2a07dca8b07d6318450d82b0817f0fdc00c40b18776169431a87170c921a342458a9080af09141478371084e15cc1d486f50a020bca00bc2c5002e11cc0dc8345017e16740b680b10b36168c6308b1d05620aa40cf890f0e3a07ac33b80fb0a8a053c244834f0cba098c02b8018817f02fc323863100a9053e0d285dc817f191c30d82ab017e2c740cc40b18be606c400b846b0b46166c28b851d18c2053c3be8497163a02c40d181eb05320b1a0a7c51b18c2145c2cd85a30b2a005c0dc84270be606b40d981b108d6060c2bc83130c1e0fdc2e680190c620c2407c865f13421974185814f091214dc522401792be2c8430d8647121e0a744f18c61036206cc1538b1d0ce2122400b80190612264c1a386aa802f186c497829913c6195c00b84e0844b105400c411986fa046210fc2530f9d0296052860a843b0f4c2568444842b12c4152418783ea070a091c3ef0a4a14fc284818714f612b4180842d0c06022c21184d507a60e2c16c812302a107fe41b80030f7907be1db880e83bf1eb409481cd853202b20e3c45f04a61f144738b1f111106e607a81b913021ffa0dcc0f50c5e1fea0c9c9610f8905fe24e851482df143c45b415788d611cc23880f50f9e1f143e5824507fe0fec006817103ea2a345c187d314961dc20a9c21d0b25048e21188b2823f087c3064103877e0f4c3ec40b392c21dc2054c47717190276141887080f712b451b4057884e071a02ac4e10031013e0308055170d01164078a1f106d00de0df85668033006401b80c30ed5006643e8018806f00dc42b8019047e015c1454037806e1e2400c89af109601140278810808b00dc3c48019135e212c14c82a9035203d4022885506322da40e64045806e1f343c44037808a047c081809d10ae00dc00c8299055221f40d480bd040601ec00c82991676111431b87e7136a1f5a03dc04500320a64154807b023e17cc34082d30166040c04e887d017a045c067897d032e00dc0a9802703d21c540548686823f02cc42581e9051a15d4022885700320a64154887d035202f40ef85950a4d02ce02287c280f7011442b807b03d20a3401b80190532027408180b300ca0aac05e811f0fda05bc24e8156823f1ee400c4103806e0f4a059c1e900f60a3404e804510ae006414c82ab017a0474169882e813b011442b803700320634417408d84ba083a03dc03707a6011442b803700320a64154887d035202f4427884b012a1f9c2224045806e011452a81e906a60a32022c0451096006411782290fd9011609f807b008a00dc00c829907a607ec5f38715037214ac53d8b9f055501ee02280370caa231c00c829907a607ec5f3871503720aac41080bd0fae089422a89b480af20843eb4045877e00de01b8857003201143f6823f110a1f5a022c93d006f213c32181e900320a6442582a9035200dc146857511ca011426f80950aea08d40c18355047209bc403860c808b212c00c803705320aa40d481e9051a15d415982d305262db410a820d00c208d41aa8239002b095c00a4037806e1fb4254816e806f0064598819517be2b0c58483c714f100660228857006e01ec3f680190f121efc02b876b005e118c0468811130605e44a78883095218cc05b824303dd023600c87890f7e015c3b5804510ae0ddc175405780f61fb40228857006e006404e817f110e0a340bd834f1662090c53a8b0900ad01ee0228857006e00643df8789000e23a43b54047847e081a022c0450ed600dc23882f0808b011400c87890f7e011c1bb884a808f00643c480450f7e001c3f6803705a2261c2418883129e090c032888905fe02f41ec83f10a1602340c94045808a01ec42580370032011c3f68859020602cc1464103847e065437d87d68167212c408846d06a208fc32a87d710c21bea03dc811008a00dc00c87890f7e18bc2368839008e1fb411b876b00f600643c487bf0ed60b4401b8551023e220c06782f911b61c5409f81c2808f00643df834505da258c0ff404587161efa01bc0450ed61f8c01b4045806e01143eb8889017a0efc05c4045847e00de00c8857006e1dac04e828d016620446308b09008e)))) (q (q (ReplayFast.packedGroup 6 0x2f7208bc76312c2087a079c0f3099d041e13484d681cf135c0a78610812f173401a813a81272b0c04983490696025c073409390de08dc43e80bd002e1d8c0838181069e026c049805503ea20c423184ed093a1124222836309062dcc5bc8808820f1b1c4a740e7965626dc20d834881a309f43e7407988c62b42026c5450a0e066c236851100b201344a2837f039e1ef418282b908b210dc4d58a1b0cea253c2098a82809b01640fa8836808b308c3ea4037802e1f8200ec045101e00dc3de8299003a1fac00b819502f204dc1558ac30ed202f403c401d8f7a203c0f48037068a013412987d510fe0a64155801d017a2da4073816702ee04ac12383d90cea1a1c35d850f03a60342073c299082211b401b819d10c6039c0d68a1b0ef21e7c18540e788da10440ce88630bee1da407386870dce074c35b80d1914e037a03cc3d90d061bac073404d88da01e40b980c3116a052425384a1159a041406885f7009a21a4358871b0d2a074c0cc85831179039e208846d006e1e44431849d066a32241bf8836808b073c3178044806f157c407854b0ac21e1c2ab8037109102ee23c883680d3212402c8069033e1fac05d829b07f102ee3f5822d03520aac05e80bb01861da205dc80f03d21fac645800705a6019421883cf0f7a0704429800303c101a603480bb0532039a05dc0bb12be1da205dc0590fd6001c04e406980b21fac034809d8f7a0a6443e82a90daa0fe2034c8490a0e0d9c0f480590fd60acc003876900d218bc41b40698a0e251441185db0175016604e8849002e1da460287d500d221bc3de87450f0e00bc168844b022e041c283813500b205fc32d882280b30b44407819f090601940d489150142089c1ee87570a1601640454117802e1da4034886f0f7a1d143c382d1005e30143ea834b0692058404b86f70716141c1cd8117101e067c1f881a901b20f7208bc54302fe132c3ae40698a8a01a4083c30701cf0e2c3de40698aba1e1c2a283450aae05b400b87690ab6203c24b883700ca0d2c1a48263012e15fc3de8299024201a204ec0e7047e0272073cc0508050276602807480d305ec3ae401187a60edc00387bd031a0fbc169829306ba053c07e801100d20c940ae87d5022e0a844ad4011831a0fbc169829306ba053c07e801102be05742104011876e001c0c683ef05a60a4c1ae814f01fa004423f842d0116097c12d82590c1a0024232803f08ba039c3ab81af034d004604e8283031a0fbc0a780110c22089412f825305dd01a60c683ef05060d741db80f300d2041c3de40f3829e0044308849505da09a2034c2b3031a10b40d1891900d203ca0d1c283029e0fbc0c6835d085a022c12c825b07fa0acc0048071135a06f20c8c14f0c1a12d4307402980521dca0a7c4ad113a08ca09cc0350ea1047e3c380350f79047612f8081052a018402e411380ba10b40fc829080bb0b0415e808a806715e421383ef11810026004805d041600cc08e811308f603ca083c3ef031a0a5c194832b085a004424a862f05d902961db831b0b6a00f42e08509014903a658981e9056602d416883b901b21f6c1c58467039e189440e80e901db1fa41db87ea81d30ee40ee8b13044e1f0431b829b01d20b2c17c8947034d03a6074810704f503660ee848300ca036410580e911da0954165408f82761cc2014c0290eaa030c43e838b0f5100a6014808f01da047c1788054823f03b4014808f0fd61fa405f8631115a00a404787eb0fd20b9c3f2803d03d2068c2b881a91626087450c814f18b103b6014808f0fd61fa408f82e70fca03b402a86310c9212741e981c306320bf4455872881db1fa401e81a301da29c409d411f8b2a00a43f4811f06aa1f9208fc55d036227a2047c7e90036023c53e81910fc9023e3f4801b076e127425c84b1100623542c0808f0a1203b43f2855d0362047c17b87db18c60aa414f849716ca1f841c8836481db00f454680a48053158419780ed08be11e424187e10fb612fc02a401d8052007409c40ed866203b415187e481db0cbc54b8331064e02f4222849d100616bc19187db08da1e440778167025619d41338ad30b9a0944125859301da088c3e0432f865e0cc63e687ea865f0f4c19380bd065b0efc222432785560a6c3e087cd047e1faa18bc37f08d20e7218ac595037e149a120c2410bfd0c2e2e785fa861311fc180c1b706990a062e683ad0275055621382770af2134c0aa80f9050225fc2f442f38cae1372178c65709bd0bbe32b83428103195c04042ed8cae138a00cc66900310bae215801885930e4c00c42c7866e0062162c33900310b061988018857b0cbc00c42a7864e006214bc32d00310a2e2f580188513179400c413b82760062137c665003109a63338018842319cc00c42058cd600620fac6270031073e3148018838b0d641db41bb85320c520bfc46716e905ee18b890682e3005c0e7414f807a07120a4c471089904e62af834080b70b44102405980b60162099c6310cbd00b62ba802c81fb0a4c10840fb830609ba072c3550511004e1aa8012811f16ac3974039818a27aa012c47f09662ae200bc0170292009414b8019130218a43de401791d2005c01280c302e225241a780390579005e0618017011e0aac30d86470b2a21f43d682b10352039207cc41d0031039628885270c5200641c5814f01ca) (q (ReplayFast.packedGroup 6 0x167c28b879f0d6a1902026c41106de18042fd81d900a617844be8451029901160228017008a01ec01980250302029c0b980c5030601542a28507018a1da414c89ab10fa020c0d481b3035a0304181804d0d1a1a44407871d0d7a01942bc820f039225f406f85390a6e11440a685de814f08a40b9408782961d7203dc0870ee601ec11f877110420642043c07b010b0a8c012407b810a01ec00b87ea810b01ec474803280f701ec0c0878680f7011403d8769006600940d8855d070e067c236836711160ac45b286210fee02f41b18179129e220c13286a90d4a127416f80bb088501ee01980250456222a022c02502921faa019c033045e0112037c8690d2900e60128557007100ce0e7808500de011403d8033059208b4129835d031a029a042c04500f600cc037805d054e0be43de8085010e029e1038768810f11ec31680e2810b1ef441b8b47009e024a037c04500f600cc169806385c21da2019c1cf010e01ec02282c902260314149803302a221c41ae80850516006424082c90526184400c80f90602018a019c07b02260314043804506ae00ca031c3ab17c626045144033808a009412980750c6e03f40fa804505260b2416980330032029c2a78427029e135a019c04500aa009414982d300ea12f4031828b0066081c3af87510eb2085c1bf89450572116a031c2eb008a0b4c14982c9004a022c216806300de0a3c053c025040e1d7c140875880df0d3430981f90412029a031c42d01f20bac02a813505260b242678063029e04841a6861504120a140378b53050223f207ec2d3059204ec0a780fd031f07d43fd4113808a00941298194810f044c022805d031e01ec16080870592068c216826f01cd068e02282a700f603140ca8024809f063c0274113808a0174164807b04d203e411282c1052e0a9c17c802502260654062842d02ba0dcc1808b4716a5044e02282a7004a044c0ca80c4809f0f4c02741958a0601d2089c2c1010e0174164842d0c220dcc180811317c500ce1458032809f0b4c027418b90fe1f52093c96107f101ee03d8045024e02ce12980b282f70b641ae415d885a03e41348373060228a209dc45f099e135421382250ff501ee03d8127032104be3dd82890fa101ee012807b135e1e1a03dc045059200940ae874d03fa06341e9828d04f203cc095812f00321354144807a825f0114164812b01f228dc0908277157104ae1fd859081e7063416482c101e60172093c045022f0094081c253070103ce216818b044a03ca022c195008a055c047c23910560da41e4823f020501160ca8017008a06043b44045808a06040b9404587a6065408b8025024e08a406280bf025607d44078229018a0a64159883707120a044d581ad03660aac05e80c10d2e1c8c09787d5008a254c0e4808f0a0e075441185df027618fa097c0bf02f60b1c162808b085a04ba0bdc0bf00320bac222847f025d049e0bd80248207040c07c812712f1062e0c588128257060c24284270256153a0cac1810fd608e4415823f12d203e44bc8127040e1d52093c3bf07a607ec0934117804a045c3b981810f0e0edc14682290323073c3b74185847e1dc20c0c0250293052436181ad03661ccc4f18779034a2d220bdc87d029226ac0608a1b0e66278c33b41558e66069209dc58f0bbd045e0128117027605540b683b702ba05ce0e787bc82bb26bc012415584da123c54b8559069e093439f41498956308209dc2e7004904be1a6812b829e08cc07c84d2822f045c012412185120bac1844117935e032e0e787a881270db43b44025822e032c0f4812b1092009425487e5002e05e43b18093005e323c231864909da0d3c4418619013617e412182df0eb9024e3f28025025621243db809302561ee442440b182f212a4236879116d219244cb84ed0c3618cc0638409055202c432640cb8196045e0958849004a261410f40d182ce1342065c02502562124538813a814305e42548c8f08c62c9c598864909da18cc1eb8688804b009412980cb022e009400382070ec5009601280cb022e02843f240258196045c06881171012032c012812b1092005c3b1802f134212ac2518499024217cc1dd883f0715048606580251012045c00b8763005e119c16888470c4a0e2a08bc0250f021d143f281170256212401287810e8a1f9406582cf04a61f3c3e6884704f221c417c876481971edc0958849004a032c14c82530f9e0c44473887d025e0b8a065c86f0fc9028600b876305a2019448a848502420364050871f0196016a090c1af01a61c7a068c7e5000e045a012c1cf0f6e03443f28025045a21f43f282c9004a02f4061876305a623141e9835d09ea0172068c12b109203443dc8a9281a3005c3b183d3004a0344090831300ca053c0aa883a824300940f4880903ea01544188b7306fe26ac43e8b69004e05bc34340d1825621243dc8846804b04ac42487810f9a211c09d8025052e09e408b8097859e21c2012c13b0f0204ac42487b7004a0a3c3e68847012e109c16482790c22053c0db83ab0242134a012c7b713021d8c3db8781025621241e9813b068a231416487cd108e025c13c8025093a12b44ea819111ce2f741c680d08277073c3f2878105d21eda012c2c904ee133c26a8591004904ae11f87cf045e1f9432180591042073c3db412789aa0614093412181f2) (ReplayFast.packedGroup 6 0x1f341c287670352032c0714127817a28e207ec1470d65036601281b701f902b63bb89290519008e01187688053024c011c253156d00263e288210f59000e1c58009027e064401180ad024e000c06c808f036a05b40a48a5f005105263b7877310421dc2093c0ad01b200240938c050149049e3d3886f0f81048e3b98c050ee1036611f8008815b08bc0044055985e1dbc05687708013002402a40b181f212b426a40098716002204ec7cd0ee100f600b81270fd5008e1c5809d0045000e10280028047008c01e40a581ee1ea204ec15700fb205411780f68047190c011405980b20312011c0550013002401187bd10de1faa011c00900461ea424c87450b2a06c43b7402380460a644478bc900f5008e0a881f30051002604e80a500460022035c7cd0edd00263dd87cd00121dba011c02314e20f4c14c86311675014606c81230205008e011803d8f7a26043b44023804600244d084ab006208043a689810edd00c63dd89810ecd008e1a285f3007a05240328189033e01f40d4802306c602943de8769101e1e1c0dc856500a201ac01840a5833e29c40114003814a000a002c0050161061e0c3800283830854001405780ae000a006c00d0005003e0078002812b025400141bf84ea000a0ddc2d7000502a60548002836f06fc001413f827e000a0dac361000506ce002833481cb039400141b1836a000a0d6c1c30005004e0098002834f0bf400141a586d6000a0d1cb8d000502260448002833f08d40014195854a000a016c02d000506461918002831700140f640f781ee000a0c4c31900050606122800282ef00142d441718fe6000a0b5c0050d0d028e05180028237046c001415f800a06ea0acc2870005054621f8002829b001415741498642000a01ec03d000504ee002866081f703ec0014135962a000a091c26b000504661278002822f08f4001411397ce000a088cbcf0005042611d8002820729ec00140ff878a000a07ec8e5000503b600283ba81c70ad400140db8442000a06cc5290005032e2b9800281770dd4001408586f2000a03ec525000501ee293800280eb14ac00140698a5a000a032c355000501662ba800280a70dc400140258aee000a011c00307de00f41aa827902461832004c003087e0c5424c40058a22000e0018009000a29c402c400380f60024002802500060acc029806900ca190c11f83810f821dcc05a82d1103a0e943f488cf004501a61c5800280cb00140048a7100c9014e03d8003000e009412983810302014a001c0030f5206043f5823f00d21f02001c117045e000a034c1cd0009000e0048005123a002400280250006151453880690f0d000e0028009000600941298075092e00244c2883680f700240028033045e0014004803994e200e2018c0310741019600280590fd5018e2e6834c80c3001c029c22f0f0d00463f5896112a900260c080090022001402c80850fd5011e0f7880c8023045c004c005004a0024008804700c21dca023c0110012001411780630f0d00460048005004a00440238397000a014c02c87eb077e07ec2778729035e08fc3e0806505a20362032c72901fe1ea2029c0250aae014c03240118012011c03d8025002200142f98bc307a601643f583bf047e1f0403e800500b21fac1df83d301d2111203ec005004a28f414d863d0fb61ea4188815911f222fc3f08a2f089e119c26484530c46107c2058519073101ee00480250be62f0c0088064808f00240028025008e01861cb8058808f018403d87eb008e024a03dc0250012155c032c005045e01a2031c631125e0092030c00900a70094008c397000900260c0828d076e001402c80ed0f0e09e41f7805307a606341698007002204ac26a835d099e0bd40af842d0116096c12c800900e20dec22180c90eae06bc10686070379014e1db80628047008c0038045845e1ef2011c005004a1fac3ed87a9016a0d4400d80650af20b4426180230afe084c2e6854503922f5c32e403982e21da2019c17107950016002804500660094129898500e90016022802502060114170804500a61e1c1168025068a00cc3b480070f7a0a6403d81a9036606b4030821110a600e403e80bb101e10445b4868b0d721b3406580df000a0fe2065c1d9025a090203ec0530066214c02280070f7a0b4c116807d00390186030805481770f3c64540618f0e1da416981ad036606a400387bd053208b403e801d101e0a3443e80bd01821a2c35c80610392029e08480de80c30b4c116820b00c201741ae84f902220a2c13081f70c2210bc1f189d5088501f603284830416072443e80bd023101ee029804504a6062a029c22f0089013600b8750808b01ec0f48033004a01140268053018a0d441028179047e195403a849d06960d3c44282ff04861d7404d84ed08c6055c01780f080a701340228033004a05e41a7834b04e208fc0c48074809b032c019807b008a013452380c506a2233c159823f16b6195425c88030512008c308842f00fa0cfc00c81f509b50136022807b006600940b580550196141c23181e90aae0a64434823f0f8221fc5b481b3035a286c36c80530a3e01341f9840d094e18040778272809b141c0f188230b9e0d92002c29b08c6155c4d58b69036606b450d80050e3a1b44029836f009a07644be82bb01b60c3c03b81770432218c1f940538b2e))) (q (q (ReplayFast.packedGroup 6 0x1ac0c682c905320aa41e980b103520142009c2d3031a0b24116835d002a0172005c18d0592002c160805d0462004c3dd815d085a008c07340138006002c160823105f226ec14683d301e5002e020818d0592002c00987ad0f7609e400c85cd004612f411287b308ce027a011c3d3025e135200cc0650032184407c82eb085a0ff451481530115004e00181d1006a173400c80f9044a0bac0098023101a003c41a4023869a10b41fe808b0046003c0a98b528047054c47e400b80160634164828d00ca0f4c058812b146e0a240c380cd00321c4409088aa80170634164805905a60314005899e802b07d4027400f800615441bf8467153a0adc15d88a705f218741618018800f005400081cf0006001c2a58041007200044578b0903ea003c01187510ebe21f44d5837f02de0552011c0031302030c3d982ab132e18840ad400f8eb226043d640078002073c0008007000601041298c2f14c60aac06180c10eb21d4409681f503a21434453807480170a4c164805d085a003c309814f020d001e14680e501661d32000c0390002001c01180030016174c0f48041007e0d14117880f023e0b3c12987d50c7a09fc32e805f097a15b2005c22f10a609e411780310f7a094c04b87d50c7a002a018c00300920fe2011c007000200e43e680228053000c13f80548047000c31885530082126439989a10046203454b817702761c34099865d06fe052c26640238c6209e4129802313421274617821a8047002c04b4007800e005601c822f0051001e00087cd00060104003844b0ff600042a986310932192439983df01da04ec0bb883f0b0a04cc32e875903362a5c2658453009619d2003c03900aa001c129862f00e9002e03283ef05f20cac194865f085a018a003c007000200e4018800303d20fbc13c825300160be40bd873302c2268424c81e502ee04e2005c00313761d943d3400780822014317804103bd000601c80230016000c117801500c2000c2a585d3008218c4000877708ce0dfc4f78b850a760ae43b782cf0c490006020800108ce071a000c003000e18c42a585d301ea010451884c90996094c58488af185e19dc374869f0d761b2c0a680430f5a0dfc5c28bed0002037200ac22f051a00543c3800300820a3400a877706fe119c2b5863104a61dc44738c0902750056001827900ca0fbc02c80fb000e0b4c0db806d037610b400a820c8017000c020802308961fec1a2822f0016174c2a580670f0e1ddc3a6813306fe2c045c28823181614ec06b80d50a1e09340eb80770d9a1684347406780060104011844b0ff6002c01c822f0a96174c0338093101e0dfc5c284390a76033c06b82f9039209243de40678006008c00580410ba618c451884c9161222bc33b86cb0086019c001804108961fec16682530c4a064c3ac406780061d443d680c30b76208a021c00302be074c0cc400b800600e4020802308961fec146800b00861ddc4d08499107e128c25580ec808709e4032803907de010402c811901f606dc306842d0006021404a8067011a0202011c0390086008c001822f00aa018603087bd0be20fe202ac0030c62174c32e89ef1342052c25184ab099a2c2434940238046094c03a4023845e010c01180030072010401f80030c6211d42e9865d0c9212f424e845d13a2042a021c28d01ca287412980548017000c14683b70082203c3c38551000609e403283ef00b2046407d81b70c1a06ec1b18407085a0e8402180db041e0b3412b825d03ce06f40058070807308bc01c809100de04a412980030a9611b4208809d0f0e1f5443f888916d2009c0d589910c5e1b9c41b837f02862bf40d981f1150102764c2809c80df000c01c80910082001c00e8253130a23a43a94039845e024401c8041068a03f4094846d01b2000c2a585f309521f341e38b091662260c05680ef0ede185c08a806e81b3000c3de811f0f0e175406c80028253010440787cd0eed03f602080fd023b000c23684110a96007425483c716122cc44c180ef09da185c0b3869507362c0a07ec041101e01044c2812881b307440248b99137613dc07e4091845e00e40e780390122000c1a2828d0f7621f401a8b99137601246318b69018e051c128868d0dbe0c72048c0030072036407a8041023a15ac0a4880f0f7a1e1c236829903a2094c3ea8891152e0244186830e829300e42548985132e192448780c10c660aa412987a70ee204b60018b9d006a1c7409685de823b000c108804105a60164149811d05ca0a2c27c411d8006084402082d300b20a4c1ae82e50512047206cc041029203640a8815908de1da44c2890a82b31e1c474874c82a3019402c81b700f50526020880f11d21d6204fc003169a18741564039845e027c01c800300820b3c3178a71101e207441b40eb834e01ea06cc28d0ece11bc406409f845e027c0018a710f7a1e1c02481ca813f036401c80c500b2000c14982d3008229c43de81ff053221f423c89ab017a06a464484f501d608340ac808b0406027c12e835b0c250366001804114e20072020c22f008101d63af89610f95010603a8041029101d6011804180ea0a3c02980d9093a01044cb40d9834a01d603a80d90293014c12987d51112038e05e8ac48197014c065407580a612a4326859500ea06a41c240cb819606fa06cc02301b2014c25488e90e9a) (ReplayFast.packedGroup 6 0x3600280030236003c003854b026e26ac43e8027001a203c437808303ea0c1441b846706fe05bc478868b15d619f2006c00f0f72001e0008003001205b402b800d0f0e15ac3bb80070ede2874001837f08ce004c24e889b132e243c39980c1107e0ec441640078002000c007800902da015c2b5877710de020c0fa877d0e66001a006c001000a00240b6821d00b20032007c005000600241e9800f03d2005c5898019076e0efc2208053007604fc03d4019800a0004001801716260ee405e800f0aa600243f587cd02da015c3ed849b0f5218bc3f0837f0556222430f87c10a72076c63f4017800a00241e9832d0002003c3f587cd00021fac0b680170f520046009849d0021005e000800900ae003c0f482b305aa004c0a78003000a07a400483d3173206b40864013800a002405c400f800a00043b9800f002603a40524013800a000400483d3077e07ec0898729035e110410e81030262016c052400f800a00043b9801f0002001400487eb00321dcc009800f161222bc39986770d761b2c5d880170f520b4401481ce802f000c005829910fa057c06380c103a6029a007c00102da016400740138002001400483d30fd61dcc0d780d30e5222ac24e89ad0f5200464d081ce801f0014004821d02e100360df81b7012a040a004c00d0012297c0028003000200342f9800903d2009409f800f002200ec3ed80eb08220ee44b38013093a1e440778167104d004e00280010006322422481a10fc1003e000800500a604241dc8ac4801b0004007816d0012032c0bc834f06960994011800d032a1274274814b0d4900360018179001a203c3528ac30296051c3de862f167e20da007c001000605b4004800d0fd6065403e849d10061604044846d0c5e1f8454b837f132a19dc20480790025002600d8017001e0024010877708da000c0bc854b069e09c41a5824310c600743b78a1d15e20dfc6058b0e8043001409f805301c604d2004c005001e005c00d811b0042118c236802f047e0022010c0050002000c08d8179069e09c41a58243027e17cc431801d005610443c88af1033a12740a586950caa1a0c28685cf05e61c4c4118144803b002c0018b6902f2152c1a782710696090c14c89ab158621f4013816b0cfe074c0b786bd033225f406f85cf08a6244a00dc0050006003c00687870236007200bc00f000600043b9800d0fd60064236854b036e03dc002800300020064208800d0fd61dcc3d480b501d20dfc57e8143132a302c1b18021031624cc0888098801f00040b6800d01fe003c0bc8031032a08fc00d81c1093a12e400b84ed038a101c07d8123051228da018c00102da00340728786801f000400687730fd6006c0078012801b049c006401f893603a43d4400d801a007c3218a5f004b0004198401f800600342a5801f08c611b401280190eee00ac09b8168803f003400f84a902f2323c4a785f909d900ae002800300e61eb2012c0050152046c3be401f8002001432187730032046c08e400d824e007c22f800d0346008e001800b08da118c402862f015603c200fc00d000205b406587970002000c2a987db095229c44c18a970c9a2cc40f5870d08120ec405b84e706fe0342006c0170019006600080050ee6046c3ed4017851a032c23680e50eed0046000846d0fb5003600684a902f2220c1a784ed0136090c0438898801b000414681510ee5002e07a8004800f0dfc16e813a800b001c002800b002208e400f400b800600140058007002e00642a587b90f9a1d343998b09115e19dc3678bb1001a1d640fa875f06fe05bc0aa85bb021d00360058181001a008a00cc0010006005c002800702da015c05f818f0eb207d42a8875f06fe0064399874d02762a5c0f583b10cb1005e00b800a800b002c00281570021008e0db805300490016005864309522724002875900a6008c52f864d02b216540db8025804a01a2011c00100162724002875902da045c3a68a39014202f4054875e8033046409280fa802300f43b4400b80020044005800700461fac3e680188047231c00fc13f1055006600080030eaa030c008800b0a9621f4155829d053e265c1588b090e6622bc24e816b0d0a069400f802b0d7e06e43ed810502020c5c0b180e08027073c03e400b8002002c3f480070022015c0fa87db0fc2000c00087550ee62ce43d48007039d00460008755002200044748754801700040a887e8800f00041e5801700020f2c4b087c1000e08fc01e40078002000c1e5800b0fd2030c2e988e90a2a127402a82ab034a187c4118006801700041e5800b007a00cc1db400b8002002c1e5801301ca0b6c000800300ae001c2a886310c5e00dc1bf817f0992000c2f9813a8027000447483ca801f000c2f9805900ca03ec08c81b70306045c05d80950c1a10bc03f8080801700041e5800b007a0edc00083cb001600f403e804d060e221a005c00100060f2c53880570372001c072800b006e0dfc007804d060e25b2007c00100061ea40578772801700041e58631002e000423a87a905322cea003c001002e1f6a000c001039e00e4000800b000e004c0fa800e8027002c022400f859201041178003101e047c3c388370b9a07440074007807200040098006802b000c0e880350b9a003c0fa8837076e20d2005c0030072001c0008041001617cc009803b0026)) (q (ReplayFast.packedGroup 4 0xedc3a281f50016154c155861b0022073c3de8733000600343d94011839e1eb2005c49b000d001600380bd001622240c28001000a000c08d8007017a002400583b702da21f401582ab0c3e08fc0478c2f0ba6208c017400b800a000c003800b093600443c387bd0236005c0154011800a000c007800b000e02f44cb849d056206a4051854b093617cc155861b0c8e165403d803b00561ccc4578b090c3e0a7457586770efe1b3c0cd877503ea075c45382be801700040018007017a00240b68057001615ac3c387770556126c30d876f0e662874006c37f0275002e000800502da001c06480bd00160f740168c268017016400380bd0556186c32382b10b2a06a403d4007800a00241e9832d0006001c2a9800f0012002c1368aeb069e0d2409e8a970e0a19d42ea896709f60bec1ca8aee801700040038009001e05b402b80130016011c3a280bf002a05ca005c0050002000c004816d029e1274003821d001e0f4c4d38bf713b2243c32486330282111c08182890b26073c11187a6800f001400483d3065a003c003800b0f0e1ee4008876e80170014001800702360034015801300161ef400bc02f05a209fc0e7400b800a002c001849d023600ac2a58b09134e265c48786490e66031c45781f50552185c0c582bf114e119c1bf819702f9) (ReplayFast.packedGroup 1 0x6003c00380bd000a154c000826d11120aac43e834f0c3e05940ba8a6103361d1418f40018002000c004816d00ae003c00380bd000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470909 : (runProg 6 (evenMask 217) (s2470909,get4 s2470909 0) p2470909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h14 h22 h26 h28 h33 h58 h60 h64 h94 h106 h123 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470909 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4103,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1002,(R u101 (R u71 Z1997 71) 101),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u71 Z327 71),Z1215,(R u106 Z2262 106),(R Z3312 u124 124)⟩,⟨(R (R Z570 u28 28) u140 140),Z1557,Z2485,Z3689⟩,⟨Z778,(R (R Z1787 u3 3) u33 33),Z2700,Z3993⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4123,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1056,Z2048,(R u57 Z2928 57)⟩,⟨(R u71 Z368 71),(R u57 Z1248 57),(R u14 Z2333 14),Z3357⟩,⟨(R Z625 u5 5),Z1580,(R (R Z2563 u58 58) u178 178),Z3824⟩,⟨(R u65 Z840 65),(R Z1844 u164 164),Z2767,(R Z4013 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4151,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1135 7),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u57 Z3124 57)⟩,⟨(R u26 (R u14 Z446 14) 26),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2385,Z3443⟩,⟨(R u7 Z716 7),Z1603,Z2647,Z3926⟩,⟨Z906,(R u101 Z1891 101),Z2796,Z4050⟩⟩,⟨⟨Z184,Z1177,Z2228,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z519 u3 3),(R (R Z1469 u30 30) u157 157),Z2432,Z3610⟩,⟨Z758,(R u101 (R u65 Z1698 65) 101),(R u60 Z2665 60),Z3953⟩,⟨Z948,(R u37 Z1915 37),Z2832,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4108,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1016,Z2022,Z2902⟩,⟨(R u71 Z332 71),Z1221,(R u37 Z2278 37),Z3318⟩,⟨Z577,Z1562,(R u57 Z2493 57),Z3706⟩,⟨Z801,Z1813,(R u37 Z2710 37),Z3998⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4129,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1067,Z2055,(R u123 (R u121 Z3038 121) 123)⟩,⟨Z387,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u14 Z2345 14),Z3375⟩,⟨(R (R Z647 u69 69) u78 78),Z1584,(R (R Z2591 u113 113) u122 122),Z3868⟩,⟨Z864,Z1865,Z2780,Z4035⟩⟩,⟨⟨⟨Z157,Z4156,Z157,Z157⟩,(R u7 Z1143 7),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u106 Z470 106),(R u123 Z1387 123),Z2394,Z3489⟩,⟨(R u7 Z723 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2651,Z3936⟩,⟨Z917,(R u101 Z1898 101),Z2800,Z4055⟩⟩,⟨⟨Z190,Z1191,Z2232,(R Z3261 u125 125)⟩,⟨Z525,(R (R Z1499 u89 89) u125 125),(R (R Z2458 u64 64) u176 176),Z3635⟩,⟨Z764,(R (R Z1734 u33 33) u42 42),Z2676,Z3958⟩,⟨Z970,(R u101 Z1936 101),Z2839,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4113,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1020,Z2028,Z2909⟩,⟨(R u7 Z339 7),Z1225,(R u37 Z2290 37),Z3323⟩,⟨Z590,Z1566,Z2541,Z3756⟩,⟨(R Z805 u78 78),Z1819,(R u101 Z2729 101),(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4141,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u94 Z1104 94),Z2060,(R u57 Z3106 57)⟩,⟨(R u1 Z401 1),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u106 Z2361 106),Z3386⟩,⟨(R u14 Z665 14),Z1589,Z2606,Z3906⟩,⟨(R u26 Z879 26),Z1870,Z2786,Z4040⟩⟩,⟨⟨⟨Z161,Z4161,Z161,Z161⟩,(R u7 Z1149 7),Z2185,(R u94 Z3200 94)⟩,⟨Z496,Z1428,Z2408,Z3505⟩,⟨(R u71 Z736 71),(R u94 Z1634 94),(R u60 Z2655 60),Z3943⟩,⟨Z926,Z1905,Z2808,Z4060⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1202,(R u60 Z2242 60),Z3298⟩,⟨Z541,(R u94 Z1541 94),Z2466,Z3647⟩,⟨(R u14 Z770 14),(R u106 Z1752 106),Z2683,Z3983⟩,⟨Z982,(R u101 Z1940 101),Z2858,Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4119,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1046 u5 5) u22 22),Z2033,(R u57 Z2924 57)⟩,⟨(R u7 Z343 7),(R u57 (R u26 Z1239 26) 57),(R u101 Z2317 101),Z3328⟩,⟨Z596,Z1572,Z2551,Z3816⟩,⟨(R u1 Z817 1),(R Z1839 u164 164),Z2755,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z87,Z4146,Z87,Z87⟩,(R u94 Z1122 94),(R (R Z2086 u33 33) u42 42),(R u57 Z3116 57)⟩,⟨(R u65 Z424 65),Z1358,(R u106 Z2372 106),Z3424⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z1595,(R (R Z2618 u59 59) u179 179),Z3916⟩,⟨Z894,(R u37 Z1885 37),Z2792,Z4045⟩⟩,⟨⟨Z178,(R u71 Z1169 71),(R (R Z2194 u59 59) u171 171),Z3226⟩,⟨Z509,(R (R Z1444 u90 90) u124 124),Z2414,Z3547⟩,⟨(R u71 Z745 71),(R u94 Z1647 94),Z2660,Z3948⟩,⟨(R Z940 u3 3),(R u37 Z1909 37),Z2817,Z4066⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1209,(R u106 Z2253 106),Z3305⟩,⟨Z553,Z1553,Z2477,Z3665⟩,⟨(R u14 Z774 14),(R u106 Z1758 106),Z2692,Z3988⟩,⟨(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),Z2875,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4104,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1004,(R u101 (R u71 Z1999 71) 101),Z2895⟩,⟨(R u71 Z328 71),Z1217,(R u106 Z2264 106),(R Z3313 u124 124)⟩,⟨(R (R Z571 u28 28) u140 140),Z1558,Z2486,Z3690⟩,⟨Z790,(R (R Z1788 u3 3) u33 33),(R u37 Z2703 37),Z3994⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4124,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1058,Z2051,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u71 Z369 71),(R u57 Z1250 57),(R u14 Z2339 14),Z3359⟩,⟨Z637,Z1581,(R (R Z2565 u58 58) u178 178),Z3825⟩,⟨(R u65 Z843 65),Z1854,Z2770,(R Z4015 u22 22)⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,(R u7 Z1137 7),(R u106 (R Z2165 u105 105) 106),Z3158⟩,⟨(R u26 (R u14 Z452 14) 26),(R u123 Z1374 123),Z2388,Z3445⟩,⟨(R u7 Z719 7),Z1605,Z2648,Z3928⟩,⟨Z909,(R u101 Z1892 101),Z2797,Z4052⟩⟩,⟨⟨Z186,Z1182,(R u60 Z2229 60),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z520,(R (R Z1470 u30 30) u157 157),Z2434,Z3612⟩,⟨(R u14 Z759 14),Z1712,Z2666,Z3954⟩,⟨Z950,(R u101 Z1932 101),Z2833,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4109,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1017,Z2023,Z2906⟩,⟨(R u71 (R Z333 u69 69) 71),Z1222,(R u37 Z2281 37),Z3319⟩,⟨Z579,Z1563,(R u57 Z2497 57),Z3752⟩,⟨Z802,Z1814,(R u37 Z2712 37),(R Z4000 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4130,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1072 u69 69),Z2056,(R u123 (R u121 Z3039 121) 123)⟩,⟨(R u1 Z389 1),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u14 Z2349 14),Z3382⟩,⟨(R u14 Z653 14),Z1585,(R (R Z2592 u113 113) u122 122),Z3896⟩,⟨(R u26 Z866 26),Z1866,Z2781,Z4037⟩⟩,⟨⟨⟨Z158,Z4157,Z158,Z158⟩,(R u7 Z1145 7),Z2170,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u106 Z481 106),(R Z1388 u89 89),Z2401,Z3491⟩,⟨(R u7 Z725 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u60 Z2652 60),Z3938⟩,⟨Z919,(R u101 Z1899 101),Z2802,Z4057⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1199,(R u60 Z2233 60),Z3292⟩,⟨Z526,(R u94 Z1528 94),(R (R Z2460 u64 64) u176 176),Z3641⟩,⟨Z765,(R (R Z1737 u33 33) u42 42),Z2677,Z3959⟩,⟨Z971,(R u101 Z1937 101),Z2841,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1021,Z2029,Z2910⟩,⟨(R u7 Z340 7),Z1226,(R u37 Z2291 37),Z3324⟩,⟨Z593,Z1568,Z2542,Z3757⟩,⟨(R Z808 u78 78),Z1822,(R (R Z2748 u113 113) u125 125),(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4142,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u94 Z1107 94),Z2061,(R u57 Z3110 57)⟩,⟨(R u1 Z402 1),Z1341,(R u106 Z2366 106),Z3388⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1590,Z2613,Z3908⟩,⟨(R u26 Z884 26),(R u37 Z1873 37),Z2788,Z4042⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4163,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u71 Z1158 71),Z2188,(R u94 Z3204 94)⟩,⟨Z499,Z1437,Z2409,Z3506⟩,⟨(R u71 Z739 71),(R u94 Z1636 94),(R u60 Z2656 60),Z3944⟩,⟨Z932,(R u37 Z1906 37),Z2811,Z4061⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1203 u22 22),(R u60 Z2243 60),Z3299⟩,⟨Z545,(R u94 (R (R Z1547 u78 78) u90 90) 94),Z2470,Z3651⟩,⟨(R u14 Z771 14),(R u106 Z1753 106),Z2685,Z3984⟩,⟨(R (R Z991 u28 28) u148 148),Z1957,Z2859,Z4088⟩⟩⟩,⟨⟨⟨⟨Z35,Z4120,Z35,Z35⟩,Z1050,Z2034,(R u57 Z2925 57)⟩,⟨(R u7 Z344 7),(R u57 (R u26 Z1242 26) 57),(R (R Z2325 u105 105) u125 125),Z3351⟩,⟨Z597,Z1574,Z2554,Z3820⟩,⟨(R u1 Z819 1),(R Z1841 u164 164),Z2758,(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4147,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1125,(R u106 Z2154 106),(R u57 Z3117 57)⟩,⟨(R (R Z436 u89 89) u105 105),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2379 u78 78),Z3425⟩,⟨(R u7 Z710 7),Z1597,(R (R Z2619 u59 59) u179 179),Z3919⟩,⟨Z897,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2793,Z4046⟩⟩,⟨⟨Z180,(R u71 Z1172 71),(R (R Z2195 u59 59) u171 171),Z3231⟩,⟨Z512,(R (R Z1446 u90 90) u124 124),Z2418,Z3550⟩,⟨(R u71 Z746 71),(R u94 Z1648 94),(R u60 Z2661 60),Z3949⟩,⟨Z944,(R u37 Z1910 37),Z2824,Z4067⟩⟩,⟨⟨(R u71 Z319 71),Z1210,Z2256,Z3306⟩,⟨Z559,Z1554,Z2482,Z3666⟩,⟨Z775,Z1761,(R Z2694 u124 124),Z3989⟩,⟨(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),(R (R Z2880 u64 64) u184 184),Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4106,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1006,(R u101 (R u71 Z2000 71) 101),Z2896⟩,⟨(R u71 Z330 71),Z1219,Z2267,(R Z3315 u124 124)⟩,⟨(R (R Z572 u28 28) u140 140),Z1559,Z2487,Z3691⟩,⟨Z791,(R (R Z1791 u3 3) u33 33),(R u37 Z2706 37),Z3995⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4125,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1060,Z2053,(R u123 (R u121 Z3036 121) 123)⟩,⟨(R u71 Z370 71),(R u57 Z1251 57),Z2343,Z3372⟩,⟨Z638,Z1582,(R (R Z2588 u113 113) u122 122),Z3854⟩,⟨(R u65 Z849 65),Z1856,(R Z2776 u22 22),(R Z4016 u22 22)⟩⟩,⟨⟨⟨Z155,Z4153,Z155,Z155⟩,(R u7 Z1139 7),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u26 Z454 26),Z1384,Z2389,Z3446⟩,⟨(R u7 Z720 7),Z1606,(R u60 Z2649 60),Z3930⟩,⟨(R Z911 u90 90),(R u101 Z1895 101),Z2798,Z4053⟩⟩,⟨⟨Z187,Z1187,Z2230,(R u123 Z3255 123)⟩,⟨Z522,(R (R Z1471 u30 30) u157 157),Z2435,Z3613⟩,⟨(R u14 Z761 14),Z1724,(R u60 Z2667 60),Z3955⟩,⟨Z952,(R u101 Z1933 101),Z2834,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4110,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1018,Z2025,Z2907⟩,⟨Z334,Z1223,(R u37 Z2285 37),Z3321⟩,⟨Z581,Z1564,(R u57 Z2499 57),Z3753⟩,⟨Z803,Z1817,(R u37 Z2714 37),(R Z4001 u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4131,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1073 u69 69),Z2057,(R u123 (R u121 Z3040 121) 123)⟩,⟨(R u1 Z392 1),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u106 Z2356 106),Z3384⟩,⟨(R u14 Z656 14),Z1586,(R Z2593 u122 122),Z3900⟩,⟨(R u26 Z873 26),Z1868,Z2783,Z4038⟩⟩,⟨⟨⟨Z159,Z4158,Z159,Z159⟩,(R u7 Z1146 7),Z2177,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z487 u78 78) u90 90),Z1425,Z2404,Z3500⟩,⟨(R Z728 u143 143),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2653,Z3940⟩,⟨Z922,(R u101 Z1901 101),Z2806,Z4058⟩⟩,⟨⟨Z285,Z1200,(R u60 Z2240 60),Z3293⟩,⟨Z529,(R u94 Z1530 94),(R (R Z2461 u64 64) u176 176),Z3644⟩,⟨Z768,(R u106 Z1749 106),Z2679,(R Z3980 u22 22)⟩,⟨Z973,(R u101 Z1938 101),Z2853,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4117,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1022,Z2030,Z2911⟩,⟨(R u7 Z341 7),Z1227,(R u101 Z2304 101),Z3325⟩,⟨Z594,Z1569,Z2547,Z3811⟩,⟨Z811,Z1825,Z2753,(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4143,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u94 Z1111 94),(R u57 Z2076 57),(R u57 Z3111 57)⟩,⟨(R u65 Z415 65),Z1353,(R u106 Z2367 106),Z3390⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1591,(R (R Z2615 u59 59) u179 179),Z3910⟩,⟨(R Z887 u22 22),(R u37 Z1875 37),Z2790,Z4043⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4164,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u71 Z1163 71),(R (R Z2191 u59 59) u171 171),(R (R Z3205 u122 122) u125 125)⟩,⟨Z500,(R (R Z1442 u90 90) u124 124),Z2411,Z3524⟩,⟨(R u71 Z740 71),Z1641,Z2657,Z3945⟩,⟨Z935,(R u37 Z1907 37),Z2813,Z4063⟩⟩,⟨⟨(R u7 Z304 7),(R Z1205 u22 22),(R u106 Z2250 106),Z3300⟩,⟨Z546,(R u94 (R (R Z1551 u78 78) u90 90) 94),Z2475,Z3661⟩,⟨(R u14 Z772 14),(R u106 Z1755 106),Z2686,Z3986⟩,⟨(R (R Z992 u28 28) u148 148),Z1958,Z2863,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4121,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1053,Z2035,(R u57 Z2926 57)⟩,⟨(R u71 Z365 71),(R u57 (R u26 Z1244 26) 57),Z2329,Z3352⟩,⟨Z598,Z1577,Z2560,Z3821⟩,⟨(R u1 Z821 1),(R Z1842 u164 164),Z2764,(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4148,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1129,(R u106 Z2158 106),(R u57 Z3118 57)⟩,⟨Z440,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2382,Z3427⟩,⟨(R u7 Z713 7),Z1598,(R (R Z2620 u59 59) u179 179),Z3920⟩,⟨Z902,(R u101 Z1889 101),Z2794,Z4048⟩⟩,⟨⟨Z181,(R u71 Z1174 71),(R Z2218 u105 105),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z514 u3 3),Z1447,Z2420,Z3551⟩,⟨(R u71 Z748 71),Z1657,(R u60 Z2662 60),Z3950⟩,⟨Z945,(R u37 Z1911 37),Z2829,Z4068⟩⟩,⟨⟨(R u71 Z320 71),Z1212,Z2258,Z3310⟩,⟨(R (R Z567 u28 28) u140 140),Z1555,Z2483,Z3668⟩,⟨Z776,Z1765,(R Z2697 u124 124),Z3991⟩,⟨Z999,(R u37 (R u7 Z1974 7) 37),(R (R Z2881 u64 64) u184 184),Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4107,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1009,Z2011,Z2897⟩,⟨(R u71 Z331 71),Z1220,Z2276,Z3317⟩,⟨Z574,Z1560,(R u57 Z2490 57),Z3696⟩,⟨Z794,Z1799,(R u37 Z2708 37),Z3997⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4128,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1062,Z2054,(R u123 (R u121 Z3037 121) 123)⟩,⟨Z386,(R u26 Z1296 26),(R u14 Z2344 14),Z3373⟩,⟨(R (R Z646 u69 69) u78 78),Z1583,(R (R Z2589 u113 113) u122 122),Z3866⟩,⟨(R (R Z859 u89 89) u113 113),Z1860,(R Z2778 u22 22),Z4034⟩⟩,⟨⟨⟨Z156,Z4154,Z156,Z156⟩,(R u7 Z1141 7),(R (R u106 (R Z2167 u105 105) 106) u122 122),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u26 (R u14 Z457 14) 26),(R u123 Z1386 123),Z2392,Z3488⟩,⟨(R u7 Z722 7),Z1614,Z2650,Z3932⟩,⟨(R Z915 u90 90),(R u101 Z1896 101),Z2799,Z4054⟩⟩,⟨⟨Z189,Z1189,(R u60 Z2231 60),Z3257⟩,⟨Z523,(R (R Z1472 u30 30) u157 157),(R (R Z2456 u64 64) u176 176),Z3632⟩,⟨(R u14 Z762 14),Z1728,Z2674,Z3956⟩,⟨Z969,(R u101 Z1934 101),Z2837,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4112,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1019,Z2026,Z2908⟩,⟨(R u7 Z337 7),Z1224,(R u37 Z2287 37),Z3322⟩,⟨Z587,Z1565,(R u57 Z2503 57),Z3754⟩,⟨Z804,Z1818,(R u37 Z2716 37),(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4140,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1075 u69 69),Z2059,(R u123 (R u121 Z3041 121) 123)⟩,⟨(R u1 Z396 1),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2358,Z3385⟩,⟨(R u14 Z659 14),Z1588,Z2594,(R Z3902 u22 22)⟩,⟨(R u26 Z878 26),Z1869,Z2784,Z4039⟩⟩,⟨⟨⟨Z160,Z4160,Z160,Z160⟩,(R u7 Z1148 7),Z2183,(R u94 Z3199 94)⟩,⟨Z493,Z1426,Z2406,Z3501⟩,⟨(R u71 Z733 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2654,(R Z3941 u22 22)⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),Z2807,Z4059⟩⟩,⟨⟨Z289,Z1201,Z2241,Z3294⟩,⟨Z540,(R u94 Z1535 94),Z2463,Z3645⟩,⟨(R u14 Z769 14),Z1750,Z2680,Z3982⟩,⟨Z976,(R u101 Z1939 101),Z2855,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4118,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1023,Z2031,(R u57 Z2923 57)⟩,⟨(R u7 Z342 7),Z1228,(R u101 Z2311 101),Z3327⟩,⟨Z595,Z1571,Z2548,Z3813⟩,⟨(R u1 Z814 1),Z1829,Z2754,(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4145,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u94 Z1116 94),(R u57 Z2080 57),(R u57 Z3112 57)⟩,⟨(R u65 Z418 65),Z1355,Z2369,Z3422⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1594,(R (R Z2616 u59 59) u179 179),Z3914⟩,⟨Z891,(R u37 Z1876 37),Z2791,Z4044⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4167,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u71 Z1167 71),(R (R Z2193 u59 59) u171 171),Z3211⟩,⟨Z503,(R (R Z1443 u90 90) u124 124),Z2412,Z3545⟩,⟨(R u71 Z742 71),(R u94 Z1644 94),(R u60 Z2658 60),Z3947⟩,⟨(R Z938 u3 3),(R u37 Z1908 37),Z2815,Z4064⟩⟩,⟨⟨(R u7 Z305 7),(R Z1206 u22 22),(R u106 Z2251 106),Z3304⟩,⟨Z550,(R u94 (R (R Z1552 u78 78) u90 90) 94),Z2476,Z3663⟩,⟨(R u14 Z773 14),(R u106 Z1756 106),Z2689,Z3987⟩,⟨(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),Z2869,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4122,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1054,Z2036,(R u57 Z2927 57)⟩,⟨(R u71 Z367 71),(R u57 (R u26 Z1245 26) 57),Z2332,Z3353⟩,⟨Z599,Z1579,(R (R Z2562 u58 58) u178 178),Z3823⟩,⟨(R u1 Z823 1),(R Z1843 u164 164),Z2765,(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4149,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1132 7),(R u106 Z2161 106),(R u57 Z3123 57)⟩,⟨(R u26 Z443 26),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2383,Z3430⟩,⟨(R u7 Z714 7),Z1600,(R Z2643 u113 113),Z3924⟩,⟨Z903,(R u101 Z1890 101),Z2795,Z4049⟩⟩,⟨⟨Z182,(R u71 Z1175 71),Z2223,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z515 u3 3),(R (R Z1468 u30 30) u157 157),Z2430,Z3609⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1692 65) 101),(R u60 Z2664 60),Z3952⟩,⟨Z947,(R u37 Z1913 37),Z2830,Z4069⟩⟩,⟨⟨(R u71 Z321 71),Z1213,(R u106 Z2260 106),(R Z3311 u124 124)⟩,⟨(R (R Z569 u28 28) u140 140),Z1556,Z2484,Z3670⟩,⟨Z777,Z1773,(R Z2698 u124 124),Z3992⟩,⟨Z1000,(R u101 (R u71 Z1988 71) 101),(R (R Z2884 u64 64) u184 184),Z4102⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470909 ok2470909)
