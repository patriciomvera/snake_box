import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2471839 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13893058618) (lf 286725) (lf 286725)) (lf 102815948431523) (lf 5839167571) (lf 140203907735783)) (node (lf 927837191354318982) (lf 12148170899) (lf 14967070875) (lf 2089087)) (node (lf 17593863946260) (lf 140200551866551) (lf 1153045214162190496) (lf 3178821)) (node (lf 35736342700049) (lf 119310502125765) (lf 16175145189) (lf 138548666662936))) (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (lf 486413501586505740) (lf 46734814781461) (lf 132507192107241)) (node (lf 1543675923) (lf 1499289) (lf 51132995575837) (lf 141304358904033)) (node (lf 120409073868947) (lf 4362469408) (lf 59930162520101) (lf 3211615)) (node (lf 3422871587) (lf 12175328519692063703106) (lf 1941613) (lf 102266124582956))) (node (node (node (lf 319495) (lf 15033172047) (lf 319495) (lf 319495)) (lf 12819243183) (lf 51682885648406) (lf 2023603)) (node (lf 46730922074131) (lf 855787295844155546) (lf 105785658228184424664121374) (lf 3350935)) (node (lf 846764701413228692) (lf 97926681079912863791333380) (lf 1062977070777794724) (lf 11543085063)) (node (lf 99517413499043) (lf 14027432133) (lf 110016382146554406048989228) (lf 13423247432))) (node (node (node (lf 86321394720901) (lf 139653278580836) (lf 86321394720901) (lf 86321394720901)) (lf 11879702701) (lf 123709622493337) (lf 8523833451)) (node (lf 117110136348821) (lf 139100905906333) (lf 53332622934096) (lf 3227927)) (node (lf 10671579287) (lf 7896134315035445444742) (lf 66527500755045) (lf 15033171975)) (node (lf 12282290339) (lf 62128917192781) (lf 139104127393965) (lf 13423263816)))) (node (node (node (node (lf 1335429) (lf 12885450816) (lf 1335429) (lf 1335429)) (lf 129205167022243) (lf 5839151123) (lf 8855513644349823500462)) (node (lf 5435957261) (lf 12550824099) (lf 68725987057755) (lf 69827176546366)) (node (lf 88520954929301) (lf 140200551833759) (lf 6778806307) (lf 3162443)) (node (lf 123705863954589) (lf 119310502125705) (lf 1925227) (lf 102265050841116))) (node (node (node (lf 4630683653) (lf 16107044931) (lf 4630683653) (lf 4630683653)) (lf 6936768500368374268044) (lf 46734747664404) (lf 9445818464107209818288)) (node (lf 1812127763) (lf 2039989) (lf 105181121531399715726917660) (lf 141304224555201)) (node (lf 51129505521685) (lf 811075) (lf 486445941139456036) (lf 3309933)) (node (lf 12013838499) (lf 1925339) (lf 68726792478821) (lf 11543371820))) (node (node (node (lf 1630343) (lf 16913129596) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 9076798002144061571270) (lf 135255098540210)) (node (lf 46730922074117) (lf 103916399665325) (lf 123710025195679) (lf 3326217)) (node (lf 1302559) (lf 117111478853765) (lf 468430992672604198) (lf 1490951)) (node (lf 11611185285) (lf 1062963875027648652) (lf 139104127639781) (lf 14362771542))) (node (node (lf 95118293049477) (lf 11879686289) (lf 9150562459341049888920) (lf 2072701)) (node (lf 47830433718291) (lf 35738356244511) (lf 141302345490649) (lf 3227941)) (node (lf 14966579351) (lf 44535120453701) (lf 66527500755017) (lf 15436144742)) (node (lf 15503646887) (lf 62128917192721) (lf 62129856929895) (lf 14362787926)))) (node (node (node (node (lf 1335443) (lf 116561118134336) (lf 1335443) (lf 1335443)) (lf 26941055131685) (lf 14698586323) (lf 62129856946225)) (node (lf 3288604689) (lf 12148170917) (lf 68725718605853) (lf 1153061708850118878)) (node (lf 10404368998033204142098) (lf 9371810785588751483038) (lf 15504023779) (lf 3293515)) (node (lf 123705863938201) (lf 8560226109437932765320) (lf 8255299691) (lf 117658213859356))) (node (node (node (lf 13221601413) (lf 17046683715) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 118761551708356) (lf 1007699)) (node (lf 10403094675) (lf 549473243359494186) (lf 69825498701915) (lf 3162371)) (node (lf 414348759850500108) (lf 1859779) (lf 130307497681093) (lf 3285391)) (node (lf 8338730055520019054755) (lf 6241787981) (lf 62129722662989) (lf 131952938975276))) (node (node (node (lf 9731907717) (lf 131955623329876) (lf 9731907717) (lf 9731907717)) (lf 1450033) (lf 9076798002144061472918) (lf 16577781975)) (node (lf 99516339626131) (lf 139100906021037) (lf 140202699612375) (lf 3162383)) (node (lf 4228112407) (lf 7822338331541218279556) (lf 9076870068535266394310) (lf 12886007872)) (node (lf 15369281669) (lf 909391) (lf 132507057823949) (lf 16107602032))) (node (node (lf 647185) (lf 16174686353) (lf 6376104027) (lf 8389607516)) (node (lf 118209782145171) (lf 69823216705583) (lf 141302345441489) (lf 3309863)) (node (lf 35736342749213) (lf 44535120437257) (lf 66528037642313) (lf 17046757502)) (node (lf 1908901) (lf 123709085556881) (lf 69826438324327) (lf 16107618416)))) (node (node (node (node (lf 1089541) (lf 1597519) (lf 1089541) (lf 1089541)) (lf 59926672416781) (lf 14698569875) (lf 508967238281003056)) (node (lf 11879587985) (lf 846776247694688404) (lf 68725987057741) (lf 1148553160883421374)) (node (lf 102814874558611) (lf 4362584112) (lf 15504007331) (lf 3293523)) (node (lf 7084274890716363292816) (lf 745551) (lf 15906726059) (lf 138548935098396))) (node (node (node (lf 7231862348606289805445) (lf 125357748158536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243499) (lf 118761551593620) (lf 679987)) (node (lf 12013756563) (lf 105016045559963) (lf 69825498701855) (lf 3252619)) (node (lf 86322065875085) (lf 55530236715013) (lf 1062977070778040484) (lf 3187075)) (node (lf 1315075282931302404) (lf 7315497029) (lf 68726792429645) (lf 12483723322))) (node (node (node (lf 13490135177) (lf 139652339056726) (lf 13490135177) (lf 13490135177)) (lf 62126769446957) (lf 119311441764505) (lf 8523849851)) (node (lf 117108257235077) (lf 139101174472877) (lf 9371954918371161129118) (lf 3293455)) (node (lf 10805829787) (lf 56630687899719) (lf 9076870068535266164902) (lf 1105999)) (node (lf 125906229436549) (lf 1958095) (lf 132507057627309) (lf 12483739706))) (node (node (lf 9961593105864873607174) (lf 1378133375235407890) (lf 8255168603) (lf 140754468831420)) (node (lf 7896026202252887867526) (lf 140200686117039) (lf 1013431976446263456) (lf 3309875)) (node (lf 53328528777241) (lf 468414498119122952) (lf 132506789404873) (lf 105563317338136)) (node (lf 58826892337187) (lf 132505178546321) (lf 110621361574202983892762670) (lf 105565599039546))))) (node (node (node (node (node (lf 286739) (lf 117660227125306) (lf 286739) (lf 286739)) (lf 129204227498147) (lf 6107603027) (lf 132507192058031)) (node (lf 1187857) (lf 12550856883) (lf 14698569883) (lf 69827243663423)) (node (lf 13745371906056) (lf 140200551866543) (lf 1859683) (lf 3195205)) (node (lf 53328528744465) (lf 128106595147973) (lf 15638241481) (lf 94568469331996))) (node (node (node (lf 2483134469) (lf 15033983072) (lf 2483134469) (lf 2483134469)) (lf 103915460059301) (lf 51132995510293) (lf 132507192107217)) (node (lf 1812111379) (lf 2039991) (lf 68725718556701) (lf 141304358904001)) (node (lf 837756402579759250) (lf 565315) (lf 57731139018789) (lf 3277151)) (node (lf 3615787041520735256611) (lf 1794253) (lf 62129722712165) (lf 105564659515436))) (node (node (node (lf 581639) (lf 15301640271) (lf 581639) (lf 581639)) (lf 16040468655) (lf 47834259308566) (lf 1859795)) (node (lf 46731190509587) (lf 846779546229620890) (lf 105785658223678075989245982) (lf 3178761)) (node (lf 846764701413228684) (lf 117111747322053) (lf 1892455) (lf 11543830572)) (node (lf 125905692565667) (lf 15906513101) (lf 132507057873125) (lf 1474639))) (node (node (node (lf 95117487743109) (lf 138554572243056) (lf 95117487743109) (lf 95117487743109)) (lf 132503030849709) (lf 119311307448473) (lf 8523833435)) (node (lf 117110136283269) (lf 7084401006900703232156) (lf 53332622934048) (lf 3277079)) (node (lf 12819095707) (lf 8486430125394151096454) (lf 57731273498697) (lf 15033491552)) (node (lf 15503515811) (lf 62128917192777) (lf 8855504637150434525356) (lf 1491023)))) (node (node (node (node (lf 1597573) (lf 13087801408) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 6107586579) (lf 9372026984762365821102)) (node (lf 2214731785) (lf 12550824083) (lf 53332555816989) (lf 69827176415294)) (node (lf 14563942553) (lf 7084410014100092207262) (lf 7181492323) (lf 3195211)) (node (lf 123705863954585) (lf 119311039013061) (lf 7449976939) (lf 105563585773596))) (node (node (node (lf 4630814725) (lf 16107724912) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488486564) (lf 50583239688212) (lf 9445818464106941382832)) (node (lf 3422740499) (lf 1116998272919437464) (lf 105181121517887267174711324) (lf 9482770506747171569856)) (node (lf 144131132739452940) (lf 1614019) (lf 468429893160960036) (lf 3162479)) (node (lf 11476983971) (lf 1053962173398220994) (lf 59930565189677) (lf 117659287601196))) (node (node (node (lf 1122313) (lf 17046683727) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 8191327264458147414166) (lf 17114783975)) (node (lf 46731190509573) (lf 103916399665309) (lf 140202833862871) (lf 3178765)) (node (lf 4228128799) (lf 125908377247941) (lf 131407277777123) (lf 1491079)) (node (lf 15369347237) (lf 663631) (lf 130307900350637) (lf 15033860192))) (node (node (lf 112711552966797) (lf 16174686381) (lf 9150593986187843141784) (lf 68727732019293)) (node (lf 47830836387863) (lf 69823350956091) (lf 141302345490641) (lf 3309861)) (node (lf 14966841503) (lf 40136939708425) (lf 66528037642341) (lf 16107233392)) (node (lf 127005875298467) (lf 101553310987325458780586000) (lf 69826572574827) (lf 15033876576)))) (node (node (node (node (lf 1597587) (lf 125357211287616) (lf 1597587) (lf 1597587)) (lf 59926672416811) (lf 14295916691) (lf 62129856716849)) (node (lf 5436219409) (lf 12148170901) (lf 53332555767885) (lf 1153061708850118846)) (node (lf 10404369013426501148690) (lf 9371810785588483047582) (lf 15772459235) (lf 3342667)) (node (lf 123705863938193) (lf 8560262142083443769480) (lf 4501501009324950700074) (lf 123155772080156))) (node (node (node (lf 11074183301) (lf 17047249022) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 118761551708308) (lf 1007667)) (node (lf 12013707411) (lf 549473243359494170) (lf 53332690034719) (lf 3187075)) (node (lf 414347110381682700) (lf 1613893) (lf 130307766132933) (lf 3309935)) (node (lf 1351717) (lf 7315529805) (lf 62129722662957) (lf 138550008840236))) (node (node (node (lf 110510650499205) (lf 125358687682646) (lf 110510650499205) (lf 110510650499205)) (lf 35737416622125) (lf 9076798001593970114710) (lf 16577781943)) (node (lf 117108525670547) (lf 139100906021021) (lf 140202699612319) (lf 3211535)) (node (lf 6375596055) (lf 8412634141899923931268) (lf 9076870068535266394278) (lf 548871)) (node (lf 99517413499013) (lf 1712335) (lf 132507057823917) (lf 16644472952))) (node (node (lf 253959) (lf 1466419) (lf 6241869907) (lf 68727664902236)) (node (lf 118209782210711) (lf 11732696719070832476190) (lf 123709622460577) (lf 3326247)) (node (lf 35736342749209) (lf 57729259970569) (lf 132506789404901) (lf 12080840728)) (node (lf 1044931881714614408) (lf 132505178579089) (lf 69826438291503) (lf 16644489336)))) (node (node (node (node (lf 872488965) (lf 1695939) (lf 872488965) (lf 872488965)) (lf 59926403915789) (lf 8043744303020015894674) (lf 508967238280806448)) (node (lf 14027071633) (lf 9076653868811560468630) (lf 53332555702301) (lf 141304359002353)) (node (lf 120407060603027) (lf 4362584096) (lf 15772442787) (lf 3178845)) (node (lf 8265006124671624741008) (lf 876623) (lf 16040943787) (lf 139648446742556))) (node (node (node (lf 1105927) (lf 131954818023496) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 1761367) (lf 67076786634802)) (node (lf 7748434236364146507923) (lf 105015911211163) (lf 69825364451415) (lf 3285391)) (node (lf 88521223348365) (lf 55531042086981) (lf 8707908163813707907236) (lf 3219847)) (node (lf 11611185315) (lf 5167947789) (lf 68726792429613) (lf 12886376512))) (node (node (node (lf 24740957888517) (lf 125359358771296) (lf 24740957888517) (lf 24740957888517)) (lf 62126769446929) (lf 123709622509769) (lf 8389615723)) (node (lf 117110136316053) (lf 103915996946589) (lf 9371954918370892693662) (lf 3326223)) (node (lf 10805829783) (lf 98530627489893313900199942) (lf 9076870067985174806694) (lf 1695879)) (node (lf 1368103) (lf 1712209) (lf 139104127590605) (lf 12886392896))) (node (node (lf 1302673) (lf 12282405043) (lf 6376087579) (lf 17181941948)) (node (lf 7896026205551489900678) (lf 140200686117023) (lf 1153045214564909216) (lf 3211583)) (node (lf 35736342732817) (lf 468418346611163144) (lf 16175145191) (lf 10201096216)) (node (lf 58827831877675) (lf 132506252353681) (lf 132507192090855) (lf 12482797626))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157785346106) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 5704933395) (lf 140203907735727)) (node (lf 1140957193) (lf 12282388643) (lf 122060489244826) (lf 69826438225983)) (node (lf 17593863946248) (lf 140200551866527) (lf 6913040483) (lf 3227973)) (node (lf 53330676293657) (lf 119311039013063) (lf 16712081641) (lf 12080873500))) (node (node (node (lf 4630618117) (lf 15301640259) (lf 4630618117) (lf 4630618117)) (lf 95119232770189) (lf 50583239802948) (lf 9445818464107210014896)) (node (lf 3422724115) (lf 1581237) (lf 68725718491165) (lf 141304224686305)) (node (lf 981871590655615122) (lf 581699) (lf 59930162274341) (lf 3318163)) (node (lf 11208532131) (lf 1794243) (lf 68727060930667) (lf 11543273516))) (node (node (node (lf 1237127) (lf 16107044943) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 51682885550102) (lf 1859763)) (node (lf 15944596496389) (lf 855786745484361882) (lf 123710025195735) (lf 3211529)) (node (lf 846763051944411276) (lf 125907840344261) (lf 495453140528414790) (lf 1474567)) (node (lf 125906229436579) (lf 15906480325) (lf 139104396091627) (lf 1695924))) (node (node (node (lf 95118293082253) (lf 138555109113976) (lf 95118293082253) (lf 95118293082253)) (lf 16174686383) (lf 123709622395033) (lf 8523833403)) (node (lf 6641530511650192507012) (lf 1564735) (lf 53332622835744) (lf 3195163)) (node (lf 14966579355) (lf 8486466157489704943750) (lf 66528037642343) (lf 15301640199)) (node (lf 12282355879) (lf 53331750363153) (lf 9298240007368015970476) (lf 1695926)))) (node (node (node (node (lf 1204359) (lf 109964048269376) (lf 1204359) (lf 1204359)) (lf 1053944579064422562) (lf 102157552558725185994768402) (lf 9372022478413690945710)) (node (lf 3288473609) (lf 6863008549520194945170) (lf 68725718605909) (lf 69826371108926)) (node (lf 1269787) (lf 9371810785588751548590) (lf 6913024035) (lf 3244363)) (node (lf 123708011454623) (lf 128107668906181) (lf 7315742819) (lf 10469531676))) (node (node (node (lf 10000343173) (lf 16912449603) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488486540) (lf 119311307530437) (lf 9445818463007429755056)) (node (lf 5570224147) (lf 1531963) (lf 1826911) (lf 9482770504547611443392)) (node (lf 3394345040695296950284) (lf 1630403) (lf 486444291670442020) (lf 3211631)) (node (lf 15235080355) (lf 1679437) (lf 68726792478765) (lf 123156845821996))) (node (node (node (lf 40133852274697) (lf 17047347326) (lf 40133852274697) (lf 40133852274697)) (lf 16040583343) (lf 9076798002144061571222) (lf 17114783959)) (node (lf 10182981046450943836164) (lf 139100906021045) (lf 123710025162911) (lf 3195149)) (node (lf 2080595991) (lf 117111747289221) (lf 131407143526599) (lf 12483354682)) (node (lf 12148056197) (lf 647239) (lf 139104127639725) (lf 15302295652))) (node (node (lf 918820095555379332) (lf 132503030833297) (lf 9150593986187708924056) (lf 68727664902236)) (node (lf 10256777031044682629126) (lf 69823350956079) (lf 123710025113761) (lf 3211559)) (node (lf 8191210140627843104918) (lf 44535120453641) (lf 62129454227529) (lf 16912449543)) (node (lf 1368229) (lf 101553901283135817486237712) (lf 69826572574823) (lf 15302312036)))) (node (node (node (node (lf 1597603) (lf 131954281152576) (lf 1597603) (lf 1597603)) (lf 26941055082509) (lf 14698602707) (lf 62129722499121)) (node (lf 2951695242168969035784) (lf 12685058197) (lf 68725987057749) (lf 1153061708849987774)) (node (lf 102815008792731) (lf 1581121) (lf 15369789603) (lf 3211601)) (node (lf 123705863905425) (lf 647245) (lf 16040960235) (lf 125354795368476))) (node (node (node (lf 13221666949) (lf 116561655005256) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 972894631594852500) (lf 811091)) (node (lf 14161191059) (lf 549473243359428634) (lf 69825498701911) (lf 3195139)) (node (lf 414348759850450956) (lf 55530505183301) (lf 130307497435301) (lf 3342703)) (node (lf 55528357404707) (lf 5436448781) (lf 68727060930637) (lf 139649520484396))) (node (node (node (lf 13490004101) (lf 131955757547606) (lf 13490004101) (lf 13490004101)) (lf 62126769446959) (lf 123709622509781) (lf 16577650871)) (node (lf 117110136283283) (lf 106115557138589) (lf 140202699579551) (lf 3244303)) (node (lf 6375858207) (lf 8412670172895966150788) (lf 8781695141208057757862) (lf 1597447)) (node (lf 125906229502117) (lf 1695943) (lf 139104396091597) (lf 16912908412))) (node (node (lf 647199) (lf 3959840803) (lf 8255152219) (lf 8389492828)) (node (lf 6715326495144419672198) (lf 106115691405487) (lf 141302345441441) (lf 3178801)) (node (lf 53330676293663) (lf 57729796874249) (lf 128108608659657) (lf 12215058456)) (node (lf 1400875) (lf 132506252353737) (lf 110620845065368920025317422) (lf 16912924796)))) (node (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (lf 486415151055323172) (lf 1744981) (lf 508967238012370992)) (node (lf 7674638256168252833928) (lf 1499317) (lf 68725987057693) (lf 141304359002337)) (node (lf 120409073885339) (lf 35738289045536) (lf 8634112179769926238370) (lf 3195229)) (node (lf 1335331) (lf 745539) (lf 15772442795) (lf 12081004588))) (node (node (node (lf 73735) (lf 138551887888456) (lf 73735) (lf 73735)) (lf 7449468967) (lf 52232641372183) (lf 2023651)) (node (lf 1220629) (lf 855787295844221098) (lf 69825364418591) (lf 3293443)) (node (lf 103914654638229) (lf 55531042021381) (lf 1044961022799544484) (lf 10200743943)) (node (lf 12148056227) (lf 7315628109) (lf 59930162339885) (lf 1474627))) (node (node (node (lf 9887797112474236461060) (lf 138553498501216) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11215908654132681342992) (lf 123709622509721) (lf 8389615707)) (node (lf 99516339626117) (lf 139100905971885) (lf 1843297) (lf 3227925)) (node (lf 12819112095) (lf 98531217785703672605851654) (lf 1908841) (lf 14362001415)) (node (lf 1324083581831888902) (lf 53331750395977) (lf 139104127590573) (lf 1491011))) (node (node (lf 1433745) (lf 12550840499) (lf 4501428942933745877018) (lf 16980476092)) (node (lf 1253401) (lf 105015911309487) (lf 1153045214564843680) (lf 3277119)) (node (lf 53328528777233) (lf 468418346611146760) (lf 15638257865) (lf 109961363914776)) (node (lf 96218878664867) (lf 8265082710607389065360) (lf 140203907735787) (lf 13087752250))))) (node (node (node (node (node (lf 1204357) (lf 138550948364346) (lf 1204357) (lf 1204357)) (lf 102816082649251) (lf 6107619411) (lf 140203773485287)) (node (lf 2214731789) (lf 12282388627) (lf 53332555817045) (lf 69827176546398)) (node (lf 17593863929864) (lf 140200551833775) (lf 7181475939) (lf 3227975)) (node (lf 53330676293649) (lf 128107668906183) (lf 16175145161) (lf 12215091228))) (node (node (node (lf 2483200005) (lf 15302418532) (lf 2483200005) (lf 2483200005)) (lf 130303739076749) (lf 50583239802900) (lf 8892402629997261095088)) (node (lf 5570207763) (lf 1482905) (lf 105180088500219139439820828) (lf 141304224686273)) (node (lf 1286173) (lf 680003) (lf 486445941139456068) (lf 3342687)) (node (lf 11476967587) (lf 1925315) (lf 62129722712109) (lf 13087637548))) (node (node (node (lf 1368199) (lf 16912449615) (lf 1368199) (lf 1368199)) (lf 12819226795) (lf 122609976533143) (lf 1728691)) (node (lf 46731190542357) (lf 106115557187765) (lf 140202833862875) (lf 3227913)) (node (lf 846764701413179532) (lf 125908377215173) (lf 495453140528414758) (lf 1474695)) (node (lf 12148121765) (lf 13758931085) (lf 132507057873069) (lf 14228553812))) (node (node (lf 112710479126669) (lf 12953460909) (lf 9150593986187843240088) (lf 8255266875)) (node (lf 1237015) (lf 35738356244527) (lf 53332488618016) (lf 3178789)) (node (lf 12819095703) (lf 1646665) (lf 62129454243913) (lf 15301927012)) (node (lf 15503581351) (lf 62127843385361) (lf 1957999) (lf 14228570196)))) (node (node (node (node (lf 1335431) (lf 13893107776) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 14430150867) (lf 1974385)) (node (lf 5435957257) (lf 12685058227) (lf 51133398294557) (lf 141304358756543)) (node (lf 50031738724379) (lf 9371810785588751548574) (lf 7181459491) (lf 3260747)) (node (lf 88521223381137) (lf 8560262142083443769540) (lf 7449960547) (lf 10469629980))) (node (node (node (lf 13221568645) (lf 16913031292) (lf 13221568645) (lf 13221568645)) (lf 8707709976289488437388) (lf 119311307415701) (lf 1007715)) (node (lf 10134659219) (lf 34638576115755) (lf 53332690034775) (lf 9482761497348356702400)) (node (lf 414348759850500116) (lf 1728707) (lf 486445941139210276) (lf 3244399)) (node (lf 15235113123) (lf 5436448837) (lf 68727060930661) (lf 125355869110316))) (node (node (node (lf 9740205138888510980100) (lf 125358553464916) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8781505959783715651750) (lf 9076770979996205891734) (lf 17114783927)) (node (lf 117108257235091) (lf 103916399599773) (lf 140202833862815) (lf 3326221)) (node (lf 4228112411) (lf 125908377182341) (lf 131407143526567) (lf 12885426183)) (node (lf 15369412773) (lf 778319) (lf 139104396091621) (lf 15436513382))) (node (node (lf 385041) (lf 16174817457) (lf 1794139) (lf 8389607532)) (node (lf 118209782161559) (lf 69823350956063) (lf 141302345490593) (lf 3227943)) (node (lf 1318945) (lf 57729796874309) (lf 66527500738633) (lf 16912539772)) (node (lf 1450151) (lf 132506252353741) (lf 69826572574767) (lf 15436529766)))) (node (node (node (node (lf 873787397950718084) (lf 138551351017536) (lf 873787397950718084) (lf 873787397950718084)) (lf 59926672416805) (lf 14430134419) (lf 508967238281003088)) (node (lf 10805715085) (lf 12148056213) (lf 53332555767837) (lf 1153061708313116862)) (node (lf 120407194837147) (lf 35738356162593) (lf 15772475619) (lf 3342673)) (node (lf 123708011454609) (lf 630851) (lf 15906726115) (lf 131951865233436))) (node (node (node (lf 13221798021) (lf 117661166649416) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 117112082825364) (lf 811059)) (node (lf 10403111059) (lf 4501284809600976371738) (lf 53332690001951) (lf 3227907)) (node (lf 103914654638235) (lf 55531042054213) (lf 1062977070778040516) (lf 3252619)) (node (lf 55528357404677) (lf 6241755205) (lf 68727060930605) (lf 1491124))) (node (node (node (lf 13490069641) (lf 138552827412566) (lf 13490069641) (lf 13490069641)) (lf 35737416605713) (lf 119311441764553) (lf 2039929)) (node (lf 117108525703317) (lf 139101174472885) (lf 8265145767599913156766) (lf 3260687)) (node (lf 3468267126628559306774) (lf 1630279) (lf 9076843046387410583718) (lf 1597575)) (node (lf 125905692565637) (lf 1827023) (lf 139104396091565) (lf 17047126142))) (node (node (lf 647215) (lf 3959840787) (lf 6376087635) (lf 17181941996)) (node (lf 7895918115861830975622) (lf 106115691405471) (lf 1153045214564909264) (lf 3326257)) (node (lf 35736342732825) (lf 468418346611163204) (lf 15638257893) (lf 102264782405656)) (node (lf 32438613270563) (lf 123709085524113) (lf 110621361578709332567638062) (lf 17047142526)))) (node (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (lf 486415151055323148) (lf 51132995624981) (lf 508966138500743216)) (node (lf 1204243) (lf 1581239) (lf 68725718556749) (lf 141304359002305)) (node (lf 120409073901723) (lf 35738289045536) (lf 1876069) (lf 3277149)) (node (lf 2617548835) (lf 876635) (lf 1071986469458690218) (lf 12215222316))) (node (node (node (lf 188423) (lf 14362001487) (lf 188423) (lf 188423)) (lf 7449600047) (lf 51682885648454) (lf 2023635)) (node (lf 15944596496403) (lf 855787295844221082) (lf 105784551419033653416149022) (lf 3326211)) (node (lf 720662262378037388) (lf 97926090784102505085681668) (lf 1062975421309026468) (lf 10469212167)) (node (lf 15369281699) (lf 7315496973) (lf 68726792233005) (lf 1597620))) (node (node (node (lf 9887797121270329483268) (lf 131956697071716) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11216124826914795126800) (lf 123709622493385) (lf 8389615675)) (node (lf 117108525670533) (lf 139100905971869) (lf 53332555735073) (lf 3211543)) (node (lf 14966595743) (lf 127008023060679) (lf 62129454243941) (lf 14362402902)) (node (lf 1324114368627269638) (lf 62127843418185) (lf 130307497500845) (lf 1597622))) (node (node (lf 1433759) (lf 12148170915) (lf 14967070931) (lf 140754468831420)) (node (lf 18143619768341) (lf 105015911309471) (lf 9445746397715736690848) (lf 3350935)) (node (lf 53330676293661) (lf 114912455614661) (lf 132506789388489) (lf 131951596797976)) (node (lf 102816082665643) (lf 1728595) (lf 132507192090799) (lf 109963645616186))))))
set_option maxRecDepth 524288 in
private def p2471839 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1efc00b472b903e005a392c827002d1c7641980168e331e9c00b47119036005a383c819002d1bfe3aa8016874b0e9400b432d865a005a197c32f002d0cae195801686630cc400b46f78dfe1bda379c6ff0de51b3e37f86ce8d931bfc364440d8e4a10321d0c725074101e63928078800b1c9400246ef8e6e1bba374c7370dd11b8639b86e08dbb1cdc36e47038e6e1c1a37cc73b11d91ad639d86b48db31cec38e46d58e761c0a366c73b0d991af639c86bc8da31ce4395440d8e3210321d0c711074109e637c827880f31b6403c46bd8da201e2305c6d500f1001635e80048beb0f442fa43d987b2182a361c03d0d850c262bb83089207104424248e78ac22422466c32d1205182614188e68bf309fc46641dd808207720efc04103bd1036193840c8bef0f442fb43ed87960fb21a0c3230681130e1e885f889830f3c26144bf879e12fa1fec3cf09810cfe191833e809f00f4027435d80860d721adc04306b50fae1e583ea81db00fc076435186560d421e9c3d307f903de02280f681eb011407a40fb808a03ea26cc3d90c110f5e1eb84d888370cbc20d435386560d4a28ec3310a39135e1eb84d689b70f5c26d4365865a0d921b0c32d06c118361ec860c86c70cb41b140f9808a03e24b4c24912d123fe1eb88fe913f011444f43f787ee02024d0c4cb09f5241e328835f0aa11b5e36b80788dbf001448386de919315dc464499f8c7a14fa4cec5110a71079e0f3824e93371cec01586b58d6a00120b6c4c902d926662568698932f125433648f78cbe0aca459c283059e23da04cc0991165265628a81b0932718dc294499182320afa131c26d04c602024c7c2010579263610181b08e17125445d430f84d20202186c30f00fe0c322fac3a10bea1c2c39d872c808f011402387710c9e0a6a4c4c283059e26224c5c2831313081415e49878bfa1a4a4c2c6590ce5260e2e98540930312f425d88a692ff108421244ff8ba6072c2a0445187ae0f4c27f444b889618fc22847318ca20d7c22846d78e621b5a4bec5d90c510d56195835492f715e4300862a92f3015c04e44218c6a1084295453b83962322184c1cb0a2214ea183c307061202024bbc58112eb170c4b9c5130a7125c63388631084925be200844292db1964338496b8a22256a4b4c59b0415259e0dd82010451259610081b092c704640a04961880e12bc21f495f8cb21a2a358c7390d620012382c7370e091b1e39b86c692bb0d5c21f495b8c9618042a849598baa19da4abc65f12ab127433847138e260e824a9c5950c55254613e82c90531253e2d0867c929b103c22b843292970f941bd49498b36189a4a3c631084d24be19b892e8deb0d642a4425d84ba1bd403c494584b20c82369c6d300f1250e12c893c92830d6449fc5050a8924f60bf832092771004213493983aa0a6249bc5730a7124d61f184e68e1b1c341d04933853a1fda498c177063524be2828526925b0cdc2b6852e92570614080426f84de14aa494c3370855249e03581468e1f1c7c35dc3a10d761c3a492c06b045d248e294862f0cdd248603c82f30dae1cc437e491f8b5e19ba48ec34b0861246e208843692330b5c33d49178a220d1c2ba853c922b07441a7853c922717ec28b8550922305bc18d490f882210c2486c2650101242e2e185130a6d1c262c3862c8d671acc38483a09213141429449078e761ad2482c25b07d2187a481c3650afa0d82480c6590cdd182e2ca860b049a092415e48ff82ca120426c48fd88021102158c665056123ee30282650c5523e635286788c6718cc33848f791ce020447ac11505fe0afa473c1ff11cd23ce1a3853691e3145429c48ef853a1dd2476c70b074123ae0e7829891d30b2415f48e785fa0af2472c303060a0202471c69d11c3132c326869491bf0a843db48dd84020b0a17bc0d7081e10ca17ac2f505ed236e25a868a91a30afc161815d11a12366169867a91af190c21948d58d3a19ea17dc2f905f60202469c201045523461238080919f144429b48cd85ba070414c48cb8bba14e2464c5110a79231e2e78538918b0f1433b48c38c021a4a460c35f0ca2113a45fc6590b7619ba45ec4a31177197c33848b98c7a14e245bc3470a7922d628285610a550bde17b8080916709040ae80808cf3175c33c48b1882210ca457c401085122b6326844c9157125c09a46e58e761b92137c6350851099e137826704d62052137c7a304de1ec23fec49708551d363fe874d002d22a63e6857f0fa1229e03c83a10da61cec385442d8c8610b429e48a5881e113a451c49702fe138a450c5110aee154a44fc161016e03d244ec5ed0c31226e0bb83209133103c2264897881e1122067c0cf082610ca44ac4a30ce1224e15087e09123128c21346c380f2013c36887390d85223e07082988db7019411746c180f21b0436d488d893a138a445c1db03e522262e981d50a7116162c2862c834f08bc11681a70419221e0c2831a910b0fec27e488382fe0c6a440c29d0fc11ae600280790d6a1cec36946b7800a1ae435b487f882a114a43ec07b00fa0c2a43dc00507421adc39b870c90f3168433746bf800a1b0435f48778cbe19ba43ac26b0c4921ce03c825f0deb1b4439c86f490e3064c0c48080874f0e9c00b486f87c2126c273486d8fde15943f8486b868e10c2434c7ed0ad61fc2433c2590631) (ReplayFast.packedGroup 6 0xbb42f986889123031c4484abb84fa0b3415f4ab9892e0e46419878686ab0e441e283548def1bdc3894ab7886610c406a832a956b091c1054ab385021ce2309c8270c26164a558c16101ed2abe2638694955b0a141964aab8cb22552554c51103a206fc196855691d309f447445598ca215f41af85588363091c12581b09413193450440f58756004c00a832f065a1cac265864d08a6112422e80f4954f00545534419883202c42424aa78026002c1d5828d13d52a9632d85a90cdd2a8e21486350a4d29ee24584b109c528662838a188923124453d46b18d621c0419f4aa18d3619da54fc23509ce138c04981550c15256e11b82330a8d233e2bd895a91871a6c32588c28ae715cc4674a9d8baa19f228bc5fb0a2e241a54dc5fb0a2e154a54cc26b12492a5e22b8896952b0234047861e92d715cc4b54a7194e219ba549c4cb0d421a42045c08f01161392548c5870c552a3e32d85ad0cdd2a362d789009037096c2da881a95171c841fe4a898912126437c4a87830a2a0a542c5030a4d2a0e24a84e2950302f40834a7f8182032435a4a7d891229ee32e867094f316d433a4a778ce219bc1de8a7589121c32539c4b7095e229a538c62f0a4d29be05e843294d70bb417788a68b4b16945354a6d84aa206c4538a6b8cb619ba2f5c5ef0bd6229a534c1c900d208bc11485990419299e0bc888c94cb0d641bd49418bda2502339c62f0ce5298e199852694c326a4317854494bf1af4365805c94bb0f8c2724a5b84b60c82529c66114a52966200843e94af0bb412a831e94ab103c2184a538cc6229a528c43f0c6a1512527c6630d0d209e1f48826949b0d642a24a4b8b661862524c34f00661502523c5110aad29163238432918f16044634a438fb2197c3fa4a4182ea0c6a51fc245147d263e144898e93230a2c4c84a3f8356082a486c271121928f60ad80f4947710c451cc433146f00d41a943f789f6140426783f6946b101c204887a92fb08240d846d5850a0a1c19546b981d603a435c46c5867e1b54362426d84da0fcc4be4a33868e10d429e49878d420c043278986886b190c21a42d585aa1e22518c4b50d0d28be29386350849222628a8888945b12343384a2b8f0e037439d4a2985b6034414c458f8b1e18ea513c41905021922512c4a312d9288e24a8670942f210450b4a2180ca051a50fc297045d1dbe13a876e943b09dc202863a8beb08dc2fa4a1b8a0e149a383c0d101ba1c1a50cc70d0a121ada505c73f0f1a229a394c4cb141507ae329851903d6154a2e0c5c107421ca250bc7611042229a50ac1810641284e42f885b0d422182387c5eb0d11129e38784a694231e4c06880dd0ea1283e24f85b50cd92836140873a90870c9c1918424904b27144f288a68f531ea43a087a5114d1d9642188250eca229a505c45b09f5282620a8648940f05dc4a24a058302182a501c5150a7d276603583c88b63273c4ec85b10df1212642480150016004c3a14a01895a1a2a4ffc5cf0ced27f640785d5102927ee1f784fc93f31f442e787cc93ef0fd427e49f5830a0c824f9c1510201277621389dc93e308dc34449ef890e138a01ec03f007a04121d7c3b1075e10aa4f6c2dd05be1e0a4f5c32f066219224f4c3cb079e1392213c427076e10a24eec6bb0e3e12a238dc9dd0d7a1b5c38d8723097e10044578427076e12a24f3c9dd097d279619383230851278e0b982e906351a7e3eb869f0f7527862ee867c93bf05cc0a9810093bb100c23884268dbf100420286df01d9276e1e883cf0d0d0bc633282f10bde1a224ecc9cf0a5e0cec37c49d78b4219da4eac2eb0d1526de17589b693a717b434349d189ca184c34649cf8b46141c29449cd8806121c21349cb8bd6168c30c4345868a15d429b49c98b9219f24e3c2eb126120ce16f867a901f203c41949c5807e00f408149c385da0bbc30549c18bb6172446648db8cca0bac46d48cd8f8a23324dfc0af01ed26f60c281770f2526ee3f280150016004c39d49b9818e125c21349b78cca26a24dac6bf1367121c249871293630bac18c49af87ca0f7448449ad8a22187c30e85a10bce14dc2a8833313570d5c1bb49a98bda1a221aec60b0e060d724d3c5050a911d36005874c934b0f6c30f49a382c605ac242492d85b219e2484c4b10972229a476c405084d233600a801300161cda419c0150026002c39c411188f60442417c5b3125920ae06e8146904f0f84453474d802a004c3a6482384b2187a40fc2cf00ca08a240dc2550b4a229a40cc3fb0d4218b236dc2cf0db5112e225844d0ca20d8a405c5130c911f7e145828907491efe1e284368f4f1d6c15f477180a202723b7c5090c751dae33a866f0922129432d870c8ecf0a24161475f8c8e10da2aac5550c7a15623adc12107491d5e32382890eab0cac21b471183fe08043888080802f1dac00b47518ec61e9a3a1c76f0ea91cee3a5873a8e731d4439c47378e8e1cda395c75f0e551c963b387248e3b1dc438e47198e861c621eac3d511990eae3ad83aa8e0f1d6438346ff80761bfa196c04906590d961ea836486c30f541b0436387aa0d8a388c75b0e210d761e6835c86b70f341ad435d864a0d721adc32506b50eae3ab83aa802b00541d5400b80160eaa009c0130755005e41580168f4f208c00b4755905e005a39dc7df002d1ce640580168e6f)) (q (ReplayFast.packedGroup 6 0x124c1f084e693a3295c18f8b73097227425caca53114e17ac5c9c5070b252e46172831a94c317b45304b8f8376078c0f94b8d8c62109c5294b8b84b226c25c4c2a70f092e1e5b688cc947328e452a481581b220525c2c56d0b660f8c411493f8ac224fa494c56f1251288e25c8a2297070a9c3e34b81854e1f225bfc3d1079e1a325bec1c903e52db61698b6c96f7072c45c4b7985422dde15387b695bb06f456e4125857a04941614b75851219225b9c5eb14a61a225b8c68d0d16198c2f5467985c219e2092c16302492b6e16f82e10f39234e145811915b6004a0e0c1c111a52dbe0e98298903f05d440f4b6b838a2daa018c03106a52db608e814096b302445ac4b6b83b21cea5b4c2eb0fb12d9e19b88b495132a3c3388a890da52d96168867a96c70b443ce4b6182a211025afc429066e2d765a587cc96b70d1c2bf838e96b3024c2724b578ae61f524f7c4b113dd2d5639685f696a7067c2a44b518d6a1bb40ee4b4f837a073439c4b4d8882200a1bcc35906f11d56197875493ab19944ea4b4b8cfa19ec2e786ac969300fc0218444968f047400a420985a62c7c15e811d0412005433d8a9d0d592d1612b83209597175446641ab853606ac15e417d82fa2b2a5a1c2d113c12d062718b05090e1be259fc2ef14812cf625a8a5886bb0f341ae4b3b8bc219f24b7c03f008625bc3ae4b398cc21c3259bc2eb110525fe33d867d0bae1ab2494c33712fe24a2511c17509c515ce32c8a2286a315cc2e78351006e24da59ac0d501c627aa599c11501012cc62e5853e965f134434c41d7869e075c29f48758af621d2465c1cb11950bde22c82f6965b002c00980150e4903d600580f49657202c58c45f58b1617d255fcabf10e12ca634e8690964f03f415543d58ab60f542a946db84d2178436d4b2388660e0421b4aad8aee144448a8aad0c91217e34d867a90772c8c42f856f10752c961db8376964715c42b58838955b07a45568a4696432c6429e4b1f85a60afa556c28715592c760058013002a1caa58dc013001600543a84b19869e0d2c1d58b17802600541954b158a2a1922589c34b0bbe15024fec60112f9218e34e86a110c520561a48438889f0a0c3244049902a17144fe4045808a012422744d5860e1a5434984d51623181404043f7805e0fda587c15102092c360c2810496171c9c2604af189ce11c42604aa7881e2c2a187c30f15e1089e187822681330c3c04c40f5861e03d2486c30f154d2396187890c80170c3c0054013861e004a00ac30f00290c1e187830691a30c3c47242fb861e0bea131c30f04c522ce18788d090e30c3c4594081861e0202017c30f10e100b60e481f3005e00b421c4a37886200d421948c5886210cc4628a369617115c4354b09882a1b7a583c34708712c1627183b109c92c0e2eb867c96030bac18d4a93808a2a4a57fc0210d852bf60c2894495f70b4433e4af984b6285252dc18714b52bde32f891e95eb0dac2a249978b5e265a375c0050dd606e2579c359087d2bbe06e8069028916d62da84a50ce9231e0e788c695c729fc369496585a619fa46ec1c712a1207e0c386c08fcb072457147c58caa225a3b3c257114d0c4e3408312861f1f1414e87e485eb125433a424183c6259204cc2cf0132263a0d8c22d045216840d985288133003c0d8881f0132090417a8163061d0bd61678142844f172c57741b18402003c00488dd059e0a240358065002a0bd4472851b0ece058c459831303620934113859e903f0804007800911ba0b3c14481bb12ce207c03580150a361d9c0d8816301012bc62f085cd00292bbe2ef801495db0b844f048dd859e04743ef88dc91db030447649c9939219f42ed89ba95d70d3c3af43c38c560f0c3124a1f8272287a574c33715452b9e2e2867e95cb0a943db4ae380d208ba506c27f14192b86345823f0d0d2b7e03c873295bb073439d4ad3823a0afa2ccc599057901860308146814302840824acf820a041c05080ec8dc71b5c37180ec958f16e424c86749553196455289010ce216e424488a6953f07040e9874292cb0a2428c81bb12c91e9e2ec85c710911b7e08e8484864f0c9c36f400d801a1e9a496c51b125929b612d8a6c8c270f2c309471b879e1c6a54cc9e9153d29ce1918ac6935f0f3c4d745eb87a217aa413c3cb104d26061e78a728d7300fc35c4451879e26021fbc45107ed24261e789089527190c56946b186461ac2534c00914d128d61938a348dbf00fc36f4a0b8f1e282a516c577155125062af89409453176454c492f8cba28b23abc28b0ead158e2b1892e92fb193454949378a2224da496c28912f921361408a28868b14441a248018caa2b3a28bc5790a2d15ce2e785728d4f1a9c496474d90021d321eac04907a90d96024836486c701241b14615909a002c30a4adb840a0b0a56cc3e306ed2ad6166867a8c2b213400a80130e39184e30a86128f4f04841458011000e0ea43d38ab505852b5e0f48653148d2b5614282870e6d291e2bb8a4686c301241b04ad3886210cc01a80af06612b4628c81e30aa5269e2b189a6959f105c0788452959b0f940c384e695970f942724ac9859e04640a246f58ac6141437a4a77954a29da1bec3e506f92b1e19a833910f52b1632c8686958706f40e6832e9583127433a4abf84d21b6a558c5b7120102de05b8ab0957b) (q (ReplayFast.packedGroup 6 0xbc51049eb801600544f54a0d8c1e165a502c2a90fe512a625488428db7123c25086da88fb11f43ce44278aee109a23ec55d0aca15ac23e42d185a60b443c14297852e1e1a170c29d05c11b6e5bf8b72856f196415b42e185c21b6a4f8c9e916811d0e167874283570a140d54329865228624f7c6531559135632784d493cf0a5450f49dd8d4a19ea4d7c2d117310d76021835c83830b240e0453b8aee14ea465c2db15dd105e32a84168f4f193459743c78bae1e9a018c3c7006117ae13d8a0c88fb1f343e784278a22232a1dfc2cd16c50ebe4e0867c804b100445784270256009402f412d8dae1c8c5c689e70d0e11f42f584a1075e04b41df861e82671b5c3918b8d13ce1a1c23e85eb094204cc215447d8806123c23e43bb84b605ee0bd832082670eec099481b856e1a2c4ef881a8b2f165c4cec4230fa912fe20184be929305dc06381008b2f165c3e8859712530a743f847fd8aee26722cbc5970ff924160c0825b063d165e1758597120a2da22cbcba712521ef43a28659141e276c177896d0b4a165c2468321030229aa494c659141e2ac44ed8a2505de0bb44b6848d0f4a071c16486e28f4b16943a087a50f5229b450a47fd8cb21a243fe866e91ff0a8447f4905853a1ee2331cb770ee90ade3308663056d206e344868b0bde1c6a15bc631056d165e32c866f103612344b643758f320b2c13e809913160dd449385248a3b165c28e48ff853a1dca47ac65913511b7e36f806b119901560b98054852f1e7c3a582db04fa026429188ab052e04740a088f1832622ca469c1d312a122ae3c382cb0f3e026429181d3052e1cec564806b11a521260b98a0486eb1e6406883748ffb184418c476786460ca429347438132051c0a0806902321cda292cad31091148e3c3884d14562542249c2591495107e35289fe864f0c94194854484f316dc3cb426f838e06f40e6871884cb094c3b34005800a02c61b687ca80ab0604369401f838a23c2002cb7900aa15cc05887d50ee6061444382eb000a1ee416882d306421e743c28215018e22aa002c0b10d020c545bc877313ba06143e187470e8a15cc3ea805503660b9417582ed05de1ee43db8283057e0af408687430f0a23d436d879d000a0404083804b003e2d2c3e681b5064e2d7c21487c10d86148c2928083120a02043e88265048a161c0f9400581621a0418a8055036615cc3ea82e505d61ee43db8b790ee61d143e189dd05060afc08687430f0a1b6c3ce88ff030a27bc3de80c1019209bc249841f16961f340da8a190d6e001413c8b390c7509be17282eb0f721edc14182bd05da06143e187bd0e8a09bc27184e70fa212d44a487c90f8226bc2c489288db70a0c15f898b0db51d0e0c280c7092e04b43fe80250e851b6e3a3811d10e21b6c46649dd841202c605889f0928f0aa454e437586ea1e62058c1f9062a1a0402a857305520b940d9827d1752061401e8423059a2aec14c80b1017a0a743f18107003e1d0c24b8ab90cfa1e1c51586ad0baa16645a34743830a09bc5cf46e384fa0a6414e879f0f0e02644268a2a80ab1a0418a841d00a914b61548208807f00fc371450f8ba618b220bc41701e2113202ac05516ae15cc211c29d0fe90dd606e874281db09240d3405581da01541b6c29d0fd50ade4ee894681db01540768ba705be0b3415b81f911050ade0c28b010f11005e0688016844307d415b401781ba005a076c055055227c45d3818500aa00f421180ed0926125c17682ef05ca06144f489f504ae1af43658375020e0db4110437585ca032402e822183f209f415e867d03ea1684110436d8036297a0fcc29d16d103b62118ba713e2061401e8b45030a138c34284b509ce27a4476884305da0bbc4e186d30dc21bbc076892b020a032453f86c306e226bc1b68375084a07e428785450c72077c0d1442393e22c7c33d86ad0c1e121c2498ba7030a00f417682ef13d22cf45ae808d020e0324060842316962c0c3d2852c96bb27d45d34b3d90e60c8258fcba7030a00f44f8818509ce2c7c0498320963f06144f482ed05de0c841378872953b0a743f949f1910e2e9a4bfc423067a1b0c083452d92fe19f43d785a1143214b24e8c5cf0b02189a233c9f110e50e4e2bf862680ab0154104c2a30f6d01565d387cb030a015418d832105d61ee416982d10f0a1e7406384970ffa04d412c8025173d01563e58ba7030a1f4c4f787c30f7a1d1402a87d114ae2e5c10482e505d60bbc3db87b905060af40fa867d169616843e6856b120a2e52137c2ef030a295c27184e711da24d425a83e913861b840768105020200743614209863e096c4e840558f962e9c0c2860f00aa1e1406384970ffa041c0108b9e80ab1f2c5d3818516f209bc3e0858706360b9417587b70f720a0c4c88b1f11fe2a743e48467096a2cf410484e506ae1cdc1ed805507252a7649485c50cf925263a3828311ea23942c384e309ce12d41ed87c9125217144a4492996122a74466426f8f961f4c3e187bd0e8a24a45a5826e92531f4c4948b5c936b221c3e5426f8f9a0cdc2b7852b04de142428380c9018226d233fc5d50cfd2ea65bc88ee974f2de45d2c8ef0ee52e8e11d85469743179c3134b9f8856139c083808f075e0dc41f6804f0d921c5a3b3ca8f0ecd2e760ed804b03e52e6e382833e97331734102822a972f) (ReplayFast.packedGroup 6 0x1e1215bc0bd0f0a1d0c3ce41439202168405a80a9072e001419082b704a202f43c282cf0f3a02643f288f10e6d02d60548423028609f405a80a9072e0bb4177896d151e22fc246849f078e060450588250eca0b2c05e88ea878f0c8401e837584ca0b4614e87dc828702d405482e50b2e050c0b78375120216841ce81c704d6070414e8522844b0a743c34143816a0b3c054839705da0bbc1728597004a0c8401e82d104a221cc05e8083028624042d08225073b0a743cf4225838e08bc115829d044a07fc3c3874b16650e5e4ed8659108d0dd63fa83750f650b46190825105ca02d405485970286116c15bc321020e023401e82ed05de00944394143859e09f43cc87f50f6626444c48a9f078d02d60548a25084502a600284dd004a19a405480b505a21ee4175866513c62dfc18c831b0d121d143de8143012208dc15b81f715c50b4605a80a90563271c3dc40b5816a044e14e8748816b02a405a81f906320094002831b012205cc26e89290226094c5bf866900aa1b6410c82b1072e0e7425442b194fe04b40fbc27503ee0ac210ccb7f13ca0ada089cb7f13da23e43d087410cca119a05ac3d90153001438d80a902260c6418d809102de05cc4ee80b504a61a945bf866909ba1d143de8785056e0b4c4b280bd15ce17545c3411381521c6c002802505ca1edc14189c4816b0b4405a40a98e360ab436d800502ee031c4a4878306360c8401e810701ce0b9417782ed011a27743db8283061a086405487c30da604cc372811312750866063812b0432085420f87cd11ce1f3a4eec0250fa11e0e0128177018e0c6c190803d020e0bbc176808d0f8621ca38dc005004a0b344ee8928856f0adc38d868a8e2309fc36fc1c705310b060de8298844b09f4160822505310c3e0ff8a0f0e2102d635288f911b21e0a01bc0990e8e09ac344868705ca12b43db828313122b4c466830f145201ac01b822d0e6e07fc08c802f0169050e4ef87d0816b23c40a180b50dbd23c63a3828b023223c43a1439387ea0e4a50cc7530df1283615087dc93bf1a943c286790f3927663e7835f0f9127262b1821716cd27163e887850d4a0b4c4b28ad315ce2b2a450c80305961e422afc55f114126be166867c924b023412986c29223127c2e048cb8c86146421f48a18bda124a167c89d0f0a0b3c3ce489d85960b243c1488f809a0dea436c45116e121a64a287f0905f114c44f84848beb24044b683bd08e217d22ccc27d0b31206e24487318b7e16b438946db8a5a1fcc296829d0fa51666165888e8acf221c3f545258ba214da25fc50b0a890f1e5698525078e249222dc65913b510fe51b8ab6887b039c2038440875f11c4203843e861f0fbc2ec89d8844317b42b38544840f00dc195414d861e19f2047c5690ac220e2021c04300821522012c14d004a023c5d387bd0f861d143dc8665000a26a426e87cf05e21a243458905138e179c103822102e601543608a7f0e4e1edc32981e911421f343b78401097d088618d814d804a023c17587b8804b023c5068ba7004a0534110820716fe02f406080c90f0a0ebc3ce89110e850ebe16987450f7a241412c894f063e05bc0b98b6d075e1f342b584930bde182c35b81b50a1214a2186c65303d20a6a110c2e5004a283404787850f6e0b4c4c882210f3a0264170c2e103921cda110c14d011e2834012878505a60b943db828315a60ebc3e6856b057e1d143e187bd05da0bbc5d380fd04b2253c249861f0bce17b43e7865303d20a6c07380b7087a15643e0882f07ce06d4571414d811e079a012cba702ee009418d4133829a02a401f4025811e1edc14187c305de0b945d38177007a295c0638a0d0642096c12c86d3077e1b3415f810d004a04ca089c48f0225079e29687d2811f023c506845b03f2081c05e85990db609641288681062a0a7418681f90f0e1f643cf8665136e071c42685f90d121fbc14c873b0bce09cc4658a6903ce043411046db83f20c6235cc14700d21cea2ccc86713d9116e0478ba707b3271c096c29d0fb1023e506812d011e081c18d80bd02de0a74166827d05322b744b18786840f2e9c4e289e5174e24145bf800509ba2834334881a811f04b40478a0d059a09f44a38ba7000a183c34082e505de0bb455d82bd053a1d2c3f187870fba0a5c5698991022a083c4a7867d13922b741ec85990fda21a414c8a3f017a28ac5518ae9087a0674103833d0fc202042ac80830d721fa221ec10102062a8c574818115fd04b60478a0d059a251c5d380050c1e05dc063894914ae00f44f280e71432241418f825104b210f414e879f0fd2109c0e387ed10d226bc33e85a10bc22ba44dd87e1098a04b221ec0c701d61b6c49d412d88b61cc2047ca0d128e001404782cd053a0a5c12c889d0cf9023e5d380c713ca05dc01e8a57011e2dfc482829d0fde17b44ef408f887a10ec5d38947018e27940bb8107007a295c00284dd141a183c17282ef1576043414e87e310da1fbc2f681330c3a023c096413385de2e9c06389e502ee00f452b800509ba096c09949df93521a344ef8b8c887b2e9c4a3894914320a74307886d0fde1fa453085ed087a1a3250ccba702ee031c083803d14ae283417282ef1576043450c825b04b204ac097801b0942017c365829d0fc61af250cc89b174d227630785a1053a21b444e87ee941f)))) (q (q (ReplayFast.packedGroup 6 0xe4c3e640dd805e2212011c005004624ca038c06700e102d60c289f5046a02d40aa8a82816b1254002827480470a7401140738d421a5434984cf1621008e01180b50e161faa011c02305ca03f406e896f016a197c17382e9117a24bc33786710fba1f8c3c385a1093e01dc3f880750f3e0b6c039864101eb1e1c16d874b038e09ac5148299109a08ac11789e7145603e410181fd0276019400a816d010101ce35086950d262abc267807280eb2a3c132807481bb0b9447086a1016a0b9c17487e30fba1d2403b87f0816b008c3ec4077806e24bc2d28a6d00eb285445340738e9618142fe8263010226ec03285d9034d01c647289788047008c1728061108206144f44061800a212c1e683cf14b220fc326839b07320e5403b807500e20f441e584cb11c21a64350884500ba1ea403088e90f1e04340bb80c7094604ba030c75904fa0b2c15f82bd022a0924040802f131e0194383814680bb09642db861a807703745b7402384fa0b94002807302de05dc011889d057a087413e82e5000a01cc0b781770046227415f818102e60ab407e803b124208c402e843b016e089444e899100c2263c14e8a2b0d71018613e82bf022a26443cf80470c9e06ac04080610e3101760b78177030a08941ce827d113a2b4c4c882bf022a263c15e8205053a1fac07a8a2b124d00ee44e803b0e821cfc3a4898f10e2264437f80651055005e497800502de05dc0c2889d030205cc13e805d002e26f43c6873f0f220e4c47087950d4224e43cb80bd061d005e13e889d057a081415f8ad3022a005c1d680f51635005e13e889d057e04544c88ad3057a08144c7892f002e20843b08a1714220e4c2d281f8802f24bc07a806b028e02f406e88250e56169447086a1002d01764978005016a00dc3d2402380e60c5c0c0817302ee0ab4172800500ba10ec4b78921046208e401181df85960892011c005126603f421d827d057e02dc15e80c1151e24bc1078185030205cc0bb800503be26f43c687870e26193c0d586cf0416008c4c3827883bf03f421d827d057e02dc0b78991022a077c3b187eb0102193c0d5821e83bf09f415f8115132203f421d80b7057a083c0b781df008e193c0d58081041601841d341df81822a3c49784010876083c13e841d0fba1be438987210d9e0ff401188fd0b4216dc2dd80ff0fe21fb421486a116d60ccc4cf81de80bb01cc18b8185030205cc0bb82ad05ca00140fa82cb08b61e3439f85b7124208e44978a8f018201720fac005126609f417282bd03ea01cc18b8185030205cc0bb816f000a097c4de878d0f2223843508797125e2a3c06085b700b9097e13e82e5057e0ab407e8991022a097c3f4875d016e011c3278921035608c4395808100c30374030425f85ca003c1b6421f942201843a8400f8c9a09f415f811515a60af40fa820f0996238434c86a10492166c4b4800f002a02041d68067028e02f44f2892f151e1c4c36780230b6e24a2060c49f018108763da879b131e081456989910c2a1c74035882a83bf2b4c4c88693057a106c4b481af0c91017635986cb0047087c10e802300b901be037823f0c3618641b783ea80e70ee403940c18b7e19d2039c3970642097c002825904ae0ab44978a8f018219c433a862f0b7e16ec10b8213078e25c403981510646041408088ed07421c3400e82b70de21ccc382834103be17dc1b98af481832a3c49782ad05ca127c1e3807302a2055447e8101093e125449780c101922a3c107827d08b60af4054870d0d6e06744b4893312520db4350897d0d26193c3f440a9904220c440e80a91051116e15682cb11421e6c3cb80a90f250f1e179892114321bea12fc25f07732254318889084eb0bcc13a86fc84bf097c1cbc23506410e4e4978aa50222229a1bac5b90ce90c3e2d280371049097e12f89f304be0c8401e810713ca24bc0468873006e29b215bc92f0c66068c43d4275925e19c433a89711086196c1dc86ba84bf02f444e827d04331b7c1ce41f984fa02d449c885310c2284c470885a8223127c19d8970816b1ed43d687b10f5602a635088e081230a743f64037893e29e2002c0a9072e02d418c831b012205cc002865912da24040fc8689091a127c2c582370e8a1ef44534005816a0c6c0b981770632024401b80a9072e001426e876d100e20b433286890d1608dc10c884900aa030406486b70dca09d408882b283f302d418d81730632024405483970b2e009432c896d1202257c344848d093e168425685e7046e162c0a188bf0eca001412883930b02073c45c86250c4e14e449b84f10c860d8c224896f06e9050e439825f0ea61bda05ac03705d61ee40fc8037815202d43ea80b5006e0c6c0b9817702de0c6404880a9072e19644b689010d12123424f82370b16209415b8745028502d60548423006e0c6c0b9817702de0c6404880a9072e0014012865912da2404344848d093e168411b858b104a282c05e82cb0282045408c82cb04fa02d445f88eb0ec902d6165825110e61ea4137803b0fca0c3c1154037816a0f1c51280b5006e0f1e05487d4806f02d417780a9072e25b4246849f006e2a3c1e381810e8a1ef453543c792da127c24680a9072e0c8401e81438f7a099201bc9010b4225b424f848d0cb202d417682ef01520e5c2cb8005028605bc0c082b7104a162c167879d006e) (ReplayFast.packedGroup 6 0x1e1c3a5802f09961a4458480dd0bce1fc4455805d07b613f2007c00f00461e643c8873f0f1e0c6c0b98181030a26f447086a1063201543cb8255002d003e01187f50fd2221c030864d0e961f8c13e82bf022a264456982bd0fd6132c35086990fe209242cd8081005e26ec0418067028e28ac100879f04b2003a030c64d11c21a543f584ad150d00de01b892f14d90156002825304b202a402a816d10b90156060892f151e285c03080748077030449782648047008c002803b0fad011e16f867c80770a7400287f7004700140238401004600ec3e187450f7a01543e980c70f9606140398321046a26e43c280c90d361f4457c8afd172e2484369879d15b611f409d84af1302199c3de87450f862bb433e87cd0b42141c3b785b1143628744cd413b846a01cc2008a5909c6139452e89f1090e0d74333850b0c760abc30940c9846a01cc3db864f0f7a1d143e182e50d2a1a4c25685e716b2248436989f10cce19ec33b8adb0b4209640fd8b9313f1031e0238023007601543db864f0f860b9434e8aaf0d2a1a4c25680c90f0a031c09d87d0818f10040638b6102ee2be452c889b046a041c457836b15fd04ee34e85fd12b22332064c64f0d3a1a4c55787d30bce1a7446a867715b616544e088cd0f9a17543e8807f8ad6124a02ac0470046082401dc29d00aa1a7401d84010fd626e43c3403b80aa032457c843b12de01cc34e8005062a03f416f87e30fd6061457e89f50f3e094411a86d31242071c156807f053200ec05e80e9125501fe2f5829300fd00ee42687dd00760a6439d80bd033a041c45780210d69032634d87f080ab015420087eb13720e4202ac83301920152099c59b04921362064c78702ee25143cf82dd0cf501560648833128e0b9421d864b06ca18fc32b841d01fa1d2c3f8805512b204cc20f84c7090a19dc34b86230c42181427e84f702b211a4091808100ae001c1aa41338fe226ec096c5c50ced032641982e50d262abc3c3867b019205dc16e81aa81931fc42fe8959137501de1d581a6808f011c3e4829d0fd1011e0028023008e0ba417382e511c604b43e187450f7a1f2c0c2813302761f4c52d8afd0d821e7423e872700ee1e1456d80c9090e26cc4f084c10f9a29742d1897f1435032649a84e311da130401f80c9139904ee0118047025a0822099c2e511c61f2c0c287b70e8a1f0c3a3864d05d20b9c3e8869b1186135434a86930f9e020c25684d10bfa1b044668717075a04cc3e98321114613943c283ed0cf227fc3ce89c90f9904ce1f985d500f61a6c3a3813a825b0b9c4a3812d05ca0a7409940c9820a0324361413391c610743f587e3035a1e1c03bc0c7030a24f4080825b026601da0d6c8e305be06b432286470bd60a4414987eb030a183c32b864d01fa19f40fa81f913761344242889f115a114c236838707120e0429e803900d2178a0d6c2df024e238c3f581850c1e195c32680fd0cfa07d40fc89bb09a21e9c20a8a09090a046c44f8add115a114c14c846d0a9a0e1c1c48a2b09b206b412181f283f317340d541f58bc206ae4a2879e825b0b9414e812c834f004c4f5412d91c619343f887eb0d36061434a8ab9095a138a011c02303ea1f52023c04700460b94002812d0faa1f0c3a287c90f72238c3e587b714b62bf44fa83bf0f3a08d44c7892102a225243c2899105c104b60d3812c80ff29a4034807d00fe066c0a341a7853a069c0d581850fd506ae02381ab05ca2aec08681a703f2031c03b87ea83f30b94166878713222b744a286e28357008c3fa41a7804606ac14e81a68357215c34e8ab4834f0b9401188e10d3a1fd2023c2e5004605b40d38047016b0a743e84077892e04ba023c64f00460b9405a8047100a201c3dc869b0d2a12b433d82df11461e22023c64f00460b941418047018e0a743ea87850d360b4c56981ab0d25011e17280050506011c01181f90faa1f0c3a287cb0d36061426a8083064208d403b41f980aa07d60118422834f1fc401181a7016906ae2fe867f119902d642b80b50f91069e17280230c9a069c403869b0d2a1a4c26885fd12b21d320d3c0230fea01543db416d90c6238442b87c910aa02d64018055859a217a011c005004601543eb407780de248202ac02300aa1f2c385802300aa1f2c3e180b480e305545b0406f829627ca02ac0230f7a1d143e184dd02da001403887d100aa24bc2d280370df21c54390807300ee29b41fe82e711360c8447e87b90f0a03fc49d88af00de19ac0fa407382a2055447e4055804601c43e881a70f7a1d143e1816d0c9e0b943e484cb0d32179c0398321125e169401b86f900aa008c19081770f0a08ec17387b903ea07e42b281aa83f318bc30c85470b4219ac2d785b70f9e25c43e6879d06660c220fac747123e19bc3e685a10b6e1e740e58abe835715ac2b887cf0f9a1f044ec8ad680e7008c3e8874705ca094411a82590f3a0ee43c2807305d21ee414182cf10e2262c04c8ad31322064c03288cd0e6e0fc43b8407380461ef43a287c300ed01c6011874702da193c17286a100e62abc47086950d2601ec1fd87c9095a18042fe8a5911fa1f3c466815106b20eb43e081ab0642226c0b780710f0906ae49780830f7a1d143e18251046a099407c879d0ba615fc40c41a780461f4c151816d80461eda09dc8e50b0903e63e187450f7a)) (q (ReplayFast.packedGroup 6 0x244c121430d861a090a1fccad104850fde2a1851c87e72b5c12143f1884e090a1f5c8c904850f565c7824286a30d4412143d190ea090a1e7c9ef04850f3629d824287970f5412142418482090a1e3c55904850ee65238242875728b412143a7920e090a1cec51704850e6e54d8242873324dc1214345868a090a0f5c1eb04850e5e4d68242872b245c12143939182090a0f1c1e304850d7e1af82428723180c121438d8c0e090a1c5c5fb04850e2628c824283d307a412143878c96090a1c0c65104850dce2bd824286df15dc121436d8afa090a1b2c65304850d8e2ba824286bb15e412143558a8613621a1c55b04850d062aa8242862f154c121430f8aae090a185c55104850c26300824285e7152c12142e18a9e090a165c51104850ade2a18364855f150c30642a38a860d8a094c129020901563268054852f07542898b308527239c015852685231d2c14e874680a301445be4279881e1164219424384861f3a13ac6c90e69097e32e84890cd909362dd8a70849310dc3df8352848f00145d340f581ea220a121c29d0fdd00e62db85a50cde19d430f865d09be00e2113c227140508e6338881b0cdd014e21984370716014a118c6730a51087e239863a82f7169424885b5114e29b40bd4109821202bc51e421d86920d0c58b421387560054005801306560cbc218420d8c7e01da0fec2470b3d07e60268183020907d6165878a837b196c2d4866c835b0fe431541ab85d6069e32c895f0d120c6448086110be9068e328840f0c9209fc21f419d8cea126438641818bd212fa0b6c3a30752178a0b3c6870d1a08d4529413b81aa254207fc5810a1d03e60c284e302aa27a401e86d70dfa19c432f82f281eb061424e896d13ea08d401e895714ce139c4f481550126248206ec813102e1e8c3fc80c98b7621da063c5bb1245030603e820c813b2a9454787ae80770d642b48548805f052c5874023804600dc36d87b70f3e00bc350803a805f00bc3f54067876e149a022c3d115be17da011c7f5004600dc3cf87eb0f6e00be44389f504a6095c0c287e30e921f7401787d914860272017c2e50fc61d2434082ad124205544468787059616644c88adc80471fd436d80230cae0c5459340238db600dc01780230f3e00ee43481770fe21e1c2db886705ca00ec521866e80471e7c26e8005008a197c03381770e961f743f187e90f0e008c1b087e1151e19c433785bb0b7e1fb4253896b075e0d643f740678cbe1f743a487e30642095c12989e30cde1b042d085bb0e621fb423781cf0b0225d458c8540808b01140b781770fb21e1c2cc82cb01c2258c56e40458db62a3c3408b910e921f8c3ec87e900761e1c190825104ae094c18d892102a2055403781050882007402586390c6218d4338866f094a16ec10b8213146a1fb40d181cf0b02222a01dc27d01c2166416581b3039e06f40e682bd132207c40f68969065a1c943aa85550b76239c3b4402f81fa0c5422a84cb081e1934022806700762384348824d005d00ee22a84cb081e22b403384f702b600ea054c7e7053a1f1a01bc005006e1f1a04ec9e3151101d62e8862c806f0a7401b40738b9625ca033c4551341008e2c383f508be008a030c58703960d1c4c1405d9632149201dc09b033100e61d884a6806f00143f3402391f60fda007c051039200e2002c005001e1f5c14e8005001e1fda00bc3f90e11003e007817700c1003e0078023002e00dc34e89b4806f005c01d803680ab1054268882e8077005c3c2800f0046235456d80550c9e00ec43387d0807719dc3a389590b8a2334263803b1651015600b87b680771814311802f09f9005e00b829d00b9005e14e800f0d3a0e42007c00f0faa003c00b8037806e1f2a00bc00f00ce0a8c00b803b0d42008c02a83f512f6094418c405580460c6c3e086a1083a03f40b789fd08d20d843e4896b0f9a0cdc45784fb01fe12b447e403b802e01541fa86a10075014e1c6862c8077183c01187c30e8a1ef43e7831b063205bc0b9818104a200ec03980530cde1684316855d0afe256c07c40538f3a1d1c3c2865f0f720c04167809910e2264439b806500a6027202ac055002f008c3e187450f7a005c3e840558c1e008c3e187450f7a1f4c3e087cf0ad20c6c18c8173007601cc4ad805480e724bc31785050a1619c4488866e80cf003c3db406180460c6a02ac02306360c640b98181007621ca007c2a9001e0a743fa878700460b6c02a843b12de0c6c18c81730fba1f8c01d879e80ab0b2c02e82db00c21fa4350805480c3008c3cf88670fe1015647084cb062a25f42fe86050e960c2c017816313f601544dd40378046221a007c29d0fea003c21d8023083a03f44b7831b063205bc0b98181030a09443ee87e30e961e1c3f5803700761fc43cf86a1052e290c33785a110e6071c3f28231045e17ac03280f5010205ac4fb846909f5005e18d831902e600da007c7f5002e003c01188870fba1d243f187eb0d421fc4011831913c600da00bc7f50046221c3f5800f055a008c18a80170fd21f743a487e30e961e1c32684cb0d220934185802f0292059c18c80370fe21ca44fe85fd13f60d8c43f89ba80ab1054242401791c21fa2007c7d9001e005c02a805d8046159a02ac7870d421a3c01187e90fe22c2443388aa802f0c0c01187f50e9623442b387e90c9a) (q (ReplayFast.packedGroup 6 0x151411e89090bee011439684b30c05032e2de85ab0ade0cdc42180ca8d3b193c32687e88313062434e47258f761c6c2cb471d837e123a38dc2a50af51c6614e87ba8e2b13643db47138e0e1c3615285968dff10dc37f84388e1719542a14709913e114a383c57b0f751bfe207846a8dfb168433a46fb8b5e15ac53846e38dc61e7a2c8c40f08aa10ca1c0c45f0701163e2c8858e8df317c43064029867e00a401081068def06f433685b90c01155628a8b748a67168429985310aaa185a379c5271436141426146e58cb619742e846a3895a02c22a1c28516290be62a1867a831b1a8c17c818d09f912a62a5867687ef115452a42958a8a152411e81dc849309ec32786490a9619ec33b824909520fdc29884368493002428a829504911aae22f843f0d5610e2247c515091d1b8e14e879c8ccf153c33346df8822231236bc0f108aa22920b0c16109091b5626484fc8da711540a546cb89061212364c4c709f91b1623080cf040e10e2361c6f30c011b061e2867c8d7f180c54546378c6e18bc15946bd848e1f1a35cc5650d711aee3e885810f991ae62f689a90c5e151a359c155111910b62c1842c8d5f06540c58080865f104c19742e3841e0b8a356c25704a6172a355c41306920cba234c4fd09f60fd423442d588c213ea163c45f07ea1402067c461019d07d616a82c703e90b5616a87f88d53118c43546358956138a24fc49f053102262e7867c810f021c04484e48b1b12d45ac44a1887222c410e448f8b0622da215c58d0b161a82210c0070022035421f8405886e117c1a944038b7619d2061c5bd0b561aa2013c56f066e149c574852f143618d428480270186109435f848f094218021cdc37303d20e6a065c4250856100c20280cb08421aa60da864a8d4b180c5aa46a18ad2293201cc03906311a760c980808cff0b9c3064679898e1442339c1b7067214aa188c39106120c42116c2e9148103b6076822c84c702f4095419784c618a20c6c18d032e0202335c5bb11cd155e2c385568ccf1934265869480af015c0f9442983c226521cec97516410e06208886a86bf103c1c0835f08520d741ce4511870e1442329c4ad0ab70e04207855a8b6f0cfc115c7050ba1080e362804e8347080c2e6822a82af03ac0ab414b8802068a01cc321029616dc30c8039047e05ea00dc01b076a017a2aac5e7061506762aa819c8a4b155429244a38aaa128a11cc555047100e62aa803882cf15540b3417b8aaa05ea328c5551249192e2aa887a828715540a146398aaa29aa132c55504c918ce2aa8872807f155401f43298aaa0ca2315c555103d09762aa825c8c431554554461b8aaa29da30ac55514e5184e2aa8a6c8c2315544e1460d8aaa229a2e0c5550b81129e2aa84a6874315541d0460b8aaa1aca303c5550d75180e2aa86f88c03155438945fb8aaa1b022fac5550dad17a62aa86d280f3155403c45db8aaa1af22e8c5550e19172e2aa860a8b8715543b545b18aaa24822cfc5550d85166e1f785008b3312b440087b68b2f0a7c3db458580260054005842688ff11fc3244483890619222bec581111115ee14e87da8af3115c200439d87ea117c262835f073a08741c74577839e25d22bac40f1471159e1f784f685f70fec17d455d839e0e521b1c363059623ca2adc35f0851026e27d809b09ed156627b83f50b9e188c462863f0d21155e1fa862c8aab1f0c14e87e2894716bc251404180822d4202ec3a300b90be635182f889ff160427f455388c6205226ec4dd0d55066e26e819a88d71374235455189ba1ab227cc4dd0d5d0f4e26e83d287af13741eb44d789ba135a26dc4dd09b502c627c80b089fb13f405844fb89f602c227bc4f70161140628080b0832b06540584197832e02c20c4c1890161062e0c580b0831b063405844c5898a02c222ac455016113d627a80b088bb1174058446588ca02c2279c4f301610fee1fd80b089db13b405843f587ea02c2266c4cd016113be27780b089d713ac05844cf899e02c2264c4c90161131e26380b08997132c05843ef87de02c22a7c6a1016106460c880b08327064c05844e989d202c2230c4610161153635280b08a971a7405845438d5202c222fc45f01610d162ed83448a7727a454c849914e90676552819c8a6f0f7424c84e68a4b25b42448499167e0992072c01100120392134c0e311a5098613482610101128e2b5866f0c5e149c29486750b6a1dac01584a31735148e2c085c30a26202c4ba8537082606fc103451d847e17da28cc515066110b61a38a33085a10da28bc2cb0c910e662e783988a230c24348450f86e60d021c9c457072513c628a88c689b30e241b282850c910c3e5918333150a0c3a0b8c2e902e20c6a26ac08301010496026894a813300441008099024912fe1b2829a8523103c1c0864883470a440d1421d85220872103c291040d10061488400887f0a4421f44af85221d52254c2911669127e1488ac289270a4436a448d8522239223ec2910eb511b614887de88cf0a443ab432b85220caa198c29106610e9614883a4865f0a44197444b8522112a183c291060d0bee14882fa84c70a44131445b852222ca040c291010110a622b8448884f1cdc14e873a883f0dcc1b281e9061d0be630282f90d2d04ce2a181328487233c121441b8ffa090a0d1c1a304851006465824287fb) (ReplayFast.packedGroup 6 0x13064b386e2896f262c37144b38c121b8a032c0650dc5018e03186e2840b081437144b1841e1792255c5cd0dc5123e10785e280d301a4371420184021b8a105c20f041501ae03586e2890f177c371447b8bc21b8a117c22f0dc511e62e386e288ef176437144758bae1b8a239c5dd0dc50b2616486e28393072437141bb83761b8a0e9c1d30dc5088e11186e284d709ac37141c7838e1b8a16dc2db0dc507060e086e288e3146c4c641ff83fe1b8a114c2290dc51196330870e85bb036c16e85f90d8a0a62024c817009219da222c65f092219bc338858b094a1a92212c4c70479089e11386e2881b2bc4272440b8bf61c5a204c2dd0dc5101e5a186e280af06cc02b43e5898a13ea1d3c359127d09b613686e286bb0d741d341d583aa1b8a1dac5c5075717542c24239834e196429282390c560c820d3c659157a0bb40d3439f87be0f9c22886390d150a5e14b86e287132784371412f8caa029a05ac40f08260cbc1b083ab091d02162e986e2803705e40838135025e138c273808500360ed423d80b4846f187c11b861686ef16045bd436981660a3219ccaed0dc5070e0e186e2864b0054005801306590c761c483308397072c37142f7904e185a16cc4b716c10a560b786a283bb119422f81dc847b0fd42a784f684771f342b787c0842f0d640c0895b130201120eec7c7034300143b9419d860e1a520bac5c5159503ae3798618816b1b3c300408b85b21b8a022c35915e6111420380eb0c19008e2828023008a1bd42b7832104ae022c0da82170ece0dda045c0ad0082239c33585a1011602d42a684228117008c0458929015902d633b8422815b008c2b78505008a1bd402087bd01161f44190825706ee06d4473866b0b421f54055c54d0ced022e28280450dea15bc12c85b311ce1d9c30f81b507ce0dda011c02313920c82043c0ab0f6d008e0208321063609645d3808710aa008c42c88bf05d6215c401854d156a1f22011c2e500821a742a786950d26131c2fe8b1d12b2083c42b8023053a1f22043c2e504b201041b382a3011619342658087014f115444b408b84b2022c052c9330fad022e0208367117e02a4151808b012b02d43f8408b88aa103c04a854d0115025620784550a3e2314045c7f50caa22940738a6f0201021e3338850808f16ac2de8602808b15bc3394041810e220c0ba8253010e05fc2b7804706720cd41918b850a0a01140458b3f02aa053c2728369134e151402088e70b56180c396851c808306d410a81dd008204ac37680a5014e163c30140458ade141404e80450129022e282856f0086011c191817504a6095c2e586ef01160cd4056860c811714142b7804302ea095c12985fb0e4e021c0bf8047134e1bd42a383690116139434284c082eb24f404340ab85421dca04ac3690a89021e2b7808704a614141924087808e0cd419b83230a0a15bc02180870a8a151c1b480ab0dda0254273809d02ea12ac38f8607015b16ac05688e682eb16ec49180ad836a0772055c56f008e1414043854506d60da42a3819d06720cd419b8323008605d411d86f1015a18ec0d086b5015608f204ec09d09cd02b614a840d015a08f658682f6847715bc2828043008e0c8c19b8335033a021c2a2836902ea151c11e863b052a180c2d5859311ce08444fa82f682eb1b6411d86030cb6198425584e709c205d43158b0a852b11dc23984e0847b06840ee423b88f211d427041878962293a043c047033a0cdc043808b030a0bda045c047170a0c6c022c56f030e0e7c282804304761bbc04580450d0a1a0c27184e508e60da431d89a703420a52045c56f0a0a12cc04584e309ca11d423983690c7606844d3423b8e5e18442fb4187959a0f9404ec47109c9022e0aa808b09c902560ba81870bd1021e5c2856f008e0c8c19a809d066e1414021823b0b562e142b785050086011c1918337066a027411d85f1033a239c0da80870db212ac04a8175047a138a04acacd008617c42fd85cb0e4e1bbc26084e101170da414a408780861bb4390831d098217a40438257030e0f940458094863b05d414a836909ca08f60aa831a8477180c303823b0e5a1c7c12b85f70956288c306409d841e147c2dd88bf04be0274352419d808e0c8c282856f06b2258411e85bb11ce06740da86ef052908f62b786f50a0a0d642a2823d12c2011c19c8335066e0c8c021831d04ae0ddc0cf88e70b56181c30089810e3e18ac31a437786b2151411e8043052a0104378840900f2110c0a98af2863b15bc37a850506b2151411e8961008e0ce419a83370646010c5c2823b0b56239c0da80410812163c05584428477180c30386010e5a1c7c31585f709560c745668638808f14142b780430a56149c0db81b5042e16ac2de8047047605fc0c283770c061ad4205842505ee0d644b04425890e109217bc8ff0eea2e245c182f717010dde0c38175008617a4192c319047e2e8a11dc5050ade149c295821b842e0c82061c23b03b9011e2dd85a10ade2e142828325064620a4416852b06ee085c3de804709be2a844d7831d12660bac3fd40478f7a16ec41685a10186011c3c640c38ade2b342d5850500862e140bf84e709c6030c1928323064e269c295823d042e0c740aa86850089030e2de85ab0a0a15bc021872906d214ac0db821b026204d423d80a301851ca62828043134e))))) (q (q (q (ReplayFast.packedGroup 6 0xe2e22b8898808b2d2402242938a0a0a4a08fc287023d068e0dd81a284070c8c2db40218042080a198c413084109c632c8688835b09c40d640998512026207fc5810aed018e13580fe801f018c007401784e2005a11dc23b03cd07be13e81ee841f02141074325902e0c460038094860f12ac204847b119906260c4822485f7179c4cc80a4856b1adc35642b3898e029213bc39f0ce103ce32a80f3099a1132125c0a9000a2e92124c54b0149091e14187b68487072c1418201085101e62ed80790e021ccc01480ea847b102433e421f844a1864169894e8423001c433809483fb12ac33e41fb882a113a0fbc54f0149074e141830c80bb0e0422f834707ea15fc5ad890b064a0174321891c833b2a94338866f0b72148410f84a6832b132c052418d8c8e074a0bac433148a074a0b1cad3044905762b686eb0a5e273c30a4147828e089209ec39104960d0209bc40b07d9047e078840f090611fc05d842f082d042632c8a3081ef0e2c1e840ef8a1a2d4a072c7d515ee1ee2055c7ed0ade1f82003c0ab053e001a055c0070a9a24643db408f8cca11bc0fb868b095a240c08682b30c6e0ad413b852703f61852003c1090f6e001c08f4013848e02a2003c1090f76004c05280e5174e02ac2a6867708ea168422f841113fe1b6c0848007011e04dc175866513aa0c642568485021a0ad4159821113261f32003c0ab0a9a27fc07780e5000e03dc09e830c800f118420883a3016e001c2648902827b03945d3854d015603bc22f83610cee0b9418d816f02ee089446c837303d20d0431186d5062103de07780e508be0d84322841e800f11844df80f7000e101209bc0ad02ee089446c87b8815b1f0405687cc81cb153405589ff02120ea45d380fd023e104433b867b0dbe243c4588a3708ea0fd4163849309ee05bc09e84c909020b8c072819900fa082c16282e506361eea08fc10902b903be05584c5082a195408f8ba501de1174226411f8212047c0b180ab098a1054242854d09f604dc33d411f81fa02ac2628415090a04242a686770cf611d4171811f02c613ec04d819882c711540aec6bd0f7504b614e852a82132e9c2a68833044a2ad400980a507b215ea07dc15b0212164407d40ab825a16142ea80aa80f717fc0fe40558a0e16ac294404988c2084a009c54d00262a8448c8049098e05d2024c0130a9a063417d815c80272a84024812d0a9a1754009880f098e156411e809b102201544064013802601ec2ea85cf0b42012409681630b0a153436f80a9000a158c4498ba482c704b4212858480f717542e78049025a153459684c70ab208f404d884f1072015603d816280271754096854d0a22131c00a800b00260cc41968242809304b402484c707562a82024c54d00920fec1fa807b00aa118444980a902c715344ff85110cee16842b187ec82bb1a5c311867680f7193c0ce40558a9a144402483f505460fbc096858500aa01241f7812d0b0a15344ff84f30a5a11a425489030822188c34b8163055619ec419815c809304b42a680490d2a1a5c31f860500f602040ca815912b212142c241958a9a13f203dc54d09fa01ec024854d0d2a1a5c302864f0c7e04b429681890d5e27fc4ac885f0b0a121429582ab02bb0b3421081228093153428886690c1e057403e855709fa06540c485cd1022171c02483070491173620e85cd0e3221f22abc15d0a9a155c0028ba5032a13f22abcaa102ba01f42a68511025a175423a85850d92062412483010fce0c1e33d82b91205092643e80a90cf6117c208824905c50576096854d060e02a433d84a908c213f42ea815d033204dc4818584860f15341838005174a042c27e4307860e1f6a096c54d0259072613081c9045114ce4a2809483871f6c3f380250fe103860708224818f124454785bb0806031c33784a5036e18bc2db852681970d1c1c081c2804f032c01343f38cf202920c8c19104490f3e21c80d781ae08920c1c183152a041a05ac3f306de07a41658365079e245405a447191b20892221c359073d0ce619c8224835b161c0d643c5866626ac29943b784fe2c5216bc2d705f102860508106876314a429381b7036a1ac20f7c4110789068e0d181ef08e10ebe1db84a68073159412c803882a7054c221439f875e129c1d88b24844317b4530818104420bb430e862f073d0896112878481c7162c12080d581aa038c2134393881e0e4a028c11f08fa09840288080844f09ac2ab415382a61afa0e1c1c3044d03a607480bf020101d61f7807487370d941cd45d38c362b1c37245cd860214aa2e3c4750ced164e3be80051069147628e80c30a8d163e1a4845f086114ae3ed87e7000a1dd20a6c41102990f16164826901320cba0e9c52b0532074c1974377878a10c216ec2dd0dc5083e1bb86e282db083c0b6458b91ba1b8a0cbc1970dc515f659d86e281db03b437141a383461b8a0ebc1d70dc509a613486e28a8b15f4371409981321b8a130c2610dc50f361e686e280a3014437143d587aa1b8a120c2410dc50f461e886e2829b0534371447188e21b8a07fc0ff0dc504ee09d86e28a571c4437140dd841e0372007c00f0dc514965b286e280e701cc37144ff89fe1b8a030c0610dc5146e57d86e287e30fc437144e396261b8a016c02d0dc506c60d886e289c3263c371400d841e003226fc6a70dc5) (ReplayFast.packedGroup 6 0x24144e3860d09961edc1d681fd0b0a104445884190b1e136439b4059819e154c39b831904a201641b683d480db001c3e887b913aa26dc32940558026011c02a8ba5030a1f34036821196021ee2036c6db06ce195c18a806d00b61b6c0c28457129a295405e83330202039c1c985610a0a22d410d852680db1d140c286db0cae0c543e484b509ca2c143db828300b601b4169867d0cf613241da811d120612a415f406d928a0e0a02dc3bf0a360d0c33d405591be011e211805b008e0154009806d01c20b7c33d810b0403191c0d2c413093d042e21b8433006213d40a3406d85be221c5d2867d05be004c36d8657062a01b4208867b076a1322036c0e1086e10cc018810b028d0156023805b084601540a58883081201b40fe857d0b0901b600983a3082228ec23083d917490156023842300261b6c32b8315059a09f40a5826903de15f402a81a50cf6132433e82dd066212ac5d2842704de16140bb820113460c7c128822900da01f414e8312840b12ac2c241a58846011c0a58475135d052e441821080ab09f41668abb057a1384102847d0b09011e17284230026011c16f829d16d20b0455d404785ca016c2118013053a1f845b487ed0e921f7433182cd04fa2aec0bb810d01b6281c190809504ae001c53d8047036608541318298808f0bbc17685e9008e1b6c2b780550a5e0cd431c40db8752162a02dc29d0846052c06d80130fda1b6c2b0850500860d9c59f81a505ca0bb45b48abb0fba198c166810d030a0c841608a7b080202f406a81070256138402d8650880309f42c5829904ae06cc2f4804711cd0b0613e80e102322b7414c41a5910e2ea20a5c0db00260a745d483670db6195c18a8185007a221c1728b691576052c16680e30fd212d42728b050cf619f426483b50c1e0e0c08e417584fe0b0206dc0130122001c04a845f01b60b7c07083b3116210cc522855f0c7e069206dc007012a036c4a2829d02ee198a06dc6db000e02542b5845f053a10240ba867d01b603540a685a1174a10c44e383330a4e141407187d8870724f4441858d04a60bbc09b414b88ae052a1a1c4750991069622f840108720874355867d053216540d2834307060c5a1d9c0e105b605d21d4c4e101a90e16018814686ff22d447385bd00510d460ef8298851b04640a04245853e1fd20b6c19507da11fa0a9c15315e5029e0ca83ed014d05a61d584d082c30dfc1c2890e815f05a40b0400980120a32006c41108de0e8c36d86570f8200343e6823b14761edc141816d008202bc2818025048905b600384610fa205b43b9867d140e0b4a122c2a108d50886169867c804b1ef43a2845508b21dcc0c2888705ca0bbc176830d01ce04040fc80bd0bd210dc0238a62801b003416583a306ce00943e8822106a1009600682cb004a02a4110c41101b31edc057c365089d003623787bd0e8a1b6c05787c10ad200342f682590c3a18641f383b30b4e18e418c400d815e1f0428f87bd0e8a1af43db86bb05421dcc110800d03a20362057c51f075213743e889f91152001c35e84110d520d1c4798773123618f432285151492221c1d2847d0f6e0b9405782c50536091410544dd8db6195c18a860f004a02a41c084c9128611c206cc51f069e150448d89f901be03645038772801b1b6c2b4846f074a11f4006890305a612b426e8095000e24f459f817f160a094c12b86f902cd13762f6825913a60eec346861d0c3219841d9863887ff101c1ff80b50f6d0ffe3ea86db0396138c03988cd08221ef43a28657062a0ffc04a84ff010a083c1358061069e14e42aa87c105460cac23e850309ba179c3138625098e13ac24244dd8db61f5432c86a10d0e16643e443ff8cb210442f689a905de0bb4343817b095a137210fc7bd0e8a00e412c8a07043e1f52110c6db000a02a438e87c10ad206fc0f0892d0a2a147c3de87450a7a14e41998b190b4211bc208870b0f920de41ac804b03e6094411089f912021f52008c2410012004418e836503c20a1400280a90db6112c45f83ff081e1f541e587c90bce01fc04a8007083e12d44ae444b8012004418e86488717103c22a83ed032a0e2c22540358062051401a86c106a5137608e848484f3035c13c44db81be0cba269c0d301be1ce2268c30108b904ce18080a502660af204cc2cf0402026408e82c2814b0c040524377881e0ddc2ba44a985fe12a2267c5e7095a11fa266c5e708b912362f3844c882b1234548419788f2065a1d3c41508b90b8e2f383a7061108961fa82c70b0e13dc0af82b3091a254c10e4127824e0b8a0ccc127033101b6093806c8247049c091413f827e08920a2c145044905060a0822485b70b6c11244cb95b608920c9c19304490196032822480d301a411240df81be08920c7c18f04490b4e169822485bf0b7c11240d381a60892068c0d1044901ae0358224823b047411241398272089208bc1170449045608a82248237046c112411982320892264c6810aa1131e34084dc87af1a041eb44a98d02136a157c681055d029634c80a488ff1a4405244698d2a029222ec6930149113634b80a4885f133c052438d871a0292214c4d301490c0e18180a4860b0c14052442589a20292210c68f0149105630280a4881717f4052430986120292180c3010149101634d80a4870f0e1c05243ed8c9a02921d5c64f0149)) (q (ReplayFast.packedGroup 6 0x13da0c8c45f094105b6252837482bf102433d40af858e0fd40af81990566025c0c5840b0b0a087423b83c8813706541c5840f08aa159c0b68585015e13ec04d819882db102c0b6418b832e09b42c2417d87de16120b9c4770b0905760a380df02ad056616f867a82af043408c873680cf01b402c8067028d04fe17284cc82470c0c1d34121860212da08ac4fb0316048a048c0910f9904361448098800701ac0a340018002000c06640db85ca11a2055c185110e21dc53e8321046a0ba42d685bf04ae1832047c1ef0cde16840e0843e80db0c14036405986060162036c2cf022a0afa033c0650101016e25e84bb08a217ec2dc80670ded011e16480da8033016c13d8a05000a02a402d827f0502109c06a875f06922bac13d80ab00b609fc00280a901aa0a042138aeb04f61fb402d827b000a02a413f8281084e01b406a8aeb0ebe0d240908019008e081c0188333011e09343fa408f821a0c6c19082eb04a21fd40fb887701ea168416d822e808f1fb43fa88770b5e1fc200cc65700da001405480fd00b609fc140842701aa1d7c1a683490666191c51b8aeb003209ec3208669008e0924202846b107604fc204867d095602542c28425090a227c2298357011e2b6441c413f95fa0252047c4090cfa168425580950a4e14bc50d87670b0a14240dc846f0dce1b4430583e1046e1bcc30b406d80b609ec03687f5011e048602d827d04f61f62086c16f02ee0b6c0a3408f80b60014054827f0502109c06a8aeb04f61fb402d828f0cbe016c047828104fe001405480d50ebe081c2138aeb069200c448f809504d621e4117408f80da016c140827f000a02a406a875f084e2bac1a4833304f61fd4154808f01561fca047c24d0fd901b602d828f0cf5016e09f805b084e0a1c3db405b83ce01b43e8808f0242016c33b84730f9a15ac2d0810d0f721d143de80050c82006433d84cb060e278c0bb8931138e0eec23782e505ce11a422e85cb095a0acc2f3870514ba2c1417b833f1435016e09f810d00da1f443dc805b12621edc143873700320b9c3a283bb02e217ec393808f138e09240bb80050152191c07e8a3701820d9c1a4859f15021d7a060c2090f8211ac1f1843b0819016e09f8315024204340478669000a02a407e84cb071215f433e8025095609242c281570e6e037c034805b028a05640cd80c10391055e32380b301720514242814100ca10a40cd413f850a1eda036c121021a1ee40478475027e10144e3806c827f023c2e38121821a1ee404781e7062a0014054864102421f44003818506360b9417587b7080a0a1c142867b08ba109c093830901be1d7c57583490159048608687b9011e001405486470c82183c12c8afd0f6e0c6444d8287050a0b9417584270492037c22e867715d616543df848e821b082418a80fd05060aaa074c35b127d023e0478ad50f6d039614582890e6d023e12387d5011e1d143de800501521ee417389e310ee197c33883bd01ca255c53e80df15d61d7c3e6833306922a943e0823b0c1a01341be40e5800a02a432387d503ce1ee432f8671146e21dc1de85a1011e0bac4f182e705ca00643a287bd0c8219140ee84550f821f24072817702f6124444d80e90fa2111413281f703ae11743e6830906521a82072c1e701521f543dc865f0f7a190413980df15d61d7c3e6833301ca06743e888b503ee042e184845c811f0014054864704e624c418d888701be05bc5758a370ebe1f340ee8333006208ec0a3813f049a0b3c08688f70f71016e06f814680b307fc15e40558fea009414f8816804b011c3ea80470026015411d87cd0e8a1f0402c80250b4211d41da800d0f720bac0474025800e1f0401287c9096a236c3dc82210db6001c3a287bd02fe05f42728b0500b60f6c020893d167e09440b38373174100960038087004a016c59b87b880b71b6c0038657062a016a012c7c10db6001c0bf8a7b081e01044418b3705ca1ee43db8283061a0a440788503063a009451b408784f22e9444382eb04421ee2036c4cb0cf901663e8805900da1ee45c584cb0cfa1b6c03687b913aa12b402c83150fa22e2c26589b70026195c255847b0b0a19ec20884850992042c08d80df0e2a1cda036c01300b21b6c18a87d104761f043e6865705a611c433e84c90b4201b409087c9010e118406b8191070a0f3a043c2591396157c36d807f0bde1d143de8ba510460f7c1f3808708a2036421e8638824311541bb406d80260b4c33e84710afa01b4208811d147613a448140878db6119412c807f10460c7c2f783df02e621b2036c57d0409016636d83150fa208ec3e087450f7a1f34009865700b201b42648087077e146c0fe857d0b42161423784111476118422a84e9174a1f24242817701d2250408680b70242295c06c8465120a090439b801902ba142429383350c1a11440ab40d985ca074c3db40878f72271c043406d8a4a1ee417589d5138e0c6c44184ad174a05bc16a405984b20c840bb808680ab011c02a80590db6001c3e8801308be1f342b5806d077e146c0fe857d0b421614208890f0666149c281850501b101b636d845f0abe01fc2f3836d10ce0b943db828306ca07ac0f4830d078e2a4c1e54059800e1f4402c8b8b0f71016600980070fa2117c03687bd0e8a1ee43e482eb13aa26dc1788465095a12ec25e8059174a) (q (ReplayFast.packedGroup 6 0x1d243f4866f0b6218c416c402b80560384440802b0cae15bc12683330dfd00ae05481d70b2500a62bc835c803716ec35e841d00360d9c3db80290a0a1584335866f0cea06dc32e865b09320452014c0570ee5006e3b981850f6e1f04011805680131b6c00080490122205c3dd801b01c216ec43b87f903ea09f40ba829903662d3c4738413070e002200dc8170b76042a005c00100922de40058015802a183c299818511dd005657e877280172de436d80910ad6012400085b3102e1de43dd800b01c221dc06e81f504fa0a640ba81b3039a0cbc03d400b90121d3c048856b0152125408840098232192415f82c30606167410540018002002404a8475080a19da004c70700020124048800902fe1b6c32b856b16f2006c14e81c708121dd4295857d000a006414c80bd01aa05340d18015015e002c014810710de19f41b385a103060084293401b8db62de42b5817f0d7a10743b987450f7a1edc1d5886f00a20efc19083bb06361ee412a82e505d2172c2f485fb0e0a1b3400d85a31436273c015833f07c6297417d861680a31af40bf886f0ee600643de8745083a15ac307857d00a21ee4441817106420eec11a85cb0bd217ec38286cd0e4e006c2c485a31436273c2c2833300560cfc48783670181006e300848b021e006c09880c500bd01461d583010242138425982bf0b0a120424180a502660bcc170805080131c1c024800101221b6c2b5800900ce0a74331852b00320772033c4cb049615f43b9867d0cf61edc00c81850b4212ac1d58077082202bc32485290a4e06cc199891b017a031c08081e1035e039c036829b0842240a004c09109960a9c35e857d01ae19f42d084ab006a0ccc2938505070e0a84004403592361d7c106843680530124151802907da1094384890280170e1c2254009899619f425585a10afa024415380d70016243420888b112360ccc29380af08c600d41a9811b0011002e06b80c900ce002c23340c9823a019c0a2806908d901b608b813904c208a202cc30f086d00a62358a3a801f01343064001933a1c1c5d38005015201240c28019012200a404a86db01ea07743a287bd0f6e015c2828561001e1ee44fa831b154a29f42e989e312b61b743778ac70c061834396808d0a3a0004083400f8032043416781bd060203240638121057e23340ab834d001d015e1d580f5000a02a41b9830903d20c5c1fc83410c86031c02b8b230f81015e1ab87bd0e8a061400c83670ade14dc092836100ae1ee418d8aa514fa278c33f405787560c040528447061900a6383804901222e9c00280a9030a006430785af0db6195c07a856b09f207743de88770f720b3c03681bd00b2098409f83ab02d2048409b83550f8200a40f4836d00ad04fe32b8b26826f0f8c52e84cf0c2d0456101852682170bd405440fb845e01a4077c17515660a62013c17f127a094c12b8027145e052c19d88a309ce055409b40cf870e042a064c30102c501ee057852880cf01ec03340c781a6037c213402984be08c429785290932141c1158028815f140c28283870c9101ee0c781bc80e30454048404980920a7c572804880cb11540ca838b01f613ea024c0910e0e072436d80650492001c33b80950b4201c4024807b140e2e9203dc007012a118412c856b128a05bc4d285008093092433b815f095611ec0248ba50b0a05dc159831b05ca11a41d587b68093092433b847b095614940244071800e0254124867b09960b7c12c87b707560c6409f807e80cb26740328ba701fa072404887070db605dc03d853303ee026c038841d015e0d9c22f821b0ac20b4406340af83ee16ec0bb801906c20c8443b825104a6095c498803d0cde16c4318815502a207ac2208023106d01c603d85bb01fa1d1444d825904a6095c04a81f7013624c4064866f0f9216c4318807080f703f403d80cf012a07dc04d80af053a05dc0778b91008d03be0bb8321126208d401e87dd0fd21f843ec856f10ee06642d0804d012629940ce40cf82ee247c19086310cba197c32d825504b61bec0b6831b06660c8c30182e5007a0fdc2f4804702aa05445a6407b81fa1edc49882e500f602540fb809b015e1f2404a83ab0f820b8c22e407b82ee0c84498823509222a943a287bd0b5e15ac2da86fb02f6170c49183a1005607f401786e90e660dc41b581b90c2e03bc26140658db6072420e809100ca08841128095040a07dc070845f058e0644067843911ae0624205863f03de01ec22e420583ee16ec43b82050ac215bc18487e102d21ffa112c0910ad60812110c0650db602440e4841d040a15ac2b080950476117c10d40658db61c1c5d380190122072420e81dd0f7a1edc03285a10b5e16a404a81f7044e06743e0823b0546029c3e4835905c60e7c0b4815d91761ee2032c7b710ee1ee418082cf037a0afc032819302b9086e1fa81f70612105421784f6840b16ec337865d08062a3c3b383af049907f637d83230945033e07084328093012415980cf120507be22f822483d70fcc1c3830906e60ff41e1807683bb0b6c070821883af15bc19b824c83a7092c38341c980261c1a0dec2cf00da01640404111822216ec4768a2f046206f4336833d036a197432541158ad60252067c461019e04520cec30907a1066e153852a8333197c0b6831b0cde0ba42d484910c1902be22f83f5015e) (ReplayFast.packedGroup 6 0x2e9436d801704d6008c007804b00320a743e487bd008207a40d587b9048200b4213804d059e00a408c82e5057d01363de800103561ee43a2801702ee24c444d81a701b20bbc31980e7011a0412025c70d0e3101060008659012214142b082b7071e0ccc45a85270b4216a42dc86270bce09c42a38687033e12ec36180c2801f0a74048835f0ac2141432a843b0b0e117c1fa836700022e9400b826b0f7600643de8041001e0004048890109222a940b685a10ba2189c38185e701d101063dc8059052a2752007c2cf00520b9425b800f06ae15240ed829b005a03c404c832c8053000432c801704e21a2c2f384ad016206240f28056801f117c54b838f098a0872001c0010e1a2e94011852d0db6005c04a826b000600a400782ab0fb6038c00c801103b9003e0008ba5083a005c3ed8019001e071c0ee801104d204ec4808041084d00a600b826b08aa00045d28659002e1edc1d9808f00231f6c5b48930800700043868ba50db6008c00b809504d600440018373053a07a40148361083e143c32285e704e20b9402f84bf01ce02dc15f82c5059e088c4b681f3009604a40814029802e0a741b9826b08aa07a40008659002e1eec3de81ab0f720904016804d0e6d000e5d2841d00060a74007c7c90122158400085050cb21eec3de87c106b21a842f8806704ed000e01480010546196422a8655114a1f1407384ad098a1a1c4af8ae10be20a7402f82e500022e9400b80910f761ef43e082ef001e0b3c25b858500d6000c26080c6801f1584282804302ee05b40828491001d017e000805b8f720bac3dd402981221584000850500860a8c32c816f09ea13bc3e2805f00e20a7417282ff05fa1f24138868b010217cc2f880830636202402d401180021c3436d8023012a1964014839b06ca07a4008806d06c2107c28786430c8a179c138868705ca12b414d80b709fa12140be406d88aa166c1f2858480230254011870d00021b6c01481e9002e0a745d28659012205bc3dd801100b20d843e4850f0bce0e44138868703120bb406c82ef0976226c0b6815b154a13540a1405785fa01b2008c45502de00a40f48017053a0dcc0008ba504d6196404887bb00b2015c008802d065a0136078841701b22802014c001174a005c1358659083a0a8c03c8029053a02442b080010a0a010c32c87c90f761ef43e08abd06b21a842f385f100ce0e7c4c285a10b7218a41ed837b009a016c022406782ee019a014c001002e115420786550b3603cc22484ad098a1a1c2c285e70052065a03cc001012215841518505002e09ac32c805700be01c417282ff05fa09c434580810bce12b41fd80970316104424282b9057606c2038c05f174a0a743e4816f0002024428280170f761ef43e083590dea1a840ed85e70be2019c0c4806d83fe093a033c001012215842828043063605b424883210c72024c447405f82de000414e805984221eea02bc01700021154207865501e6112425684ed098a1a1c2f38629032e05ca024c47901ed01062d081c0806b00ac2b980008057004c04a802b048a005c26f402b802e025440b87bb0812006e23a867c802f005c00d4027951a000200dc02b004e006a015c2a5003500a652a83c10ae9009e00080250af5008e0008025064a0254003824480432404000401b800200943924017800222fc04840058c920fb42354001800a165c0004009828e05040348156800b0a94000c707001200040248943000a012436d8017001200040bf8091012a006c010802700820dcc18480230b4216f42dd85ab0eda20b449e825104a6095c313888307b6139404e81550c19009e41e80f50ef9008604a801b000a012436d809100120004202802713ae0082013c095080a002400080cf05ca052a010c0410b261074010400580920024000894300921b6c04880170012000400280230b76108a011cac10845001604a858706ce101415380050152008c4eb8020804710142c383870612033c23f81ad02d602040148415027a058426b402182fe14142b088e706420c6c0db821504a6095c010849b0086149c33b833f066617542e28701006a176c05e814f025500862b0850502fe0c6c47381b5036e0854098813500861d9c0a780a305690016202817f000a125c3bd873d06360c8427382e504a20f6c067862d0ac21684013401b854e005e00480010092024436d8943012a005c46f801b0fa9005e02486db0d7a10740488009000205fc04a840511be1dcc3a2867b1136049c1298257055a052c17280cf008214142b080ad0f6e16c41d5814900de05540918081017e2c1400b85a10761002e3af81a5086d00263838b7901221b6c00480010092002c16f8021012a01c42d9824b01c20a740ba866300320a6441181b3039a07c40f683e311ce0cbc3f0838700b10086202815880171b6c0248b790122002400086bd083a002c04a80710b6609643b98745030a208c1f183e907c20c7c03f823f00f200bc0378021003a03ac13a804e80171af420e840508e219dc2d087730e8a1ef43dc818513c60c8418d825304ae1ab417280cf0ac20a4c011870506fe06d42cf80a10d6d0026000804901221b6c005809500122de44ce85bb003600ac1b3812d083a015c2b085bb0cd619bc33a81b70cba196c24c82030499015e184802900a323bc0c2888710ee0c841298257053a)))) (q (q (ReplayFast.packedGroup 6 0x1ee4129825705de003404c804d00e21bfc39b80bd013e00fc0804053821e042c158400f80161b6c5d2807d00ba1f042b48659083a00b401d8725157a1ef43a28a8f0cde16fc02987c906b2003c12b84510089014e005860f008201741518655081e04bc22a86d7146e1314213800100e500ee005860f008201743e085690546010c04b80f301fa09ac024833300aa014c19585030dae1f241bc8b9d007501f638686db0cd2195c263807d00c5004e36d86570caa103c074801280fb1c943de87450471018e005860f0082010c031809701fa09ac030805f020618941e9807d055d00b6386802d0db500ce13e80e1006605d41008299040e10da040ca51001501fe172848c80f7025400387f480e701cc06740798916126c306404b84ba002c11982350d71012602581bb00a5004e063800b0caa103c15180210dfe12bc02f8493002603c44008049090202ea03bc45f01c20282034c02b08be032c21c84db08610126322804900ed0196071802b018a10dc038832e802f038c07e80c70189002e005829d002d002e00b82a10016019400dc01b0151019614f801680670344146401b83421eea00bcae500162ddc295400b802e2ddc29680170015004e143840f002603c4400801b0175008602a80df0dfd004e1d280d3023e1bfa005c11100162194010838700d2079a005c021001600cc12480b700ca0d841248677070e02b4058807f00d2029404181e30566004c1d280b9120500ce1c3803300d302b4058807f006202bc04e807b011e1044513806880670e1c01980b501ee1f041f18571070e02b4058807f00f201cc040832f0e6e096406e869f016619dc082891b010500ce05180310146036401580830822246c06e8033035203941b440b5812a0216202808480f302c4056807880431edc0188021016a1edc16b8ba5000e03dc3f887db0032281c07082df053102de06c80d708be02dc03d8212816b02d401887b6816b1dd401087b7016a025407b82a5099205640bc89450fb5045607d823c822319a401040418082025207fc32f11620e94235811b084a121203cc0af020a01e2034c0ff06550146047858500d20142000c5190001043e19c800082170ffc000405d80ba0002083c243000104161e28000820725dc000407580ea0002065c0cb000103fe1db800081fb072c00040fb88e6000207bc3f1000103ce107800081df0a5c00040ed880e0002075c543000103a62aa800081c71c7400040dd8a2e000206cc36300010226044800081af0e0400040cf873a0002064c0ff0001031621680008187151400040c18a46000205fc4f1000102de1a28000816b0e6400040b186de0002057c41b000102b61658000814b0ee400040a3872a0002050cb07000102761f5800080c7018c00040999656000204bc4ff000101860308000812725d4000409193a2000200fc01f0001023e58c8000811b2a9c000408b91720002042c9ff0001000e00185c0810727040004081872e000203fc915000101ee2e4800080f314f40004073837e0002038c1d1000101b60ec800080d707140004069890e0002033c5310001017e1a5800080af14d40004055869e0002029c5390001014629f8000809b1504000404b8a2a0002024c5130001010e04280008083160400040358b9e0002018c1cf000100ae1a38000804b160c0004021802e002a00dc16507ad005e05a80008017198c00587f480270acc20886ca80172b943db80130016005c01080010aba006c36983608043000424e81cf0dfa106a00bc00103aa0e1c165836f122a0f3427180730b0a104451383b70655002e000800b01c2005c2ae859106c2006e000838705960dbc0e7841b0a7a0c2c1a58309071a12c200bc00101fa0b2c1b78915039e106c2d087db0bd60a44028400b81c20b6c00540138f6e000432c81cf10f2106a005c00105960dbc48a81cf01de006414c40038a3e00063898001004a002c555800280171b6c0058a0d0e1a1b6c0058809002602a400b8ba5003207743de400b8e1a000400d800b0cd2009438c400b8042006c01a870d0056024400585610a0a00c40008659174a010c55e896d0122000c00081850b7216a424485d113ea2cfc31086e1011a1634567400b8036002c01ac29d11bd002e00d829d000600c40008ba5030a024401e870d005606ac2d780950b7216a42d08657098e005c3dc83d10016179c13881870c72036407381f88037195c3868003002e000401a84cb0cf6006c26440358042198c00980a9002e00c400c81dd0f6d00c6386802b012216bc2d080130152005c3dd826701c20b6c0e380fa80431c34010802b8002009440b400b8002004c0548003002e012413583d10bce042456284ad0056038416d818d0016014c2c5803101d900ae3e4855b0f81004e20e80350056107400980410e320a7c020c0010c1e107457281c2806b000432c841d000602444cb8034805b195c15540038082000c009802d0f75010614f87b7005b0a7415280030335009e18887d48047116c08c8426800700040018091151a000401180250e0d008e0118026805305040a3811900d2109a013c001002e015404582f88047000c0138090801f25b444d839e80072de4011870d002e02541358ba50006117c00787db0002196400b87b7076605dc0478b690635003e04a80030b0e117c1fa80010e1a) (q (ReplayFast.packedGroup 5 0x7ec3e44009800e00a400487d50492004a004c77300161c4c004802902ee1ef43a283211262124411a802315f216942da817b0ba200bc03781550d8e007405e804f008a16443e44023804600a600480290faa03ec3b9802d00561f0407e80168057002c38981e702fe21bc2b287450f7a001c49a83e301da1ee41dd831b064208b417380790bea142c39182170819005e0158016805b001c04287d080531c4c004802581ea1dca00bc025009900263b9800b03ce043c3ea8017000e01a415180a7083a1f043e487bd0ad20d640148181073e05743898019000e043416781bd018e064c0044029802e008e3e8870d03ce082401d82aa802f1dcc3868713030a0824011810f0c1e13e400380170f82297425687b70756036c44340238fa208240218007008203f404b80610126012402a808f018e03fa00fc1c70056035c22f80cb01de035421a8050802703ec33b400d81c2001c00f804d00aa03fc0474007974a001c0068013004605dc29940238e1a001c0098ba5001a15ec3e88a070e49004e0068713000e02540098023022a108a011c00b0db615942f688f505da0bbc193811302f5004e005800d174a1c4c0bb87bd0e8a26dc52b87b901da1f540bd82ef11e9004616f80e1053219f41008057086d0036005800d000e2e9404a80130062008c01b801904b20384008829d05322da416f88f51362201a011c71b00271c3400d800b0db6001c04a85650bda00345d2841d0e4a26dc10f87b8801b1c340e9870d174a00340ee829d00321f6a006c00b0e1a043c3ea8659000e1f4400689a900b61edc08382cf018e00a42598188801b002c3868ba5021e1f5400387d10bda04243e4800d030a01643db810b004a004a006c70d00161b6c08787d50bda04243e4840f0cb2159434384b9095a1d3c3ed8655001a0a8c3e0845307c6039c30e81f90095003638680e309a62532003c70d001a001c096400f803200440ef803300d601b40c98022800f00b4003800d001e108a008c0e106a1003e00680c90c1e0104018800f174a00b420e801112da240454785a10b7e0134047846f053a00d40bb8931064200f417787dd04c900d63ee84a680231c345d2800f0032003414e80c303ba004406a858a805b00345d2802d0e2600640188423006a02fc06a829d05320b345b48882806b0b7c044402d974a00340078185007a1c3436d86570cd2131c031829d0fba08e2007c71b001b1c3400d8ba5001e1f5400387250e8a1ef40c28035005a183c0208053001a1f2425a84e5160a0f6c59f832104a2095c0b385e7012100365d286db00a600640c286570876023432a840f010e03ac4e3889b0296) (ReplayFast.packedGroup 4 0x3c03b8a8f01c2164420e829d0fc2002c2b487dd14861fa42218670800b003400a87810e2600140098007127a0964042877e802b1c4c0028013001a1cf43bd817f093a00543be895514fa0c8427388830cb6094c12b83dd0d66183200ac001000a00c400b85a11581004e0068001022a1e04002871312ae220c3bb82e5008d00360028713000e004c4a18095010a0032009c001022a0036002871301ea0032002c005174900362118000800b000438980190012038432b8afd012a019437f800700be0004070803100820324006858500ce104400288b080130004070871305b6086400c88ee80031c3400d87730e1a002c00a80130e26079c0048001000e05dc3db894507561f4402e81f712621f0404d82e50ad21f2422e846906b2179c2568080802b002c000800903ce1c4c00387d50492009c33b856504b2168404183190c320acc03f401380161c4c0f380090002107400387bd0e8a00e43e8805d151e0a8c3e080a70ad21f241ac839f0ce219d4318865d0b7e054a000c0010faa1c4c0048007010a00543e840018e2600943b9800b00121c4c104841d000e00640c2888715fa1ef43a287b7012a0c8405583ab04a6095c3dc80c10b6203e4547802f00de055424c853b003a02f403286c70dba033402786ff0042027c022808f0002))) (q (ReplayFast.packedGroup 2 0x4018829d0082032403a8585056611a4226808b0bce1684337862f0d421fa2006c8810001000e00081150846002c3898009000a001c000801f12620b942488177007a0c8415180a7053a011c3f087d902e222ec3ee8877094a184c3f4842b000500263898019000200442118713003200040088009000a) (q (ReplayFast.packedGroup 1 0x1c340e98ba50e2600240018007000a000414e8177128a01ea003c70d00160014004871302ee000c4a2809500ba001c0fb809b001a24c4172832104a2) (ReplayFast.packedGroup 0 0x182a70001000e46f80018db6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471839 : (runProg 6 (evenMask 217) (s2471839,get4 s2471839 0) p2471839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h27 h30 h44 h58 h59 h64 h84 h92 h110 h122 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2471839 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4055,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1054,(R u57 Z2067 57),Z2837⟩,⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1271 121),(R u101 Z2317 101),Z3211⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1592,(R Z2487 u110 110),Z3632⟩,⟨Z775,Z1846,(R u84 Z2686 84),Z3958⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4089,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1101 u30 30) u150 150),Z2126,Z2886⟩,⟨(R u1 Z389 1),(R u92 (R u84 Z1428 84) 92),Z2347,Z3298⟩,⟨Z644,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2548,Z3752⟩,⟨(R u1 Z825 1),(R u37 (R Z1888 u5 5) 37),Z2753,Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4118,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1163 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2938 121)⟩,⟨Z444,(R Z1497 u125 125),Z2406,Z3328⟩,⟨(R Z701 u110 110),Z1735,(R Z2593 u122 122),Z3901⟩,⟨Z895,(R u101 Z1932 101),Z2776,(R Z4022 u26 26)⟩⟩,⟨⟨⟨Z284,Z4157,Z284,Z284⟩,(R u84 Z1209 84),Z2262,(R u57 Z3116 57)⟩,⟨Z485,Z1546,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3425⟩,⟨(R u71 Z742 71),Z1813,Z2649,Z3925⟩,⟨(R u84 Z945 84),Z2025,Z2799,(R Z4038 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4065,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1067,(R u57 Z2080 57),Z2855⟩,⟨(R u7 Z338 7),(R u121 Z1279 121),Z2332,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z573,Z1598,(R u57 Z2497 57),Z3661⟩,⟨Z788,Z1853,Z2700,Z3964⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4095,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1123,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2909⟩,⟨(R u1 Z398 1),(R u92 (R u84 Z1435 84) 92),Z2353,Z3306⟩,⟨Z665,(R u37 (R u1 Z1678 1) 37),(R (R Z2563 u58 58) u178 178),Z3816⟩,⟨(R u65 Z845 65),(R u101 Z1901 101),Z2758,Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4129,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1171 71),Z2217,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z455,Z1531,Z2412,Z3359⟩,⟨Z705,Z1753,(R (R Z2618 u59 59) u179 179),(R Z3905 u27 27)⟩,⟨(R u84 Z902 84),(R Z1957 u110 110),Z2784,(R Z4026 u26 26)⟩⟩,⟨⟨Z290,(R u84 Z1220 84),Z2273,Z3158⟩,⟨Z497,Z1556,Z2467,Z3491⟩,⟨(R u71 Z749 71),Z1819,Z2655,Z3930⟩,⟨(R u84 Z952 84),Z2031,Z2807,(R Z4042 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4070,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1077,(R u121 Z2096 121),Z2863⟩,⟨(R u7 Z342 7),(R u92 Z1316 92),Z2339,(R Z3258 u125 125)⟩,⟨(R Z621 u5 5),Z1603,(R u121 Z2516 121),Z3668⟩,⟨Z797,Z1867,(R u37 Z2714 37),Z3972⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4101,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R (R Z2164 u110 110) u122 122),(R u57 Z2924 57)⟩,⟨(R u65 Z418 65),(R (R Z1469 u30 30) u157 157),Z2385,Z3317⟩,⟨(R (R Z676 u30 30) u142 142),(R u101 (R u65 Z1704 65) 101),Z2573,Z3823⟩,⟨Z859,(R u37 Z1907 37),Z2765,Z4013⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4136,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1182,Z2221,(R u121 Z3039 121)⟩,⟨Z472,Z1535,Z2420,Z3382⟩,⟨(R u7 Z722 7),Z1760,Z2641,Z3910⟩,⟨(R u84 Z906 84),(R u37 (R u7 Z1974 7) 37),Z2791,(R Z4030 u26 26)⟩⟩,⟨⟨(R u7 Z306 7),(R u84 Z1227 84),(R u37 Z2278 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z535,Z1568,Z2478,Z3505⟩,⟨Z761,Z1831,Z2664,Z3938⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2052,Z2817,(R Z4046 u27 27)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4083,Z35,Z35⟩,Z1092,(R u121 Z2109 121),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u71 Z368 71),(R Z1339 u122 122),Z2343,(R Z3263 u125 125)⟩,⟨Z631,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z2529 121),Z3704⟩,⟨Z805,(R u37 Z1879 37),(R u101 Z2736 101),Z3978⟩⟩,⟨⟨⟨Z87,Z4108,Z87,Z87⟩,(R u7 Z1143 7),(R (R Z2169 u110 110) u122 122),(R u57 Z2928 57)⟩,⟨(R u65 Z430 65),Z1476,Z2392,Z3322⟩,⟨Z683,Z1728,(R Z2589 u122 122),Z3866⟩,⟨(R (R Z885 u20 20) u26 26),(R u37 Z1911 37),Z2770,(R Z4018 u26 26)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4146,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1197,Z2253,(R u57 Z3106 57)⟩,⟨Z481,Z1541,Z2432,Z3388⟩,⟨(R u71 Z733 71),Z1773,Z2645,Z3919⟩,⟨Z910,(R u101 (R u71 Z2000 71) 101),Z2795,(R Z4034 u27 27)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1256 u26 26) u27 27),(R u37 Z2290 37),(R (R Z3206 u122 122) u125 125)⟩,⟨Z543,Z1588,(R Z2483 u110 110),Z3560⟩,⟨Z771,(R (R Z1842 u44 44) u164 164),Z2679,Z3945⟩,⟨Z1030,Z2056,Z2832,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4057,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1056,(R u57 Z2070 57),Z2839⟩,⟨Z334,(R u121 Z1274 121),(R u101 Z2320 101),Z3226⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1594,Z2488,Z3633⟩,⟨Z776,Z1847,(R u84 Z2689 84),Z3961⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4090,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1107,Z2135,Z2888⟩,⟨(R u1 Z392 1),(R u92 (R u84 Z1429 84) 92),Z2348,Z3299⟩,⟨(R Z646 u69 69),(R u37 (R u1 Z1666 1) 37),Z2557,Z3754⟩,⟨(R Z833 u145 145),(R u101 Z1891 101),Z2754,Z4002⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4120,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1165 71),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨Z447,(R Z1498 u125 125),Z2408,Z3351⟩,⟨(R Z702 u110 110),Z1749,Z2594,Z3902⟩,⟨Z897,(R u101 Z1934 101),Z2780,(R Z4023 u26 26)⟩⟩,⟨⟨⟨Z285,Z4163,Z285,Z285⟩,Z1212,Z2264,(R u57 Z3117 57)⟩,⟨Z486,Z1547,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3427⟩,⟨(R u71 Z745 71),Z1814,Z2650,Z3926⟩,⟨(R u84 Z947 84),Z2028,Z2802,(R Z4039 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4066,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1072 u69 69),(R u57 Z2083 57),Z2856⟩,⟨(R u7 Z339 7),(R u121 Z1280 121),Z2333,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u92 Z591 92),Z1600,(R u57 Z2499 57),Z3663⟩,⟨Z791,Z1855,(R u37 Z2703 37),Z3965⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4096,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1124,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2910⟩,⟨(R u1 Z401 1),(R u92 Z1443 92),Z2354,Z3313⟩,⟨(R (R Z673 u30 30) u142 142),(R u101 (R u65 Z1692 65) 101),(R (R Z2565 u58 58) u178 178),Z3818⟩,⟨(R u65 Z849 65),(R u101 (R Z1904 u69 69) 101),Z2760,Z4009⟩⟩,⟨⟨⟨Z141,Z4130,Z141,Z141⟩,(R u71 Z1172 71),Z2218,(R u121 Z3036 121)⟩,⟨Z458,Z1532,Z2414,Z3372⟩,⟨(R u7 Z713 7),Z1755,Z2621,(R Z3906 u27 27)⟩,⟨(R u84 Z903 84),(R u37 (R u7 Z1962 7) 37),Z2786,(R Z4027 u26 26)⟩⟩,⟨⟨Z293,(R u84 Z1221 84),Z2274,Z3166⟩,⟨Z500,Z1557,Z2469,Z3495⟩,⟨(R u71 Z751 71),Z1822,Z2658,Z3932⟩,⟨Z958,Z2033,Z2808,(R Z4043 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4073,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1080,(R u121 Z2100 121),Z2869⟩,⟨(R u7 Z344 7),(R u92 Z1317 92),Z2340,(R Z3259 u125 125)⟩,⟨(R Z625 u5 5),Z1604,(R u121 Z2519 121),Z3670⟩,⟨Z799,Z1869,(R Z2722 u181 181),Z3973⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4102,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1135 7),(R (R Z2166 u110 110) u122 122),(R u57 Z2925 57)⟩,⟨(R u65 Z421 65),(R (R Z1470 u30 30) u157 157),Z2386,Z3318⟩,⟨(R (R Z677 u30 30) u142 142),Z1712,Z2579,Z3824⟩,⟨Z864,(R u37 Z1908 37),Z2766,Z4015⟩⟩,⟨⟨⟨Z180,Z4141,Z180,Z180⟩,Z1184,Z2222,(R u121 Z3040 121)⟩,⟨Z473,Z1536,Z2424,Z3384⟩,⟨(R u7 Z723 7),Z1761,Z2642,Z3911⟩,⟨Z907,(R u101 (R u71 Z1988 71) 101),Z2792,(R Z4031 u26 26)⟩⟩,⟨⟨(R u7 Z311 7),Z1235,(R u37 Z2281 37),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z538,(R Z1579 u27 27),Z2479,Z3506⟩,⟨Z764,Z1834,Z2674,(R Z3942 u26 26)⟩,⟨(R u84 Z1019 84),Z2053,Z2824,(R Z4047 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4084,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1095,Z2112,(R (R Z2883 u64 64) u184 184)⟩,⟨(R u71 Z369 71),Z1393,Z2344,Z3292⟩,⟨Z632,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2532 121),Z3742⟩,⟨Z809,(R u37 Z1880 37),(R u101 Z2742 101),Z3979⟩⟩,⟨⟨⟨Z88,Z4110,Z88,Z88⟩,(R u7 Z1146 7),Z2170,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z436,Z1487,Z2394,Z3324⟩,⟨Z689,Z1729,Z2590,Z3868⟩,⟨(R u84 Z891 84),(R u37 Z1912 37),Z2771,(R Z4019 u26 26)⟩⟩,⟨⟨⟨Z264,Z4147,Z264,Z264⟩,Z1202,Z2254,(R u57 Z3110 57)⟩,⟨Z482,Z1543,Z2433,Z3390⟩,⟨(R u71 Z736 71),Z1787,Z2646,Z3920⟩,⟨Z917,Z2011,Z2796,(R Z4035 u27 27)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1265 121),(R u37 Z2291 37),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z544,Z1589,(R Z2484 u110 110),Z3608⟩,⟨Z772,(R (R Z1843 u44 44) u164 164),(R u84 Z2680 84),Z3946⟩,⟨Z1032,Z2057,Z2833,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4058,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1058,(R u57 Z2074 57),Z2841⟩,⟨(R u7 Z335 7),(R u121 Z1276 121),(R (R Z2325 u110 110) u125 125),Z3231⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1595,(R u57 Z2490 57),Z3635⟩,⟨Z777,Z1849,(R u84 Z2691 84),(R Z3962 u26 26)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4091,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1108,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2907⟩,⟨(R u1 Z395 1),(R u92 (R u84 Z1431 84) 92),Z2349,Z3304⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1672 1) 37),Z2560,Z3756⟩,⟨(R u65 Z840 65),(R u101 Z1898 101),Z2755,Z4003⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4124,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1167 71),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨Z451,(R Z1499 u125 125),Z2409,Z3352⟩,⟨(R Z703 u110 110),Z1750,(R (R Z2615 u59 59) u179 179),(R Z3903 u26 26)⟩,⟨Z899,(R u101 Z1937 101),Z2781,(R Z4024 u26 26)⟩⟩,⟨⟨⟨Z287,Z4165,Z287,Z287⟩,(R u84 Z1215 84),Z2267,(R u57 Z3118 57)⟩,⟨Z487,Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3443⟩,⟨(R u71 Z746 71),Z1817,Z2652,Z3927⟩,⟨(R u84 Z948 84),Z2029,Z2803,(R Z4040 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4067,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1075 u69 69),Z2086,Z2858⟩,⟨(R u7 Z340 7),Z1282,Z2335,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z599,Z1601,(R u57 Z2503 57),Z3665⟩,⟨Z794,Z1858,(R u37 Z2706 37),Z3966⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4099,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1126,Z2145,Z2911⟩,⟨(R u1 Z402 1),Z1447,Z2382,Z3315⟩,⟨(R Z674 u142 142),(R u101 (R u65 Z1698 65) 101),(R (R Z2566 u58 58) u178 178),Z3820⟩,⟨(R u65 Z853 65),Z1905,Z2762,Z4010⟩⟩,⟨⟨⟨Z159,Z4131,Z159,Z159⟩,(R u71 Z1175 71),Z2219,(R u121 Z3037 121)⟩,⟨(R Z465 u26 26),Z1533,Z2415,Z3373⟩,⟨(R u7 Z716 7),Z1756,Z2632,Z3908⟩,⟨(R u84 Z904 84),(R u37 (R u7 Z1971 7) 37),Z2788,(R Z4028 u26 26)⟩⟩,⟨⟨(R Z295 u69 69),Z1224,Z2275,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z519 u27 27),Z1562,Z2470,Z3500⟩,⟨Z754,Z1825,Z2659,Z3935⟩,⟨(R u92 (R u84 Z998 84) 92),Z2034,Z2811,(R Z4044 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4075,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1088,(R u121 Z2102 121),Z2875⟩,⟨(R Z360 u136 136),(R u92 Z1326 92),Z2341,(R Z3260 u125 125)⟩,⟨Z628,Z1606,(R u121 Z2523 121),Z3690⟩,⟨Z802,(R u37 Z1873 37),(R u101 Z2729 101),Z3974⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4105,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1137 7),(R Z2167 u122 122),(R u57 Z2926 57)⟩,⟨(R u65 Z422 65),(R (R Z1471 u30 30) u157 157),Z2388,Z3319⟩,⟨(R (R Z678 u30 30) u142 142),Z1724,Z2586,Z3825⟩,⟨Z871,(R u37 Z1909 37),Z2767,Z4016⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4143,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1191,Z2250,(R u121 Z3041 121)⟩,⟨Z476,Z1538,Z2427,Z3385⟩,⟨(R u7 Z725 7),Z1763,Z2643,Z3912⟩,⟨Z908,(R u101 (R u71 Z1997 71) 101),Z2793,(R Z4032 u26 26)⟩⟩,⟨⟨(R u7 Z315 7),(R u57 Z1253 57),(R u37 Z2284 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z540,Z1581,Z2480,Z3545⟩,⟨Z768,Z1837,Z2676,(R Z3943 u27 27)⟩,⟨Z1023,Z2054,Z2829,(R Z4048 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4087,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1098 u30 30) u150 150),Z2117,(R (R Z2884 u64 64) u184 184)⟩,⟨Z386,(R u92 (R u84 Z1422 84) 92),Z2345,Z3293⟩,⟨Z635,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2537,Z3743⟩,⟨Z811,(R u37 Z1882 37),(R u101 Z2745 101),(R Z3999 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4112,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1148 7),Z2188,(R u121 Z2936 121)⟩,⟨Z440,(R Z1495 u125 125),Z2401,Z3325⟩,⟨Z690,Z1732,(R Z2591 u122 122),Z3895⟩,⟨(R u84 Z892 84),(R u37 Z1913 37),Z2772,(R Z4020 u26 26)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4151,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1203 u20 20),Z2256,(R u57 Z3111 57)⟩,⟨Z483,Z1544,Z2435,Z3415⟩,⟨(R u71 Z739 71),Z1788,Z2647,Z3923⟩,⟨(R (R Z938 u20 20) u27 27),Z2022,Z2797,(R Z4036 u27 27)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1268 121),(R Z2299 u173 173),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z546,Z1590,(R Z2485 u110 110),Z3610⟩,⟨Z773,(R (R Z1844 u44 44) u164 164),(R u84 Z2683 84),Z3948⟩,⟨Z1050,Z2059,Z2834,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4063,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1060,(R u57 Z2076 57),Z2843⟩,⟨(R u7 Z336 7),(R u121 Z1277 121),Z2330,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1597,(R u57 Z2493 57),Z3645⟩,⟨Z778,Z1852,(R u84 Z2692 84),(R Z3963 u27 27)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4092,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1121,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2908⟩,⟨(R u1 Z396 1),(R u92 (R u84 Z1434 84) 92),Z2351,Z3305⟩,⟨Z652,(R u37 (R u1 Z1677 1) 37),(R (R Z2562 u58 58) u178 178),Z3757⟩,⟨(R u65 Z843 65),(R u101 Z1899 101),Z2757,Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4128,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1169 71),Z2214,(R u121 Z2944 121)⟩,⟨Z453,Z1527,Z2411,Z3353⟩,⟨(R Z704 u110 110),Z1752,(R (R Z2616 u59 59) u179 179),(R Z3904 u26 26)⟩,⟨(R u84 Z901 84),(R u101 Z1938 101),Z2783,(R Z4025 u26 26)⟩⟩,⟨⟨Z288,(R u84 Z1219 84),Z2272,(R u57 Z3123 57)⟩,⟨Z493,Z1555,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3488⟩,⟨(R u71 Z748 71),Z1818,Z2653,Z3928⟩,⟨(R u84 Z950 84),Z2030,Z2806,(R Z4041 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4069,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R u121 Z2093 121),Z2859⟩,⟨(R u7 Z341 7),(R u92 Z1315 92),Z2336,Z3247⟩,⟨Z609,Z1602,(R u57 Z2506 57),Z3666⟩,⟨Z795,Z1865,(R u37 Z2712 37),Z3969⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1128,Z2158,(R u57 Z2923 57)⟩,⟨(R u65 Z415 65),Z1458,Z2383,Z3316⟩,⟨(R (R Z675 u30 30) u142 142),(R u101 (R u65 Z1703 65) 101),(R (R Z2567 u58 58) u178 178),Z3821⟩,⟨(R u65 Z856 65),(R u37 Z1906 37),Z2764,Z4011⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4134,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1177,Z2220,(R u121 Z3038 121)⟩,⟨Z470,Z1534,Z2418,Z3380⟩,⟨(R u7 Z719 7),Z1758,Z2633,Z3909⟩,⟨(R u84 Z905 84),(R u37 (R u7 Z1973 7) 37),Z2790,(R Z4029 u26 26)⟩⟩,⟨⟨(R u7 Z305 7),(R u84 Z1226 84),Z2276,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z529,Z1563,Z2471,Z3501⟩,⟨Z758,Z1830,Z2661,Z3936⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2051,Z2815,(R Z4045 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4077,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1089,(R u121 Z2106 121),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u71 Z362 71),(R u92 Z1328 92),Z2342,(R Z3261 u125 125)⟩,⟨Z629,Z1614,(R u121 Z2525 121),Z3696⟩,⟨Z804,(R u37 Z1874 37),(R u101 Z2732 101),Z3976⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4106,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1139 7),(R (R Z2168 u110 110) u122 122),(R u57 Z2927 57)⟩,⟨(R u65 Z424 65),(R Z1473 u157 157),Z2389,Z3321⟩,⟨Z681,Z1726,(R Z2588 u122 122),Z3854⟩,⟨Z883,(R u37 Z1910 37),Z2768,(R (R Z4017 u26 26) u27 27)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4145,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1196,Z2251,Z3052⟩,⟨Z479,Z1539,Z2430,Z3386⟩,⟨(R Z728 u143 143),Z1765,Z2644,Z3914⟩,⟨Z909,(R u101 (R u71 Z1999 71) 101),Z2794,(R Z4033 u26 26)⟩⟩,⟨⟨(R u7 Z316 7),(R u57 Z1254 57),(R u37 Z2287 37),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨Z541,Z1582,(R Z2482 u110 110),Z3551⟩,⟨Z770,(R (R Z1839 u44 44) u164 164),(R u84 Z2677 84),Z3944⟩,⟨Z1028,Z2055,Z2830,(R Z4049 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4088,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1100 u30 30) u150 150),Z2124,(R (R Z2885 u64 64) u184 184)⟩,⟨Z387,(R u92 (R u84 Z1425 84) 92),Z2346,Z3294⟩,⟨Z641,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2541,Z3746⟩,⟨(R u1 Z814 1),(R u37 Z1885 37),(R Z2748 u125 125),(R Z4000 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4116,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1149 7),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2937 121)⟩,⟨Z441,(R Z1496 u125 125),Z2404,Z3327⟩,⟨(R Z700 u110 110),Z1734,(R Z2592 u122 122),Z3897⟩,⟨(R u84 Z894 84),(R u37 Z1915 37),Z2773,(R Z4021 u26 26)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4154,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1205 u20 20),Z2260,(R u57 Z3112 57)⟩,⟨Z484,Z1545,Z2450,Z3424⟩,⟨(R u71 Z740 71),Z1799,Z2648,Z3924⟩,⟨(R (R Z942 u20 20) u27 27),Z2023,Z2798,(R Z4037 u27 27)⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1270 121),(R u101 Z2313 101),(R (R Z3210 u110 110) u122 122)⟩,⟨Z547,Z1591,Z2486,Z3613⟩,⟨Z774,Z1845,Z2685,Z3956⟩,⟨Z1051,Z2064,Z2836,Z4053⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471839 ok2471839)
