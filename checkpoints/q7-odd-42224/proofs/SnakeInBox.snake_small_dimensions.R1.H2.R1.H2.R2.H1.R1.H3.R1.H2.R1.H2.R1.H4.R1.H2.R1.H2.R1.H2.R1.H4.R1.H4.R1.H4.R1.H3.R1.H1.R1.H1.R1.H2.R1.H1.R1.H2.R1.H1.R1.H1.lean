import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2486090 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244301) (lf 155653) (lf 155653)) (lf 8264866511433774596240) (lf 141300197728417) (lf 1585320401323032608)) (node (node (lf 1433745) (lf 3522871) (lf 1433745) (lf 1433745)) (lf 58827831877675) (lf 8560262138234951729288) (lf 15638257893)) (node (node (lf 118209782210711) (lf 3440993) (lf 118209782210711) (lf 118209782210711)) (lf 62126769446957) (lf 1531274456545771588) (lf 69826438324327)) (node (node (lf 8117414157133615939732) (lf 1523770) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021037) (lf 68725987057749) (lf 1711436586065690716))) (node (node (node (lf 11074084997) (lf 3408153) (lf 11074084997) (lf 11074084997)) (lf 1351717) (lf 11953940561512800755716) (lf 6778806307)) (node (node (lf 14026940557) (lf 3178821) (lf 14026940557) (lf 14026940557)) (lf 1417261) (lf 5167947789) (lf 109412288176133265261609002)) (node (node (lf 119307817394327) (lf 3359083) (lf 119307817394327) (lf 119307817394327)) (lf 132503030833297) (lf 12617996332616565440534) (lf 1974385)) (node (node (lf 10805829787) (lf 139654083887216) (lf 10805829787) (lf 10805829787)) (lf 35738356211759) (lf 139103053766813) (lf 14093884496544365527102))) (node (node (node (lf 9731907717) (lf 3277089) (lf 9731907717) (lf 9731907717)) (lf 1026915284114751620) (lf 179226167279687) (lf 13134568224772871192612)) (node (node (lf 86321931657363) (lf 3293515) (lf 86321931657363) (lf 86321931657363)) (lf 8707709976289488486564) (lf 53331750395977) (lf 68727060930605)) (node (node (lf 10404369013426501156891) (lf 3391859) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 20669939748) (lf 119311441666201) (lf 141303419347177)) (node (lf 53328528793625) (lf 106115691405487) (lf 53332690034775) (lf 141304224686305))) (node (node (node (lf 9887797121270329483268) (lf 3440941) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879637157) (lf 12101532530700077023300) (lf 131407277777095)) (node (node (lf 47832447000599) (lf 3408215) (lf 47832447000599) (lf 47832447000599)) (lf 11879702699) (lf 132506252353737) (lf 132507057627309)) (node (node (lf 1279039888305635340) (lf 3383707) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 1531963) (lf 6376087579) (lf 2072789)) (node (lf 106113677910173) (lf 9371810785588751483038) (lf 140202833862815) (lf 3326211)))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1204357) (lf 1204357)) (lf 1335331) (lf 9445602264933595480224) (lf 141302345490641)) (node (node (lf 1140957193) (lf 3522875) (lf 1140957193) (lf 1140957193)) (lf 10994736881380318601250) (lf 181426532859980) (lf 132506789388489)) (node (node (lf 1253401) (lf 3375461) (lf 1253401) (lf 1253401)) (lf 11216124826914795126800) (lf 186923151433796) (lf 132507192090855)) (node (node (lf 1302559) (lf 1638472) (lf 1302559) (lf 1302559)) (lf 139101174472861) (lf 68725987057693) (lf 16980484317))) (node (node (node (lf 13221601413) (lf 3522841) (lf 13221601413) (lf 13221601413)) (lf 3020201989) (lf 117111478853765) (lf 1876069)) (node (node (lf 11879587985) (lf 3227975) (lf 11879587985) (lf 11879587985)) (lf 11068532859376786292772) (lf 14027432133) (lf 130857723322538)) (node (node (lf 720660063086346376) (lf 3309933) (lf 720660063086346376) (lf 720660063086346376)) (lf 132504104607889) (lf 122609976533143) (lf 62129856913457)) (node (lf 10671579287) (lf 69823350956063) (lf 139103322218701) (lf 140203773386943))) (node (node (node (lf 13490004101) (lf 3162407) (lf 13490004101) (lf 13490004101)) (lf 56628540203047) (lf 14362935495) (lf 1062977070777794724)) (node (node (lf 117108525703317) (lf 3178833) (lf 117108525703317) (lf 117108525703317)) (lf 8707709976289488437388) (lf 62128917192777) (lf 68726792233005)) (node (node (lf 120407194837147) (lf 3252619) (lf 120407194837147) (lf 120407194837147)) (lf 34638307581975) (lf 123709622395033) (lf 8892402629997261095088)) (node (lf 53328528777241) (lf 106115691372703) (lf 69825498701855) (lf 1157564759124345056))) (node (node (node (lf 112710479126669) (lf 3244337) (lf 112710479126669) (lf 112710479126669)) (lf 15637815463) (lf 12101532530700077006856) (lf 130857454854310)) (node (node (lf 10256632915856673923090) (lf 3539287) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11745452199) (lf 1080987069898653896) (lf 9298240007368016167116)) (node (node (lf 88521223397517) (lf 3506559) (lf 88521223397517) (lf 88521223397517)) (lf 11585104751532957843482) (lf 14967087323) (lf 8389615723)) (node (lf 123708011454623) (lf 35738356162593) (lf 1008928926708973726) (lf 3457285)))) (node (node (node (node (lf 1089541) (lf 3358995) (lf 1089541) (lf 1089541)) (lf 2886000675) (lf 46734412161093) (lf 9445746397716005191888)) (node (node (lf 3288473609) (lf 3350935) (lf 3288473609) (lf 3288473609)) (lf 129204227498147) (lf 15705260236) (lf 1080992019110461640)) (node (node (lf 153933775577110) (lf 3506533) (lf 153933775577110) (lf 153933775577110)) (lf 12953460911) (lf 1761367) (lf 132507192058031)) (node (node (lf 6375612447) (lf 1753174) (lf 6375612447) (lf 6375612447)) (lf 1135012671898730652) (lf 68725718491165) (lf 2089087))) (node (node (node (lf 7231862348606289805445) (lf 3277083) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10773348923200854310916) (lf 125908377182341) (lf 55531981545509)) (node (node (lf 1204243) (lf 3408201) (lf 1204243) (lf 1204243)) (lf 97318390292645) (lf 14832738501) (lf 62129722712109)) (node (node (lf 972865490711134344) (lf 3342703) (lf 972865490711134344) (lf 972865490711134344)) (lf 417827) (lf 118761685827734) (lf 13577312605488510992464)) (node (lf 14966579351) (lf 69823216705583) (lf 121510330736797) (lf 1153061708313116862))) (node (node (node (lf 13490135177) (lf 3309863) (lf 13490135177) (lf 13490135177)) (lf 12282290339) (lf 44535120453701) (lf 61029808365639)) (node (node (lf 954846693886673028) (lf 3342675) (lf 954846693886673028) (lf 954846693886673028)) (lf 4228259887) (lf 12396644407632368042000) (lf 132507057873069)) (node (node (lf 120407194820755) (lf 3375485) (lf 120407194820755) (lf 120407194820755)) (lf 11437260579116744491030) (lf 1008925627905540248) (lf 1007715)) (node (lf 35736342700049) (lf 105015911309487) (lf 12913288357932669026334) (lf 3162371))) (node (node (node (lf 918820095555379332) (lf 3473717) (lf 918820095555379332) (lf 918820095555379332)) (lf 1044931881714614408) (lf 114912455614601) (lf 130857387475110)) (node (node (lf 100615582834835) (lf 3277149) (lf 100615582834835) (lf 100615582834835)) (lf 16040452263) (lf 5839167571) (lf 9298226494919463764140)) (node (node (lf 121506572230797) (lf 131951865233436) (lf 121506572230797) (lf 121506572230797)) (lf 104466222637210) (lf 1810525) (lf 8523833435)) (node (lf 106113677893777) (lf 1441187619047604256) (lf 53332690051153) (lf 3547567)))) (node (node (node (node (lf 4630618117) (lf 3227927) (lf 4630618117) (lf 4630618117)) (lf 11208532131) (lf 55530236715013) (lf 9445746397715736690848)) (node (node (lf 5436219409) (lf 3473729) (lf 5436219409) (lf 5436219409)) (lf 837765199746654370) (lf 7315529805) (lf 7315742763)) (node (node (lf 88520954929301) (lf 3424615) (lf 88520954929301) (lf 88520954929301)) (lf 11879686289) (lf 1540282755446358086) (lf 140203773452463)) (node (node (lf 4228112407) (lf 1867876) (lf 4228112407) (lf 4228112407)) (lf 35738356244535) (lf 139103322218715) (lf 1720444884832075870))) (node (node (node (lf 40133852274697) (lf 3490077) (lf 40133852274697) (lf 40133852274697)) (lf 11611185285) (lf 1026937276696404100) (lf 59930162274341)) (node (node (lf 10134659219) (lf 3162443) (lf 10134659219) (lf 10134659219)) (lf 130303739125901) (lf 14832738445) (lf 68727060930661)) (node (node (lf 32437539397651) (lf 3457393) (lf 32437539397651) (lf 32437539397651)) (lf 3959840803) (lf 119311441764553) (lf 13577312605488242360368)) (node (lf 18144022470681) (lf 96111964126363120197550110) (lf 9298167940976811344028) (lf 141304359002305))) (node (node (node (lf 24740957921293) (lf 3309867) (lf 24740957921293) (lf 24740957921293)) (lf 15503646887) (lf 57729259986953) (lf 13208364209916567371814)) (node (node (lf 30238247673875) (lf 3473749) (lf 30238247673875) (lf 30238247673875)) (lf 7449468971) (lf 132505178579145) (lf 132507057823949)) (node (node (lf 981886983952621714) (lf 3473789) (lf 981886983952621714) (lf 981886983952621714)) (lf 12752183446) (lf 6241869907) (lf 811059)) (node (lf 87046200935750735069642768) (lf 140200551866527) (lf 140202833862875) (lf 3252619))) (node (node (node (lf 385041) (lf 3408183) (lf 385041) (lf 385041)) (lf 1400875) (lf 128107668971721) (lf 62129454243913)) (node (node (lf 118209782161559) (lf 3318163) (lf 118209782161559) (lf 118209782161559)) (lf 35737416622125) (lf 5839151123) (lf 69826572574827)) (node (node (lf 121506572181645) (lf 1409068) (lf 121506572181645) (lf 121506572181645)) (lf 106115557187757) (lf 68725718605909) (lf 2072701)) (node (lf 123705863905425) (lf 106115691421857) (lf 12986944728738600452128) (lf 3227913))))) (node (node (node (node (node (lf 286725) (lf 3326221) (lf 286725) (lf 286725)) (lf 8265006124671624773784) (lf 869299194305052832) (lf 123710025212121)) (node (node (lf 1433759) (lf 3359035) (lf 1433759) (lf 1433759)) (lf 58827831894059) (lf 8560262142083443769480) (lf 132506789404873)) (node (node (lf 819742003801809042) (lf 3490145) (lf 819742003801809042) (lf 819742003801809042)) (lf 62125695672337) (lf 186923151433810) (lf 69826438291503)) (node (node (lf 8117414157133615939724) (lf 131954281152576) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021021) (lf 53332555767837) (lf 208915598770268))) (node (node (node (lf 13221568645) (lf 3424537) (lf 13221568645) (lf 13221568645)) (lf 3020202019) (lf 117111747322053) (lf 7181492323)) (node (node (lf 10805715081) (lf 3195205) (lf 10805715081) (lf 10805715081)) (lf 24741897609229) (lf 7315628109) (lf 16040960235)) (node (node (lf 119307280507017) (lf 3441003) (lf 119307280507017) (lf 119307280507017)) (lf 12953460881) (lf 122610110881991) (lf 62129856946257)) (node (node (lf 10805829783) (lf 2064508) (lf 10805829783) (lf 10805829783)) (lf 35738356211743) (lf 123709890928845) (lf 141304358887647))) (node (node (node (lf 110510650499205) (lf 3359011) (lf 110510650499205) (lf 110510650499205)) (lf 1368103) (lf 179227241021511) (lf 13134568226422339960868)) (node (node (lf 117108257235091) (lf 3342667) (lf 117108257235091) (lf 117108257235091)) (lf 8707655931444491223180) (lf 62127843418185) (lf 68726792429645)) (node (node (lf 10404369013426501148690) (lf 3424627) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 20669939748) (lf 123709622493385) (lf 132507057660081)) (node (lf 53330676293663) (lf 106115691405471) (lf 69825498701915) (lf 141304224686273))) (node (node (node (lf 86321394720901) (lf 3457325) (lf 86321394720901) (lf 86321394720901)) (lf 11208532105) (lf 12101424440460528091144) (lf 128108608413863)) (node (node (lf 30238650327059) (lf 3424599) (lf 30238650327059) (lf 30238650327059)) (lf 11879702695) (lf 123709085524113) (lf 139104127590605)) (node (node (lf 1279072873855819802) (lf 3408255) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 11584834533905444192282) (lf 6107586587) (lf 1876181)) (node (lf 123705863954589) (lf 9371810785588483047582) (lf 140202699612375) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 1335429) (lf 1335429)) (lf 2617548835) (lf 1153027620231053472) (lf 123709890961617)) (node (node (lf 2214731789) (lf 3244351) (lf 2214731789) (lf 2214731789)) (lf 102816082665643) (lf 1794253) (lf 16175145189)) (node (node (lf 18143619768329) (lf 3391845) (lf 18143619768329) (lf 18143619768329)) (lf 11879702701) (lf 14564368533) (lf 140203907735787)) (node (node (lf 2214846491) (lf 131955623329876) (lf 2214846491) (lf 2214846491)) (lf 139100905906333) (lf 68725718556749) (lf 16980484285))) (node (node (node (lf 11074183301) (lf 3162395) (lf 11074183301) (lf 11074183301)) (lf 6778363941) (lf 125907571875973) (lf 57731139264581)) (node (node (lf 14027071633) (lf 3260743) (lf 14027071633) (lf 14027071633)) (lf 11068532859376786292748) (lf 14832771277) (lf 1941613)) (node (node (lf 7969714099905612644488) (lf 3211631) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8855301943827497320592) (lf 122060287959238) (lf 62129856716849)) (node (lf 12819095707) (lf 34638576148527) (lf 123709890863261) (lf 140754603065566))) (node (node (node (lf 10268844169) (lf 3211559) (lf 10268844169) (lf 10268844169)) (lf 1324087980348203042) (lf 15436677319) (lf 1892455)) (node (node (lf 117108257235077) (lf 3211601) (lf 117108257235077) (lf 117108257235077)) (lf 1433647) (lf 53331750363153) (lf 110016382146554406048989228)) (node (node (lf 102814874558611) (lf 3449251) (lf 102814874558611) (lf 102814874558611)) (lf 1396149973036711974) (lf 1008925627905638600) (lf 9445818464107209818288)) (node (lf 35736342732817) (lf 140200686117047) (lf 69825364451415) (lf 1157564759124345024))) (node (node (node (lf 112711552868493) (lf 3375413) (lf 112711552868493) (lf 112711552868493)) (lf 15637733513) (lf 110514274869385) (lf 1071984270166769830)) (node (node (lf 10256777031044749778962) (lf 3359067) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12819226795) (lf 1008921229187940496) (lf 9298240007368016167084)) (node (node (lf 103914654638235) (lf 3539327) (lf 103914654638235) (lf 103914654638235)) (lf 11585104749883086422042) (lf 14832853147) (lf 8389615707)) (node (lf 88521223381137) (lf 1441187619047604256) (lf 1144037465621479582) (lf 3482023)))) (node (node (node (node (lf 2483101701) (lf 3391763) (lf 2483101701) (lf 2483101701)) (lf 6644097059) (lf 55530505183301) (lf 8302034753247350751392)) (node (node (lf 5435957257) (lf 3375425) (lf 5435957257) (lf 5435957257)) (lf 129205167038635) (lf 1679437) (lf 1925227)) (node (node (lf 153933305790472) (lf 3539301) (lf 153933305790472) (lf 153933305790472)) (lf 16174686383) (lf 52232641470535) (lf 140203907735727)) (node (node (lf 2080595991) (lf 131956428636256) (lf 2080595991) (lf 2080595991)) (lf 1135011022429847708) (lf 105180088500219139439820828) (lf 69827243663455))) (node (node (node (lf 1122313) (lf 3326235) (lf 1122313) (lf 1122313)) (lf 11611185315) (lf 1026937276964864197) (lf 59930430971973)) (node (node (lf 1812127763) (lf 3424585) (lf 1812127763) (lf 1812127763)) (lf 103915460059301) (lf 15906480325) (lf 68726792478821)) (node (node (lf 972865490711117960) (lf 3375473) (lf 972865490711117960) (lf 972865490711117960)) (lf 417811) (lf 999917878962077846) (lf 13577312605488510992432)) (node (lf 14966841503) (lf 69823216705567) (lf 139103053652125) (lf 140203706269886))) (node (node (node (lf 900803498022609028) (lf 3326247) (lf 900803498022609028) (lf 900803498022609028)) (lf 15503515811) (lf 40136939708425) (lf 61029808365607)) (node (node (lf 954848892909928580) (lf 3375445) (lf 954848892909928580) (lf 954848892909928580)) (lf 7449485359) (lf 12396716465226405969936) (lf 130307900350637)) (node (node (lf 120409073901723) (lf 3391869) (lf 120409073901723) (lf 120409073901723)) (lf 105015642742935) (lf 1008925627771322520) (lf 1007699)) (node (lf 53328528744465) (lf 105015911309471) (lf 12913288357932668993566) (lf 3187075))) (node (node (node (lf 918828891648401540) (lf 3506485) (lf 918828891648401540) (lf 918828891648401540)) (lf 127554490237064) (lf 128107668906183) (lf 1908841)) (node (node (lf 118207768879251) (lf 3211615) (lf 118207768879251) (lf 118207768879251)) (lf 16040583343) (lf 6107603027) (lf 9298240007367613317292)) (node (node (lf 121508719730843) (lf 1277980) (lf 121508719730843) (lf 121508719730843)) (lf 855787295844155546) (lf 53332555817045) (lf 8523833403)) (node (lf 123705863938193) (lf 1441187619047604256) (lf 53332690051105) (lf 3383707)))) (node (node (node (node (lf 4630814725) (lf 3277079) (lf 4630814725) (lf 4630814725)) (lf 11476967587) (lf 55531042086981) (lf 9445746396616225063072)) (node (node (lf 9731940489) (lf 3506497) (lf 9731940489) (lf 9731940489)) (lf 1053937981860438178) (lf 5436448781) (lf 7449960547)) (node (node (lf 84122774184073) (lf 3457383) (lf 84122774184073) (lf 84122774184073)) (lf 16174686381) (lf 1540282755446358038) (lf 1080995317913796782)) (node (node (lf 6375596055) (lf 1884262) (lf 6375596055) (lf 6375596055)) (lf 35738356244527) (lf 123709890977949) (lf 1720444884832075838))) (node (node (node (lf 1188963496839159812) (lf 3522845) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 15369347237) (lf 1026937276964839556) (lf 13134568226422340206660)) (node (node (lf 10403094675) (lf 3195211) (lf 10403094675) (lf 10403094675)) (lf 103915460010125) (lf 15906480269) (lf 62129722662989)) (node (node (lf 50031738724379) (lf 3482023) (lf 50031738724379) (lf 50031738724379)) (lf 20669939748) (lf 119311441764505) (lf 13577312604388730732592)) (node (lf 35736342749213) (lf 96114251527134608856825886) (lf 9298154428528259072156) (lf 141304358904033))) (node (node (node (lf 24740957888517) (lf 3326251) (lf 24740957888517) (lf 24740957888517)) (lf 127005875298467) (lf 57729796874309) (lf 13208337187768711561254)) (node (node (lf 47830433718291) (lf 3490133) (lf 47830433718291) (lf 47830433718291)) (lf 4228243495) (lf 132506252353741) (lf 132507057823917)) (node (node (lf 1286173) (lf 3506557) (lf 1286173) (lf 1286173)) (lf 12282282134) (lf 8255152219) (lf 679987)) (node (lf 87046201075363972919820304) (lf 140200551833775) (lf 123710025195679) (lf 3260675))) (node (node (node (lf 385055) (lf 3424567) (lf 385055) (lf 385055)) (lf 32438747504683) (lf 8560262142083443769540) (lf 62129454227529)) (node (node (lf 100615985488019) (lf 3342687) (lf 100615985488019) (lf 100615985488019)) (lf 62125695688749) (lf 12470404365078758055954) (lf 69826572574823)) (node (node (lf 121508719730837) (lf 1490998) (lf 121508719730837) (lf 121508719730837)) (lf 106115557187741) (lf 51133398294557) (lf 1711436586065690716)) (node (lf 123708011454617) (lf 141300197744829) (lf 1585320401457348640) (lf 3326217))))) (node (node (node (node (node (lf 286739) (lf 3162383) (lf 286739) (lf 286739)) (lf 8265006124671624741008) (lf 1153027620231151792) (lf 123710025212113)) (node (node (lf 11678236816) (lf 3391803) (lf 11678236816) (lf 11678236816)) (lf 10994520702001000833058) (lf 8560262142083443753096) (lf 16175145191)) (node (node (lf 963857191877664914) (lf 3514795) (lf 963857191877664914) (lf 963857191877664914)) (lf 62126769446929) (lf 186922681647172) (lf 13503521126143666995246)) (node (node (lf 8117414155484147122316) (lf 1572928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557073053) (lf 68725987057741) (lf 17249050861))) (node (node (node (lf 10000375941) (lf 3473689) (lf 10000375941) (lf 10000375941)) (lf 55528357404707) (lf 112713432342661) (lf 6913024035)) (node (node (lf 11879456905) (lf 3227973) (lf 11879456905) (lf 11879456905)) (lf 59926672416805) (lf 7315496973) (lf 15906726059)) (node (node (lf 88520954912905) (lf 3457387) (lf 88520954912905) (lf 88520954912905)) (lf 16174817457) (lf 122610110881943) (lf 62129856946225)) (node (node (lf 12819112095) (lf 2080894) (lf 12819112095) (lf 12819112095)) (lf 69823350956087) (lf 139103322218709) (lf 141304358887615))) (node (node (node (lf 10268778629) (lf 3178789) (lf 10268778629) (lf 10268778629)) (lf 30239724199971) (lf 179227241136199) (lf 130307497435301)) (node (node (lf 117108525670547) (lf 3440973) (lf 117108525670547) (lf 117108525670547)) (lf 8707709976289488486540) (lf 62128917192781) (lf 68726792429613)) (node (node (lf 87421711769747) (lf 3506547) (lf 87421711769747) (lf 87421711769747)) (lf 2523172) (lf 123709622493337) (lf 9445818464107210014928)) (node (lf 18143888220177) (lf 140200686117051) (lf 69825498701911) (lf 141304224555201))) (node (node (node (lf 95117487743109) (lf 3522861) (lf 95117487743109) (lf 95117487743109)) (lf 15637733541) (lf 12101532526851584983048) (lf 131407143297191)) (node (node (lf 47832446984211) (lf 3473751) (lf 47832446984211) (lf 47832446984211)) (lf 12819243183) (lf 132505178546321) (lf 130307497500845)) (node (node (lf 1279072873654468620) (lf 3441023) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 11585104751532957909034) (lf 8255135771) (lf 16913301716)) (node (lf 106113677910169) (lf 9371806279240076607646) (lf 122610245099679) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (lf 2885984291) (lf 1153027620096835744) (lf 141302345474257)) (node (node (lf 3288473613) (lf 3277119) (lf 3288473613) (lf 3288473613)) (lf 129204361732267) (lf 1925325) (lf 15638241481)) (node (node (lf 1261025489527685128) (lf 3424613) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106114751783085) (lf 121510330671253) (lf 132507192090799)) (node (node (lf 2214846487) (lf 1736788) (lf 2214846487) (lf 2214846487)) (lf 864795044787617948) (lf 51132995575837) (lf 139104127525053))) (node (node (node (lf 13221666949) (lf 3195163) (lf 13221666949) (lf 13221666949)) (lf 55528357404677) (lf 117111747289221) (lf 59930162520133)) (node (node (lf 14027202705) (lf 3342663) (lf 14027202705) (lf 14027202705)) (lf 11068532857727317475340) (lf 15906513101) (lf 62129722712165)) (node (node (lf 972865490711134356) (lf 3285391) (lf 972865490711134356) (lf 972865490711134356)) (lf 450611) (lf 999917878962077846) (lf 62129722499121)) (node (lf 14966579355) (lf 34638576148511) (lf 139103322218653) (lf 140754603065534))) (node (node (node (lf 110511187435657) (lf 3227943) (lf 110511187435657) (lf 110511187435657)) (lf 1324114368627269666) (lf 15436792007) (lf 61029942616103)) (node (node (lf 117108525670533) (lf 3342673) (lf 117108525670533) (lf 117108525670533)) (lf 3288719403) (lf 62127843385361) (lf 132507057873125)) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (lf 1396149973036711958) (lf 1008925627905638552) (lf 9445818464106941382832)) (node (lf 53328528777233) (lf 140200686117039) (lf 69825364418591) (lf 1157564758318907584))) (node (node (node (lf 95118293049477) (lf 3391797) (lf 95118293049477) (lf 95118293049477)) (lf 96768164659336) (lf 119311039013063) (lf 127558852591782)) (node (node (lf 10256777044239291965458) (lf 3490139) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 16040452267) (lf 1080978823225868432) (lf 8855504637150434525356)) (node (node (lf 121506840682651) (lf 109961363914776) (lf 121506840682651) (lf 121506840682651)) (lf 105015911211163) (lf 14967070875) (lf 8389615675)) (node (lf 106113677893785) (lf 175926223028272) (lf 1144036915530088606) (lf 3514795)))) (node (node (node (node (lf 4630585349) (lf 3522835) (lf 4630585349) (lf 4630585349)) (lf 6644129827) (lf 55531042054213) (lf 9445746397716005191840)) (node (node (lf 3288604689) (lf 3408193) (lf 3288604689) (lf 3288604689)) (lf 102816082649251) (lf 5436448837) (lf 7449976939)) (node (node (lf 1261025489527685128) (lf 3359079) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 132504104607919) (lf 52232641470487) (lf 140203773485287)) (node (node (lf 4228112411) (lf 1835104) (lf 4228112411) (lf 4228112411)) (lf 1135012671898615964) (lf 105181121531399715726917660) (lf 69827243663423))) (node (node (node (lf 13745036271621) (lf 3391773) (lf 13745036271621) (lf 13745036271621)) (lf 15369281699) (lf 954875284611965060) (lf 59930430971941)) (node (node (lf 5570256915) (lf 3457353) (lf 5570256915) (lf 5570256915)) (lf 130303739125925) (lf 13758931085) (lf 59930565189677)) (node (node (lf 1269787) (lf 3408241) (lf 1269787) (lf 1269787)) (lf 3959873587) (lf 122060220711062) (lf 111225344864161882050265136)) (node (lf 8191210140627843104918) (lf 69823216672815) (lf 9298167940976811344076) (lf 141304359002353))) (node (node (node (lf 1155085) (lf 3195179) (lf 1155085) (lf 1155085)) (lf 12282355879) (lf 57729796874311) (lf 61029808136231)) (node (node (lf 954848893111279748) (lf 3391829) (lf 954848893111279748) (lf 954848893111279748)) (lf 3154468903) (lf 12396716473473078755344) (lf 139104127639725)) (node (node (lf 120409073868947) (lf 3416479) (lf 120409073868947) (lf 120409073868947)) (lf 104465886920854) (lf 1794139) (lf 1007667)) (node (lf 53330676293657) (lf 140200551866551) (lf 12913288357382577635358) (lf 3195139))) (node (node (node (lf 918828892453707908) (lf 3522869) (lf 918828892453707908) (lf 918828892453707908)) (lf 127555161342088) (lf 128107132035269) (lf 62129454243941)) (node (node (lf 100615985504407) (lf 3277151) (lf 100615985504407) (lf 100615985504407)) (lf 8781505959783715651750) (lf 5704933395) (lf 1957999)) (node (node (lf 121506840682637) (lf 105564659515436) (lf 121506840682637) (lf 121506840682637)) (lf 103366643761306) (lf 68725987057755) (lf 8255266875)) (node (lf 123708011454621) (lf 175926222913568) (lf 53332689952801) (lf 3178761)))) (node (node (node (node (lf 9592613182895642705925) (lf 3326231) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 11476983971) (lf 55531042021381) (lf 6913040483)) (node (node (lf 10805715085) (lf 3522881) (lf 10805715085) (lf 10805715085)) (lf 1053944579064430763) (lf 6241755205) (lf 7449960491)) (node (node (lf 119307280507029) (lf 3506535) (lf 119307280507029) (lf 119307280507029)) (lf 106114751766673) (lf 1540278906820018198) (lf 1144046262788374702)) (node (node (lf 6375858207) (lf 1966192) (lf 6375858207) (lf 6375858207)) (lf 35738356244511) (lf 139103053766869) (lf 1720444884831944766))) (node (node (node (lf 1188989885118226436) (lf 3522847) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 15369281669) (lf 1630279) (lf 13134568226422340206628)) (node (node (lf 10403111059) (lf 3244363) (lf 10403111059) (lf 10403111059)) (lf 130304812884133) (lf 8707854109071898083468) (lf 62129722662957)) (node (node (lf 32437673615379) (lf 3539313) (lf 32437673615379) (lf 32437673615379)) (lf 20669939748) (lf 123709622509769) (lf 132507192107217)) (node (lf 53328528793629) (lf 96114251522628260181950494) (lf 9298167940976408625308) (lf 141304358904001))) (node (node (node (lf 42334217805837) (lf 3375405) (lf 42334217805837) (lf 42334217805837)) (lf 127005875364007) (lf 44535120437257) (lf 13208364209916567142438)) (node (node (lf 30238650343447) (lf 3539285) (lf 30238650343447) (lf 30238650343447)) (lf 7449468967) (lf 123709085556881) (lf 139104396091597)) (node (node (lf 18143888236557) (lf 3539325) (lf 18143888236557) (lf 18143888236557)) (lf 104465886920854) (lf 6241869851) (lf 1666398938913718322)) (node (lf 87046201075363972919787536) (lf 140200551833759) (lf 140202833862871) (lf 3285391))) (node (node (node (lf 148437157003280) (lf 3473719) (lf 148437157003280) (lf 148437157003280)) (lf 32438613270563) (lf 7969930299079227113608) (lf 132506789404901)) (node (node (lf 118208171532435) (lf 3375457) (lf 118208171532435) (lf 118208171532435)) (lf 62126769446959) (lf 1744981) (lf 62129856897071)) (node (node (lf 6936696433977169445004) (lf 123157785346106) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472891) (lf 68725718605853) (lf 208915598884972)) (node (lf 123708011454609) (lf 141300197744817) (lf 12986944728738600452128) (lf 3178765))))) (node (node (node (node (node (lf 141839281831940) (lf 3211535) (lf 141839281831940) (lf 141839281831940)) (lf 8265006124671490523280) (lf 1153027620231151776) (lf 141302345490649)) (node (node (lf 1187857) (lf 3440955) (lf 1187857) (lf 1187857)) (lf 10994736874783114616866) (lf 876621) (lf 15638257865)) (node (node (lf 963870386419851410) (lf 3539297) (lf 963870386419851410) (lf 963870386419851410)) (lf 11215908654132681342992) (lf 1531274456545771588) (lf 13503584177088541573166)) (node (node (lf 8117414157133615890572) (lf 131954818023496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472877) (lf 53332555702301) (lf 17249050845))) (node (node (node (lf 11074117765) (lf 3490073) (lf 11074117765) (lf 11074117765)) (lf 6778298403) (lf 125908377215173) (lf 7181459491)) (node (node (lf 14026940553) (lf 3211591) (lf 14026940553) (lf 14026940553)) (lf 11068262641749675245580) (lf 100344827939109294114897932) (lf 16040943787)) (node (node (lf 119307280490633) (lf 3539307) (lf 119307280490633) (lf 119307280490633)) (lf 16174686353) (lf 119311441649815) (lf 62129856913489)) (node (lf 14966595743) (lf 69823350956079) (lf 123709890928797) (lf 141304358756543))) (node (node (node (lf 110511187370117) (lf 3227941) (lf 110511187370117) (lf 110511187370117)) (lf 56628540137507) (lf 127008023060679) (lf 15369543845)) (node (node (lf 86321931657349) (lf 3490125) (lf 86321931657349) (lf 86321931657349)) (lf 8707709974640019669132) (lf 53331750395921) (lf 59930162339885)) (node (node (lf 102815008792731) (lf 3539315) (lf 102815008792731) (lf 102815008792731)) (lf 1499191) (lf 119311307448473) (lf 9445818464107210014896)) (node (lf 35736342732825) (lf 106115691372719) (lf 53332690001951) (lf 141303419248833))) (node (node (node (lf 95118293082253) (lf 3178801) (lf 95118293082253) (lf 95118293082253)) (lf 11879637129) (lf 12101532530700077023240) (lf 130857454854342)) (node (node (lf 47832447049751) (lf 3490135) (lf 47832447049751) (lf 47832447049751)) (lf 16040468655) (lf 132506252353681) (lf 139104127393965)) (node (node (lf 1279072873855819788) (lf 3473791) (lf 1279072873855819788) (lf 1279072873855819788)) (lf 11585104751532957909018) (lf 104576584825608357357961242) (lf 8523849851)) (node (lf 123705863954585) (lf 1581121) (lf 140202699579551) (lf 3449251)))) (node (node (node (node (lf 10872832132) (lf 3326223) (lf 10872832132) (lf 10872832132)) (lf 6644080675) (lf 1613893) (lf 123709622460577)) (node (node (lf 2214731785) (lf 3309887) (lf 2214731785) (lf 2214731785)) (lf 102815948431523) (lf 1925339) (lf 16175145161)) (node (node (lf 1261025489527685128) (lf 3457381) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 132503030849709) (lf 990910679573102740) (lf 140203907735783)) (node (node (lf 4228128799) (lf 131955757547606) (lf 4228128799) (lf 4228128799)) (lf 1135012671898730668) (lf 68725718556701) (lf 1153060608667254972))) (node (node (node (lf 13221798021) (lf 3244315) (lf 13221798021) (lf 13221798021)) (lf 6778298373) (lf 125907840311429) (lf 59930162520101)) (node (node (lf 7674638256168252833928) (lf 3375433) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11068532859376786243596) (lf 14027432077) (lf 68727060930667)) (node (node (lf 972861642219094152) (lf 3309935) (lf 972861642219094152) (lf 972861642219094152)) (lf 483379) (lf 122060287959190) (lf 62129454063665)) (node (lf 12819095703) (lf 69823216705591) (lf 139103053717709) (lf 140754602934462))) (node (node (node (lf 13490069641) (lf 3260711) (lf 13490069641) (lf 13490069641)) (lf 11745419427) (lf 1646665) (lf 57731273252903)) (node (node (lf 954848893111279762) (lf 3277139) (lf 954848893111279762) (lf 954848893111279762)) (lf 3288719399) (lf 62128917192721) (lf 139104396091627)) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (lf 1396146124410372118) (lf 977398781112287384) (lf 9445818463007429755056)) (node (lf 53330676293661) (lf 140200686117023) (lf 12913153249393756520478) (lf 1157563658807279808))) (node (node (node (lf 112711552966797) (lf 3424565) (lf 112711552966797) (lf 112711552966797)) (lf 127555161342116) (lf 128107132035271) (lf 1071984270166769830)) (node (node (lf 87421443301523) (lf 3195229) (lf 87421443301523) (lf 87421443301523)) (lf 12819226791) (lf 1080987069898653840) (lf 9298240007368015970476)) (node (node (lf 121506572230805) (lf 1245208) (lf 121506572230805) (lf 121506572230805)) (lf 104466222637226) (lf 122060556427418) (lf 8523833451)) (node (lf 123705863938201) (lf 175926223028256) (lf 1843297) (lf 3522821)))) (node (node (node (node (lf 2483134469) (lf 3211543) (lf 2483134469) (lf 2483134469)) (lf 87650737709102135901454371) (lf 46734143692805) (lf 9445746397716005126304)) (node (node (lf 5436088337) (lf 3440961) (lf 5436088337) (lf 5436088337)) (lf 129205167055019) (lf 6241787981) (lf 7315742819)) (node (node (lf 153933775577096) (lf 3408231) (lf 153933775577096) (lf 153933775577096)) (lf 12953460909) (lf 52232641372183) (lf 140203773485231)) (node (node (lf 6375596059) (lf 131956697071716) (lf 6375596059) (lf 6375596059)) (lf 1564735) (lf 123709890978005) (lf 69826438225983))) (node (node (node (lf 40133852209157) (lf 3440925) (lf 40133852209157) (lf 40133852209157)) (lf 125905692565667) (lf 1026932878649892996) (lf 57731139018789)) (node (node (lf 10109185075051814371347) (lf 3490121) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 130304812884139) (lf 15906611405) (lf 68726792478765)) (node (node (lf 32437673631771) (lf 3441009) (lf 32437673631771) (lf 32437673631771)) (lf 3691405331) (lf 123709622509781) (lf 13577312605488510795824)) (node (lf 1318945) (lf 69823216672799) (lf 8265136760400524181660) (lf 141304359002337))) (node (node (node (lf 24740152582149) (lf 3244331) (lf 24740152582149) (lf 24740152582149)) (lf 15503581351) (lf 44535120453641) (lf 13208364209916567371846)) (node (node (lf 1237015) (lf 3424597) (lf 1237015) (lf 1237015)) (lf 4228243499) (lf 123709085556937) (lf 139104396091621)) (node (node (lf 981871590655615122) (lf 3441021) (lf 981871590655615122) (lf 981871590655615122)) (lf 12752183462) (lf 6376104027) (lf 811091)) (node (lf 53330676293649) (lf 140200551866543) (lf 123710025195735) (lf 3227907))) (node (node (node (lf 253969) (lf 3359031) (lf 253969) (lf 253969)) (lf 127555161325704) (lf 128107668906181) (lf 57731273498697)) (node (node (lf 118208171548823) (lf 3293535) (lf 118208171548823) (lf 118208171548823)) (lf 1450033) (lf 6107619411) (lf 62129856929895)) (node (node (lf 103914386137229) (lf 131952938975276) (lf 103914386137229) (lf 103914386137229)) (lf 104466155389082) (lf 53332555816989) (lf 8255135803)) (node (lf 106113677861009) (lf 106115691421873) (lf 1585320401457348688) (lf 3211529)))) (node (node (node (node (lf 10000343173) (lf 3375385) (lf 10000343173) (lf 10000343173)) (lf 93469629776035) (lf 11953868503918762827780) (lf 7181475939)) (node (node (lf 11879456909) (lf 3547567) (lf 11879456909) (lf 11879456909)) (lf 1053944579064422562) (lf 7315497029) (lf 7181459499)) (node (node (lf 88520954929289) (lf 3539303) (lf 88520954929289) (lf 88520954929289)) (lf 132504104607917) (lf 1540282755446259734) (lf 1144045712696983726)) (node (node (lf 86441664369572614550798358) (lf 138554572243056) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823350956091) (lf 121510733455517) (lf 1720444884026638398))) (node (node (node (lf 84122371432581) (lf 3178785) (lf 84122371432581) (lf 84122371432581)) (lf 125905692565637) (lf 56630687899719) (lf 13134550210374361710628)) (node (node (lf 84672462880915) (lf 3260747) (lf 84672462880915) (lf 84672462880915)) (lf 6936768500368374268044) (lf 1712209) (lf 68727060930637)) (node (node (lf 10404368998033204142098) (lf 3359091) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 2523186) (lf 123709622509721) (lf 141303419363561)) (node (lf 35736342749209) (lf 106115691405495) (lf 1826911) (lf 141304358772929))) (node (node (node (lf 9887797112474236461060) (lf 3391789) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1035927981531652258) (lf 57729796874249) (lf 13208364209366475784230)) (node (node (lf 47830836387863) (lf 3359063) (lf 47830836387863) (lf 47830836387863)) (lf 7449600047) (lf 132505178579089) (lf 139104396091565)) (node (node (lf 51129505521691) (lf 3359103) (lf 51129505521691) (lf 51129505521691)) (lf 104465886920854) (lf 8255168603) (lf 2072805)) (node (lf 88521357631641) (lf 7084410014100092207262) (lf 123710025162911) (lf 3293443))) (node (node (node (lf 1302673) (lf 3506487) (lf 1302673) (lf 1302673)) (lf 58826892337187) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 118209782145171) (lf 3408225) (lf 118209782145171) (lf 118209782145171)) (lf 35737416605713) (lf 51132995625029) (lf 69826572574767)) (node (node (lf 8117288054694580748428) (lf 131953878499386) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103916399599773) (lf 53332555767885) (lf 208915598884956)) (node (lf 7084274890716363292816) (lf 141300197744801) (lf 1585320401457250336) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p2486090 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c25c7c5f302212e3620a867b0c852e2e0ea811096e302f45b84a7594ea18fa5c4c5bf0bf12e1e20a8a80970b160c5c1c4150a112e061cb835696ff04445bec0d706b12dee07c835896f30c943a7411f823e09b25bbc25106ad22fe47887dd89121f7445f4b7580de0b225b9c2e9043a0a7a5b8c1a902b1275e48288268fd7275c41147e790de21c43f387eb12ae243c3c087510c792dbe1c08293058d283e0f38a0e96db03e41ad467f888e19fc3364ae795ce1df25b5c68104dd2da63b683990efa27964f283ec96cf18f45b2c7510ef928d63aa8a3496c70754522877c91bf258446f4b61877e0dc25afc56b02ad2d760fb832308152d6e03e83bd111b202c496888c96b3069c5abc0a901092d56367874496a7175c2954b5181ea02125a7c1b707dd2d36110833c96970e941f64a199432220a5a4c9f11669257e4af896110d50c4e1898084968f011c2148480968b1a3c3a74b4386520c5404248b981520b9c04247d38fa622e42444b418df617143cf4b3f8c3a18f259ec24713a92cee4a787d496730c14267873a966f11343438448966b1d9c3be4b33865e2cc61a189f10ef92cbe4a58956840f1a8c38e82f305da0dba101c20300fe081a596c091011e0fca0d6c1ad0ada17aa595c4f10a352ca6232809308c12c9e19f875b0a092c9630e865896471dcc1b24b218eaa1e7258fc06716192c763a88755163718fc58cc9d106792c5e38983130e992c564ab88d79296235a589c31710392c461d7834c961f1d543bf4b0d90720214585c14707a60dc241cc28b10712c261778274960f13cc2bc8506960b1bec3984b03888e14d2580c14b017d2bfe45d848890730f441b747ed8fda20e257ec3d707b2021257dc7b715f317743d74af78466087a40ec23304d91f8e40e84890fc6230a576caed02c12a961e08aa495eb17143ce4af383420dc41ba8ad3834a2b4a578c3d506b12bbe12a83d106a92bb64e1883695d7135c30d4ae989c2152430d4ae78f3a2b96518895095c70f341e7808495c309d410c827695bf16043004add877e0d6256dca150a092b66189827495af0c6c11d827695ab28541a14ad385d60212568c23504e520d64aa8834959f29c41a24acd86361b7c3a74acb8c22186c0d381fe95930f741ac4ac784b209ca562c70f0f592b0e1a287e58fca21b2455c92d11552b061cc83ea957f111c29847e58fca28ea55ec76715771b143be4ab98eda1dfa55bc5070ea61dfa55ac93b12b12ace20681a508092ac6119830b049e09c2557c25106b52ab6196834095570f2c3d64aa993a218fa553c2bf058212ec0384aa587860212551c90f1276236254cc25515312a861288354953f24144ad4a9d85ca2a6e0d2808495330f1c1aa4a978622095413a483b8fe220ea54ac8d512aa24d2431c93b10c52a4e18880849523190c547c935121725544854a8d84ee09d410c82409517242c3f289350e752a263f288ff0c012a1e2418481095210ea542c58314792a0e2c48166950313c42824a7f8bba14ba53ec58f0f0129ee223866c94f3205c53bc94f1059217e4aa885e90c321844374a758eae1412430c94b10c128f63008983947a23524bac975062e0c6c4c1497592ea0c944bb4a7387d60cee19d8a71937a2252537c547018604ba536c23b04d929ae4a7885494d313842414a678a8e2632486c94b121929963f388d70a11298e192874694c319343cd4a5f8a82264252ec3250e99296e329879a909f24b44274a35946a0fb252cc79914af28c447e4a55835a055a529c3af0f3929461a68a4f8222293643b8961103d292e37e86f7149301f42448807129e22ea523c35706b606bc0824a4593ca0fd2521c89b120724144814a418bf628fe4a98a3d92aa23fa51dc89507e928e64f18934946f28c44994a358f36288e511895e9233252c48c48818fe22202519c583039e17ea518c96112bd28be48c894b12c928b634086689457259443dc94b10f528a612c866c944f146c512c96511c7252c4714a2392c2224a510c7f110e9287e0898a1d90da286e4aa8820927f1d743bf893f143325844a84a17942e255c3f3886f11ae0cf431b8500942f1dfc3c187550c6a18cc19e8501142b27bc4394a138b1e1dfa508c22104ed283e0fc8084941b24fc3ae4a0b864a07942054a0980fa00f4402894d0fe9281e03382c8940b22b4407c07d0fc6203a501c5890bf5280603380ae93ff08ac19e49fd81de02fa4b6c04b12d927ee10e825e93f3090c13849f7864e012c13a49f583aa0fba4f9c32f0f020cfc4f8c9c312ad27be3f688da93db0cbc19f49eb85920b1410d829e93cf07544f349e993ca0fba4f3c3ef0efe279644a89e392aa254a4f0c4e70c2d277e484891592c224524eec89313b7258443b49d98d160c9c13b80a70e9d275e4a5889693ab001c03e87d5129e201a400c16702c6018409c88010fb3001c3ebc7d90fad274e31e89d190e2273e49d890e939b0cbc19e49cb865a0cfa44ec7f1113927264aa88d4938f01fc04083de938b001c24487d7129222f24e1c7e710dd27063b6877c937f139c193874c8fc3001c3f187e0937b255443649bb86361d1a4dcc07d061226de402894d10cd26d60f981e3010926ce38987ac93631ea43a549af8d0a096413a49ad8eb20d2a4d5c2490dfa19622c3c4c50b0e18024d4c5770b8217ea4d3c30107d9) (ReplayFast.packedGroup 6 0x251e19688f9067e25164de887892870de41b683fd058925062eb856e92770f541bb4939809a1394057492d86620ccc3ec492784d60d5a477c8ef06e124961ea836e92470104057490586f20c3418e89049243187c506491b8c422832482caa5010a051c1b948f9865a0d3247bc32d069523be0aa800e908b30043ec8845117a1b0c11848918eda2cca42dc89110b5214e44888529067224441948039122200a3fdc8910ff5122647c848880fb23e403e400791f2001a476c8f911ed1f6e49687da909b252442648479292211a40cc949103122a64a488a891d7253c57f47d5929e1f52451c94f11dd227e4a788a28fff253c3ff47ef929a1fba424c94d109120ae4a6882a833f227c0cf40b7913e02da00ec89f0039219644f8864918b252c46248b3929622ca460c955118120164aa8804910b25544424813920a204a406c9051019239e48288e6916f241445b4815927620523efc93b0fbd234649d8938919f24ec48d48b5927622d2421c9611085159e4b08566842f258410b480992c220223aec9450eb9231e4a3875c918b250c3ae48c192821d72350c9230d41210e49086a0907b249c3504815924a1a822b3c8eb0acd204e476856689f7234427d4811919e13ea253c8c5094d203646384a68913230424442179086085a0cfc83d033d02de40a80b69013204405b4805902602da03ec80d00f91fbe402807c8fd3202403e401d8fde00723efc7e90039001e3ef80068fb71f6c0034bc988222f2258fc37f163d30363478c0c996f1a046254b478a8e2d1a5b7c6d516dd2c4619a8b1095af1a2c56b4c0f8d0a303a65ac3d50f6527ee17489fa982b0bb460a4cb387961ef42054b258df62c92658cbc10efd32be27880e10a352f2e2238bca983f206c405c80b00f92cee0038b3b102d22362c78c1e877322341dc42f584ae0bd23eac7d5000d32b64af89ec995701041364ca9910a25544b1429185220b02653cab9026a2574652c3671113227c4444ca386ce21ac441c96111052a760548a9c994303fc1ac47d1800e08c43e8894d1089313e2ee84e10a7a18425e2c581189e2f1264fc14b06e128364b08a0c861f0c841878084993b0a2c1b74c9b851e0dba64cc291043d325e18c80848faf04fc00387d7105d24ae27186129177122438288bb129e24aa64ac2211559324e022813090ab012c61481330972009403a482d929e20b442a813f000a0a1a648c10106b12ef65de833e991f12dc25c82c4991b1dfc645c9f1068932262ee87b2990f1c4c3a54c8589e2320e5db877e990303e42964c7f86fe31aa63ec70b0f5931ee25584b70e952c361bf8b0c98f31b6c3244c77809604a263ac15706e131ce345874e98e317342e58a4898df31bc03e44518bee114428c4c6f900a253441f4c6d8db6312a635c29306dd31a638a87ac98cf03dc2ef852c98cb1d9c3bf4533888e14ca1ddc3bb111b223403e480b925a202a500c31f03e22802631c5c5180931862b58370940313945004c5f8dc21d2a62ec6830e1e1d3262dc1b7081116ee0ad85ba98b3013c0574c578e163156368874a98a7111c2954875913e21d419e4c51835e02fa627c7530ef53136079852e989708ec3244c4985020d92623c4f10a05311625884b70c91310e176837690df1d9c4374c418e9a1d3c25b86a3092130fe01580d2987b06bc0424c3b8ad214aa61cc4b1095611ea61bc0d706b930d602881329867101c20681af152530c61e483c701091f9e5e787e7067930be1918a92985b0f6c1ee8084985703e40984c29809602ba60dcc1b0c81309e278851c8b7b132439d45b98b7a122c2dc4c2586ae095404280f506b1308e12c835c984309641ad4c1f90de0cfa60ec0d70a5d2cbe192840a90df21bc597877e9837103c2424c1981ae305e2df852e982b1a9c14d4c138466094c147821e9823052c0c04c0f84ae1c443344c0d864e302e027827498130d4c13a4c0789ee170428c4c058ece1e72601c06703d6061a600c94d0fa2001a452c94911492ffe2c0878297fb0b3c3994bfb81c2044a5fcc05104e92fde3aa83408ff325243fc48db91b624144ad878295131c3c33349539512254a5fac31708092fce48a895097e313c45f7c33f17db28542814beb8eda2fa62c4877e9187230c2444be7867e286e50e810c90db160408b8a1b10d92f963f583f497c70a6c1bb4be1822e2f7e50e833e97bb0cb41a74bdb8b3a15ba5ecc5a70a86143a5eacbd504aa0d6a5ebc25506ad2f5604281a506b12f4e2c084f10eda2f465e28b150efd2f3e3aa87590f022f36487863c979701442404bc98cf2105c5e3865b0cae091c37b89c4978f188c31289c4978b16042814bc3888e199a5e0c7530a052e4e06e80d913a9235620a8b9290db21b446a8bbf86822ef63ad8502977716fc29a4bb98f022ede58a8502976b243431d4bb38efa2ec651c873a975f03841a64bad887e196a5d5c251148d26de18e830d01090c1e18389b700f92ea6487863a956b0724300490f956a243a54fc9011739209e54f882690531ae43be48239296208a3f8c7f11051201e403807c90ef287408b47f390ee1fcc5d3c89307dd2e9621f8ba38c3a195a528c1c714a12e8612c8356973f290c3004b9d899218025cdc0ff06b522f645e84889733071c1f74a3d947a2e0a5cbca1b11a92e5627885009727187431d4b9181f2)) (q (ReplayFast.packedGroup 6 0x382428f4e5b918e283451088d312a20d0c28386390f0139664db8404949f293c47c4e578a6214ac0d880b90205389e71389f49cab12c421d4e2d99de1d4432b487f90fe21ec47389651c59260e4c185fa944f0d5c1ad839701ae289c3cf4e538fde1ff402f4e518266393e05c81069c9b13242ff4e4b9306140271ec76f1c79392637f879e9c8f13c428c4e45874e0bf41f94d358d5a34d2721c4191259390606b81309c7f1bec677879f0ede337271ec771149138ee2e28cdd140a104c2304e398eae195a71bc7710f31334e2678cd29423284431f4e3581c22ebc3ad851a9c671d5c3204e3185ae2d6a717c74f0e8a0b9c38f4e2d8a361d4c57a4bdf97be0442715c1cf1c530fd4713ca71067d38964e485029c47195c48e891911ce259428c8db38ea6372a06ac4c901a928f650a8b8281ab07242c18a3c819f033c00480d49527388c6d98c3103c22a4c2024e2383e23886191840c949b0d3c52681129c3f17d428f4e1d8b06386e27885030a3238664e488e09c2f239c4394e15937a0cfa709caa30a0138461158344972f071c2818b970221383e506886a9c1b146c68181109c1707240884e0991ce24726e8cdd10f5508de11b823f001d381e1bb836f06f6055a702c8c512ad380e4ee88f69c030e8c6ffc1c307dd37f650a833e9bf707545f04df991a222626d4c58f176e36a26fbc3ef1beb29c44f64df385de0bc43d647eb95860fd400987ea9bdb0ba46f64df19bc2045c41089bd13920d0400d85049bdf08bc1a04de1802600546f04dbd975e36f46574ded843a0a6a189c327062537ae113822f1af137a60e381111bc620826f3c3a5128d379619683a50699378e4de89c9164d378656d83409bbf058c0b3819500c21ffc4034ddd8346040a6edc4e1090921f6467887c84bb30c41ab835904ba2d426ecc4f709f227126ebc0df01b6275262fc32109be317a6eac7bb07aa31f2522ca450f0528de3cc8a370e61374e59a8a3994721cca6e8c6f50cad373e18f8385081137364e789590ef9372e2e287989b931df451c87309b8f27c419e4dc58c761d5c2804dc386ce02cc6e0c36506ce1a6409f8833118536fe27985791b5e1dfa6dec8e710fd296652c85f69b7703fc55f4a658b0229943bd4db9916a236256fc4cf03a62b7a6dbc1370372058a6dac4c903922b7a525c73b0e66133c2628a4a9b6730c420349e78b02279a6d8c3ad07561fa2532ca6512ad36be4ab88d70a01281e18e8a069b5b16fc6024dab831a066c2fd4da7873a369c1f74da98eda284a6d3c18b06cd369616988ba9b47187c31d4da18c4628326bec33501ba35f26cfc7570cb5367638587aa9b3722f431087d89a8723ac6b68d431491366612d86689b1336242014d978d2a2922494c3af0f351b2e3658489125136560e883f4917f1be43cd4593917e164a6c9c19306cd36462c586bf0ef5363e10c83569b1b00e408b4d8b8dee195a6c4ca071861361e0e887e89b0b1d4c3ba87771b0735644614d818d3a0a1a6bfc06f097935f61d6834c9a7f349c69f86bb11d535ee1e583589af31aec356863911861f846bbc4f50a0935d62df879c9ae7136c30b4d7189c2185a6b7c3970f5935b61db83b5100d35ae49688bc9ad3074408b4d67839a18026b2c1cf07dd358e6a585031ac3356447849938f6e1ed44c94d5f892e1254284491b91861f4c3f088a10672246c2104d5d9ab223aa6adc4c50afe17da6acc503093a1412478c7dd11e216526abc01b1aab1f544254d539a96173a6a8c4f31419353e0df839d07dd35360df819b0221352e27985570a052cee59d80ec9a93063c0c8879c9a8f31bc0ed4d218ee617246904d458ee60ec46a1c6ff0f353506282841d0fa934fe6938643083623aa69ec1670a12015420780309a771bd43344d3992ce233c32b4d37918a259269ac6bb117934ce1cf8cfa9a630e1c68c4d2f99de0e5c2014d2d8b7e34ae37d87989a5302ec0684d278d5a187c31e4d2581ae0442691c4f30ae6140a690c3b30f39347e09a85bf0add347651b87329a3700cc08b4b99873e2e6268cc40d080e0f244db4c37848630da68bc9ed073e344a68ac7e513d9344e53883ee9a2322a449684410682195c46788709a1f0e9c1d487e89a1b244c31f4d0b939e18f2684c773073e2bd2683c0b9020934162788b8b0a36340e46f881e9a032a3c3994cff8b06140a67ec77315e933ee3b98cee99f31e6467bca250a3133d620a863e99e715cc2bf88c28983132c2608cdc99e3240c3004cef8df61e6a676c7e91152110a5c7c0e109e221ac43988df13ae27bc5c74ceb8c3a196a5c7ccaf171e140a674c027030d339e25f873a99cb1d7c4cc4ce3835606cc2b74ce1870e337e36f878e928b25141a04cdd8b861724524421784fa189410b480989ea03644044cdb89ea140a515ca2b0f353366013800e99af1af45c64825916a209266ac0d71621334e2628a4899a3001c42c8286999f02cc53cc13f14f203aa666c8f50b9d332e5d78caf072e16fc3d74cc984f62752663c4170a11331643f88e70a392816502844499870c0439d47eb8fd6045a660c589039e058a65fc1a9017a041a65ec37f00ce0afa65dc4e70f76186a65cc2fd0d5e2922599c4e70f761d3a57fc37f140d258640788fa92ab0a3c1198251043d253e1df8379129b0c5c201494b98d612424a4c0bb06e1) (ReplayFast.packedGroup 6 0xf441ab4fbb920639327dcc3890b661e3a7dbc22b0d7a3d125fac38717e93ed6191804104ed3ece16482c306f20a7a711c6790df6388a572cae519f53ec612986689f5f0be47924ceb8cee33aa5d5c00d17553eb614088429f57237c28c4d759aea14d27d4c0ff0a6933d633b861d19e9132e26581d70c013e9e26585fe9f4b0dfc0a58184975b19dc30e8bac9f473c0474a4fa1882610644e24f9f86b606bc1ab4f9d836614d27cdc7670f313e6637b82810d4136e620a84c91b722e0a7cbc8e712213e5643e83509f271af41158b191e893e4621f80e11cba195a7c7c3970f5d3e363c0895711ae24346e24f8b8b3615ba732c5811cca235255bc9c913c62ada7c4c42d0061254e26481c90b12254a7c3cf2312753e1612a83db06ad3e0e3a887530cb6382428e4f818d72187432d8917123a278c473877d0ea614727bfc6b91b9a3d2a7bec26f004209d27bdc31900823de611c82769b3f367c28e4f77809210ac23f4f5b9eb6320a7bac6c116693dce20784bf006611fa791c0bd1e453d5e19785811ead3a8637d86b90cea3a84399839712660d5c48a82431e653dc6108824a9edf0e9c381879a9edb01247b5c23d04ed38960e785831c493a863b386b91d413d9e33a8f669ed30ebc67e4f678d72374a46dc8db0a053d962c78c829ec71dcc68483351a6d3d86259843a9ebf1bd43354f5989e217147ac86fb0486289a757c6b91d5e3d2a7aec37b1d96100a7adc75b1ead3d6637d8f331b66246406b896506b20e5c5a04f579e360d0a7aac3af19f53d4e4ab8abc9ea30bac14d4f4f877e101279cc7670b8a3ce27a6c3cd13653d2e35c8f449e9335b44038f478b921e727a2c61d0cea18f2712ce250bf53d0e355874e9e831d9c2e28f411b961cac3928e6a9e83258c4b489e312061dec39685f69e7f1ae43b38f3e9d3f3a7c4694f3f9e6e1dea798cc311e62021279ec08515c6102c0d387ae9e771a8c38f4f398b1207245204f378df6254448a8f329b67171437d8f33123a246447389651b66146a79ac335075e0d42799c61d0cea1962798c0fb06b13cbe02882769e5b013c13b4f2b99a63ca639588429e4f075c1f48365041a0b344ea4f25901620c4524813f0eea0d9a791c1a902093c8601b8116850722f414187e89e3f17643d746638cc6112a2b3ca3111be1d9c2e585670a4230140ca80e89e3b008c21d4bb786861d6c5db8b0e9e3721cc4e189ef12ae32c278cc26f014a09ca78bc1cf0b8a3c4a78ac1cf1e271d9c788c58914812fa63b38be89e1f08f411a800e9e1b392c2fb4d1d8ece1ae433d8d1d0df21bfc3be8e6d12a2130c2668a3118e21e72711c43f0b8a388c3a8875719f13c2e3e18a5c96af06845ab4f098dba1b3c248466f8d0e111c3374f0785d60bbc10f4f05817615ba148c6d105213c0e5e0877a9e031da4359877c9dff14143ab863a9dfb18e46bc84f30a093bee121826c9df303c41ad4ef7899217da6cdc61f1b353bd61918311186202141aec0f506b93bce0788a6e9de303e429d85309ddf1ee43d74eed979a2af274dc57d1d353bae3aa877c8aef15dc2e185f69dd33004450841e9a4b0964692835e9dcf03d40984ee58e1e19a2771c133034604ba770c25904ea04cc09781a306253b7e16886010bf602640ce87e89dbb0b4c16786589db710542824ac58f6a2b12741c22f1d053b6619e87590c7d3b5e11387d8861308ac1844ed585920afc368829e9d9707c47654ed38e122f0a768c7090cd13b3e18d8b749d9b03ec1ae4ecb83c20212764c5390a553b1e36d823b196e0b240148763096a10d2762c09101261cea761c3cb080e101474088b89d8317743dd87aa9d7f013c23f495392a61e0a689cae50f35042e0858d13067d3af612188f69d7728847424eb990f2276c4f1889307de32e61d083a3101e1fbc4338cb90aea161473c88c306123ade3b486b70ef932e63f788670efe1e0c3b4876b1972292436483089d6b07541fa4ea18cea3a82759c6b916693ac62c08bec9d5f243c59a4a1f81c20cb450f833e9d5b03844a34eab980a288e51189f49d530c1465cc6bf19713a9e47985d09d4b105c282487d90fa196a52bc79d14ae17ea68ecd1d0f353a8e2bc8a489d4333bc37d8d1c945719b433382430dea28ac47b4e9f9462372a5d4c7830eae2ea274ec5751d371dac3bf4e998b0a3a5e35f87829d2b1dfc3be84a30aea22f2749c76710f221ec4f189650efe17cc6024bb18e762ec45d9893d0aea16143b4889d1d230fb41fa8e010742075c5244a2f8df628ba747c5c70b822922746c8cf11b13a2e06b835a9ba316fc6e84a1b94360d12744c1c710ef21dc1a24e878b4e1852742c7e91d0724b419f4e8183460d6272cc1f103c230c472c4bb197621e0a5f6cbed12ba255c51088d717792fb6587877f067e1d4c5f64e7f8486197a73ec0ab08f939ee1d383a9149139de3578e769cf30bf465c8a491cef1da43be4e75860a0bf406f8b5a9ce71bfc37c8a4897a313c42c08bd0948329043bf4e718392280a6dccdb908d139be45b84689c4b389447f4e6d8d7219ec5d94a3f947e1e0a517ccef145e19725f9c6b9174a2fcc59a4e6b8ef628fc2fb4e698a5e0d6c17781b307c12e8e33a86fb17452c9633a8b24974b1bec5d24e67937a0d12732c90f0f05398e2e285c716b5398623e840f0c75397e38786709cbb))) (q (q (ReplayFast.packedGroup 6 0x3a888c6f521f5443e3a280ad0e8d44363b1898c84b7096c336510b985a3092568c25115a1442611e8063006100fe01f81329e4f070c7935107809a021251cca390ef9324e0228c93025e2a74015826c9ebf090c21e8f5e9b5f36bc63251059942003a881c4dd092144061e587aea1ff3c7c24850fd8f6e1eaa87dc671166e19a287cc76313313f360628fcca1ef1c5433850f58daa1242879c6e71f021242878c38915253b0e3dc8ec2a1df02140a390dca1db16842d98490a1d71b9c24850e98db21242873c9d10c8143961ea835ea1c71df4870c7632095437e0c081850346027410250dd87060dc2575c5a30a862baa86dc4d30bed4366007842d8b6210b286bc70f1d81433627090cc98a714f462950d5a0b60cf2869c4db092141ce4c885dd20e543462d490cf8b321242866c70f0d061d12865c4290a1d432636e84d90e89431e61687af0f5a179c862c7130109396672c8d189d873b0c5554d0b90e21aac68550c384860e5c1aa50c19e460dc285fc3011d69274e73b8a48885f274c19e423f8dca08fa216c0cd085a143a11fc23f085e192285ec97915ef32ac57b800ea17732ac00750b99e1e2daa85bc227108942d63618592a1671a1482550b1942a3b6a857c9cf0c7538a61808e28a15b029c056827490df21bc19e50ab8b363e02854c43d08c9429e215800e8f9b1f343c7433b86760fd233fc99b1322262433f8998a14b17ec24b85fea1470e7c1f7487f8b8a21fa850c8d5151e1cc284fc4110a01427633c843f01c238e284dc84d1a1d4266207847e902b1be440a509783ae425618283f49acf133c6b3509383da2532844d0890efd424637d8dd2a11f0c043608dd2a11b014c136508b887e1462844c36707da421e2ae8ea8a10b378c4b1508380da0612840c6bf20ff16443c1507d8d821df283dc1ed080541e63a98d2a962b105435c8501162a1dea83bc0d70a3d41d62d683830f1d41ce29b852aa0e3075c407501b8472406a837c239004a0b2281ec335207941b629d852aa0d70bfc5245069865a0e941a5506791d60be417f880690c321841544a8b8cf61324545506586023402831c32d1f25340635e8fb70cea3402830cf9f1f7a021282fc199022140c68188f44a0bb29c44e5505b90e2270c4e7895716cd416612d8356a0af258c3cd4bbf8b021dec4ae89571442235c5df4a1d943a044282ac9570eb2243431e505393b628c46f2905198321e72827c2e70e39411660087f499370dfc8228c9aa09b0b1415f86ab044218f2825c999133a1ae44d150499462318a822d04505ca41240d58c96a0930a3c1bf8374a08f0cb45d75045851e0dfc1198cbd06ea3c1c0d58084920b0b9448283e2a0871ae43214eeb9dd60cfa820c1c7158540fe4d289950f76267281ec3af069540ee4de89e320732c3c19f5037943a0d1277ecdef1dfa0d0281ac7710b861e6439185f6a0670f041b950318df63402817c74d095a1d1a816c22912593d4e4e18f52a0571b34385874aa05316048075027829e060a812c5810a11408e362822b16920d12810c32f13fd407e1928408a03b1b3c3c7501b80da0b2280cc07d125d405e1e0829706dd40564e489e31e05404e4e48bbea0230c94206500f8d8a08ac806c76d139a27c43c0500b85160afa61ec14f06e11a96352836e814b103420382e5014a30f2804c22f1089401e405881b01d9401636190038b0a1e0a158cb7509be0ac2800c7671e022cd43bf86c30aea2922642c58f190931be7cf8357043e0bac1f041d998de076269dc2431a753ffe19683a51c4d3ff614986d10e121aa27fdc58317e13fe635283769f03053c2b74ec78cea3e02379c31b1d8d11462c087670efe25445188dcb11be13c42e2851912ae235c280895b1206114457a82df165606642fd85f7012e1fa44548443092a1fbc46486fb09a51bae375848d0de539e61828e788acf13dc2b34ee18d0a3b826dcc67b1b71399633b8e649cb30e1472c4ba58cea2e921eec3dd1d013b3e3708ece9b7f1dac6df42178672085a404c337101132ae18c8caa91ab19dc46a4f778d1a3dda7b6c68d1ed93d363de8f4c940f0e145034af380fe2bca769c6831da533863e18ce09fef052c0074ff587da0fd41cd81d70fd13fce2a48dda9b1713cc27a87e1115a230c2208d8a928b0cb44a2834e9fe32ebc44088c6972f163c5cb4fef8ad217b27f6c61d09e210fc20a865b1d1b3a342824feb89e2187433b84150c7e24444f785049fd328344844fe785260dd27f2c399128d33c625f8cf09fc7038470547f38fe623da7f0c9f10f053f7e03f804b020e04c27eec5970b4612427edc419045e18fa7a8c8fb0ba13cae3968f2a856b12a427642b38c3a19dc31e42b180ca0024017802105660ac415a8371015e12f40b6815691df0ddc0d48e0682ab05540068009091e23bc7a883749fb319e421f8e389faf025c04a87369b130e146c44e3991be245471c851c9fab1d7c4d14fd384b23f127e8c68d1f7e3f3e1918f2c9f9b03340074fcb877e0d5a7e4c761134532ae11c8caa88e714d4239852e9f8f3df41378233001d29ee12c868714f53f16340866c9c7719ec26487670d721dec735895712b2256c2e488b311a2240c39886010df21bfc0e98e3a9f871d9c35c85850aea39cc51b4efd844e3bf27e0c6bd1f6e2a3c5824fbf986232440424fbd84aa) (ReplayFast.packedGroup 6 0x21e460e88f8a2d721fc47c4f5f93b6237c5188f5ea29f39cc71e879a9c9713c427a80ea99bf0e2c66f4a5794ae17ec3a98e4aa28f06ac0ab4f5f91ee455c7af879e99b30e0c060814b193e0dd4149828b19b205f40c0806f0b421242859c14b1fce1242857c4f517dd420e82e83eea0f310f432d4a87950e00bc2405071818e420a7e2c0930c013e9e06091469e2b070c8384e8d93d231926e1c029086d33660d283e29927025c0ec4c1791b21d448574b81812a453a2dac06d030e05f4018856b0b690f8607c9167155e0f820b7c16f134911ae189832701ea2f54773416f82de265214bd0790a3505be4c2816f052e268c3b38c1704b2324c1ad899101ea11445c0898d12c6278c59a8c6517d215c44b980c90a1e43ec66c8b37089211ac13a88b9026533667e290b30cd9305e4d1899b182e11344c885c519b23c544b94cd99346336406b8451131a03242e28dc30266012c0288989184a10fc1cb851f144a318a6e1c9a319b203d407880d708a226342e281eb010a3ef44c08d0912c625a44f188e7166a147c3b1904b087e45ec4c44cd988a223144c64c1781f245ac66c897317d225445188c1718092316064812d19d22f521f0ca6f22f905be4c282971b86324c0b787611189081e3408f0f158d05be14b8dc31926096487d8f9f06ae0bcc04283e1009607ac1c191130266081c38e87cd0d4e05bc1ba4c9384b203e45cd8c23155e324c0074dc3852e1d846e18973118a263407c852f19b245c26e1c761131a1d7c4cc899b22d611344c88f59133a3e9c028868f1b863a345434fa7931a3d644ce89891f4e3fac7de838322f1370e6e18130a2d7459c060916aa2f701448bd50658df641928bdc68f06262d1c8bd517f80a2109c3468480a14f2664346848115a2429a8bac68f22e945f6065800ea2f72b8400751718b7e45c28bcc22104562c2c1898979010a1b7c57f516f80a21a345688483090210ac00780f1026202ac5ea48c593221714462516b81f245bc8b34fa7931226347d38980a0ef0cbc8b5442f8eaa1d442174aef91be41dc5774e5d975a10fc72e5177a076258a8bac4e5090545ce0cc851a9cd303e47348358a2cf03e4097812d01462f528a7c0990bfd45362148030918b45344b94887918a221a88ec74d13390a5e14b89a4a18708cc136909f8616325a746c0f500a20c4c13a827706a600842728c24974b13c420a8e8d174905160a280be9f4f342421f896911ce455a7cdc25504d90a5e14b899497771f54425824a95df28c45774297852e2612577c8df122a14643a987570f3a430c32d4a27808a031c5dd4297944e0a5c4cd898d14ce14ec4c48991087e171457780d70a3e238446f88e313c623f44b2916713461d9c59a8c65180a3e6c7b784a30aea0ea47d34aef931a14ec4c885c5144e266c5338989087e44ec4d187671e2a25cc84f896b12c625a444489e311ce2cd4632851f180e1464251875b15de26041cf8d9295df03246748aef06b20f4c042509f8b8a427c6025117810e30927d3c7011492075c7d3509f872e0d627cec7010fc533a602581eb02510a5e51382971336268c3b3858108a231944c88a5f12a2255c4ad80f90896262451888d71206132c66c8c051aea427c8b94cd9872e2dea5ddc1291273077c88e429789fa289c5dd80511f3a035c07880f5023a04844cd8a5f0b8a4534595897311be238c47e89651a1226041c18939010a09541e8836f052a0b8414b800f04da43b467449398b8a021c49c899d168234ac6ad911692730144347831312722b8466c8276a22f1dbc3b88e7a9f3b2eec02884fd14be17148a6897306b6453c12891169aeb1d4c6ba4bbb944e3e7427e854b01f2112c1ac839712e62eec8b851738f363dbc3808cdca2e3160c0e78a570ea638927cec4fd0a9603e47ce80c122df031c1ad916d84a2003a7cec4fd0a96112c07c835906b6453c177812900963e740424e138c3a1054709863ea0af188c38088c120ad452e2c7914aa2d7383c4e651699ff61d545e84bbd937a27245de51678ec2152a8b2cc030109458e40d80e8a2c30e0c1af821d06dd457e2c18c46970309645c08af4a2bb06ec0e587e8a2b717ec852857311d545661d48dfea2af171472351558dce1f328a9c33301d144462f58534a0933c9c1f64f41838617ea513c259144e14ec2a38991089226247e28f411f870964342866c9e8326644ca89a50b8a26144ce84c90cf63f243b38e6d0d720c147a08b351f8625441d49048953f235c54f4a2784b22db44c68995132213c44d285c504b2444451351518ece32128a7c1211b8545364c684f11c49452e3b3888d0eb6320a6e1c1eb17a9364e6c98dc280430084017847ea2932d74885514781e62c028a2c465165200ea8a1c71907b61eca8a0c4bf08c144fe2728c5ca27b0dec4c04ef584b23bd289dc761131944e60fb8c3106b144de194874ea26b096477a8274979b2f343be45b5896216d2899c04b026144c60fb81e5010944be07c8adc93771a144dd512d92f21b843688490a2571b643668490a253178c3d551278d0a266a892d0ed12e53c362128490988b105478640238c92008c21a8c450952184a891c6e50da61242890c12d026603dc0258084a23f0e8417e83eca23b07ac042511b800e24ba88cc1eb222f04a488ac0c70182003a889c313135d20766558319103a)) (q (ReplayFast.packedGroup 6 0x40ec19f85791ad546563b383451586270c0e8895718ca364473b8ea2a31f27b41cf89c3112e269a816c33f205a0d128c1c8dd14422ab28c0c6d505260b02813c5a1204d458616789b8a2b3106c28450dd8afe13143005013937a404a076c98d01da2654838ceb113451f362788a0c8563096451640ed80f625bc4ca898d03aa345c4c080ed0ae2160c2bf857312e61d7c4cc87cd044208ac4bc82b116173ffc4bd42b1932a07541588b0d072e41c41f78e270b7e224c5188b208f9b26540ea8d17130225cc1c1875f13320d14561887310e2270c4eb8863112e2e2c08b915913ea035c0488397074a0e9c64f897b14920ac48b0836f12f2003c13c86b50022394c15642b1961a0e0c5858c9b193e31fc86e836f001e053c24886e70f9a0c3c158516b883a14128aac75b06620ccc76d90f38faa1fdc01e40ed80f625bc4ca898d03aa2ef444a882111fe45644fa83f5171617ec1d28edf0b8a206407690af866642ba838c06706322dbc57f90ed21e5419e3f088faa0931dc42e1879c80f701ec4d24fa7905e050a7afce0120ce3a427a9c9ff0d8a3f826fecdfd1aed2aa65548aac8a2b1d9c1d289db1462296c47c851518093cd66548b229e4f1d9c8c58a5b865a0e944ed8a31141a296c8344a61874a276c5188a6120d13c360dd8d3a9c5b1bec48a8a311c593a4e119825304e134ce699896b14420cfa661c7531ab238f203dc99500f6261227dcf5313fd05be3f084fa80f73c340b78cc300f605bc7868f2712f60e9419689a318320e944498951169645641f7876303ae3a4c4cc9069059e4002793c53b198725ec1d289a319862642786c76100f534ee3f48e830689330e6318a7992d616d651089ca80f701ec4c640b39a761e6a03dc5b500f605bc0598984898f04bc06b8f3481670424661897b074a131c53c918d06fe02ca622c2f707d916d603d816f130a25ec7938f0d12f60e940848511134625cc2c08f5f065a02cc632886f188a25741108045018e16d444e8b4e9ebf04242634f41865a2232793c3a523193c364c88cc388a2268a263c9a308a2131a059c9a30ece16043bf898101662542263c9a30b02131a622cfa71936003a60fc03b08d12cb633d86bd0992330a56dc8c300261f8203dc98d00f62612545c14f0b4215ba0d6c20b049901ee03d918302120e940d6838b14f346344b941ad874a06b42c18973070626043b9918b14622bd405941ad898e06b44bc44c7a31e25e203dd183074a05bc196918d12e601ec4c884f122d6039407381ad12f21d7c4cc8a57098e21ac44988d30a0615c42bf857315b62cb44c044c78ebe266427885c523060e940b789db11be28c483491570f3a1e7c67e86550ede1dc416e8981098e3c3456d89890ae231120d6c5c5074a462c4ed88df14623d7c83491570f3e19544cd86810d0e1a144cc898915162672059c773065a0e944ed8883146237941b38d210f3a02cc2b08a7880f7460c1d2918d12e63c9c0b78109183e25e43af807b0ae206b44358adb19a727b44c04b2d8ee6366c443904895b71d7c7868c9b19b2003c0228239018e01b401884331d9e45520d6c16f13b6379406b8cd30ee6260464d8cd90359295e20e8adb1bdd06b60079071035a14ba03dc99912f214441d2918d12e60cb48c3807b10d6224c45788d311fa336c7a08b2d10f2295c4428f0d20922602596c3a51bca2cb48344f418b923d02824c773214641244e64a5793322e0c4c4407b865a26648c389790a220e948c6897313b628c46f2906900f6241c47f8901113a28844e488b319b62cb42e481c31a42295c4c084151e1a2622596c10901d6205c40d88190faa22ac122820b048e1fa44e6844503ae2cb44c083f31e1a02644c4841508c501ee4ed90691bca28c41968999230e04248c0807aa30f10746f78a150a11460619690ae80f736ac06b851100f6461c12384cb13362afc4c44c1f8a220e943af899904562ab443588731386276c51889ef112e37941f683ef1c02307c17f82f909ea336c6ac9180a31f462c19690af074a276c6f28c1f177a225260fc3ed1c020bfc17c8c1f01d5461e03d80eb048a307a7b1c301173a290c1f84f27931a3c9c4c2407b8fc21f6c3ea881b01d601ec03b8dab1e921dbc6794f27a30e460c196816f074a463c2a58a5f231a13c48b580e501ce25cc3af89991e1a26043b98f631a124654310896b045e1f6444e88891fea3c9c8514f0d8716014464d8cd9001e08e40368b6f21da41c40a780c71e1a00c28cac9cd12be34228c7d1830a821d7c8c7519390f246464de89caa31f26244cc8415074a272c4358873138628c44f78897170614141f785f30ea61e728c6c1cf2105462611c8270a30f26348c18979130a0e948c3854b14be17148c589db11be28c47af906922ae1e7c3439188a31721ac4e54f5f8b8a0e944ed88df14623d7c83491570f3e462632a899aa30f0e94084854113121d7c4cc822b082a2ab443588731386276c4f788971bca41a470083ed05fe0b3c405881b1c961412854c2730cda00cc85451858df63402545c22b0d7a0c045458cd6a30705bc4bd500b8616402a8c0c5f31c7a1e728a3c56918993bde2e28ef6a0a3276c518905111f1414e1b7914706e9334e1d29052898f334c38288bb1262131c4074c1993b628c41a68c19180945ee0e785891d1945e62158648a2e3) (q (ReplayFast.packedGroup 6 0x2cd435586b9209632dc516840f0dea1e6c4b189c9239619fa53cc76712a22574518889d180a1e6c1f781910dfe2c9a482c7cb13ca25e43b391ab0bde1e444b78b6b12f60cb4446897323b62cd46c88c650d56412c2b88579047629e44cd89051302380c3cd896b110222248fd4e038dea1c9451683ed0486380a482c1ef06fe326c88a91c9030206ac1b6890505812dae4b787cb13ca25e48d585ef1a9a2cd4825823b209e2604699899b04b21a047cf8b6b1e32423e1858084a09f31942b88767142625cc4aa837f23fa44541e883d322c935363b3895112ba476c5188f0d19de1e6c4cc82b193361bd415847cb87520e9c1d2839f072e1d9c3c883e70f9646ac2f7898112f635344b791d3133609648478979164e2cd450986ab209625cc516823b06fe31fc8278b1f05912c9e4ae8957113a288446b833f068a425400d8b268cff2a0433f508f87520e9c1808f75232a2574114889d144236547424d4d873e26041d2897b074e0e5c8d58b7b17422644226899b1ece26646a6897912aa47f48478679131215248b751fd8ece284c63289730ae207bc1bf8c7f187a47f4248508f8df625444ae8957122a288446b824a9aaf0dfc8e4424b89e20cfc1a2875906620ccc32c824b1aae14126a6c6fb0ece0c047ba86c1211e25444ae89590cf228c444e88d1131234ac1fa87370a9216fc0db84bf0c31352e6a68d4b1491472664d8c3d06de327c1458293001e26d4248806d239148064a8895d146222743cd872907d9279618089e51ee947fe3b787711ac31d4c6b051fd80de44540c351fb9b260d328fcc18714b701b400744ff8b161b0c3bd410b865a0e943b38bed1396251c43588730216276c5188a5b14c222dc834879b09fe19542324a79874a1d9c53c8ceea10b1e6c2079084a3ef272c8faca15170d47ce3b38eb711d622f4816886b138628c444b8f6f21be0fba8f8d19d082e378a828c3a520a2272a646c767191a32b4677483f874a3c348ed482b827e20ac41f4ea39396270c44b89571d4532363b386fb19de25ac4b1889d13c640ec1f68c8d07dd437e0df90dea12b24b47428d872129426e78688dd12d633bc3aa87530ede1dc419f89c3112e0fb41f7830505fa06ec524841b0b1a141a786c89d14420fb41f7830505fa3c327b3c6fb0d721d9c59a8eaf1ece254418282fd122a28c4592879b04160e9484d51ef909a092a8f6c8cb09a947ae2d486e70f1d47a64a8895d11be28c444e908b1ede1e6c1f7870103a231c2804c8dd11ae28844ab833f068a2cd455e8f0106620ccc8045051a0a221aa8f3c3a5145547963b3886f0efe1d644ab890d0c7d478e0c881d89b0f06fc6c351e186ca477e108824ca3bb26d40c151db8ece25444ae8a31113a1e6c60283ed07de1bfc0c8830503b147660a590b3030132366c8857905fa06fc64651d38df61d9c1cf83a70752474c1828d0f160e475c646cea9060a201c53583011cf223ac4a8895d0c46210c510828506620cfa583c579160e32328e9d1d323af162c5f651d3a3a607448eac3f5112a1fac8cb51d387520e9c8ca86fb0ece343c40788cd160e39ec3578e771ba6256433c88d123a3134439b4b078af21dfc4ae89571442235c19f8b07239f006c4964ea38ece36441d28b4b223e0fbc3bf8e77060a06fc75151cd8a061d5c32c50b38b3616ac85951cb97da162c6f18417232d209e4138110a32f278c73b91969d1b071c7464d33865e34ca8e4c5ab030d426e84d824a9a1b0954130822d8e9a1d3c367871e803b016c1168037003a34328e3c68f06263cb412a826e828b03ec0a24f2d8d1e0c4c7968084a38b02344dc510596ee44128e1ca311ae9373633d8dcca3831ae420a877d12ae235c4868efea22714fc2248fc2823709641ad8f9f0236444a8dfc54900a229a409780f9089911ae2358a8c81df283c099812d009603bc04251bd889a29a2171c68f00a21524139827705c60c4c50780f781ee04c2195c4e3065546ee55e86c512ae243446a51b9809604ca8a9c35b02620954507484f8c3a10fc2788347122a28c4506915319d63dbc198881b109e092a3c9c751122a1e4c57751b7933646d633b8ce4871f0e3c0c347e38b161f8a8a9c4f1068e237c5778a0d184e17348a951078a92283c096813301ea441a6e6c4150d72373482151b38a7e2e423c9c7930cad29a63478a68a3631df44ab890d11aa2662845c4f1211546be2bc877e9fdb19dc7f64f678df63d9a63ac48f18e9382621f8c271c1219728d6cc25009607e4099401f803e00b46ed45638ac613d40a1506b85f241aa86fc1d1100d02ce4ed8a31016640f205fc14b21be02fa8d5c79107ce13f46af51a9866a26028d3c029086928965128b20a34b1b6c3a751a381fe14ba8d0c68b1331323e13c836e98f7323c25c8c7b13d70bb44f54d03984e340c089496192c2173a6b0cd6117812e7e7cf831304d90fce18284cf173e0fca8cfc0151ce6104401e5183911223727e2c2d31371290e52183ee90db160480988ff03a63f1443643b994920ee48c18d22a1b7203c66e88cd21b5357e076898488bb142430081170126357c22e84d3007a1fec466506b9d6e41aa713c22f125a389a8cec9e31d6e465a8cdc7671126225451889e320761e6c59a85790b161c04365822f232d3a362c78e8c95ff2c341908afea33313d45065197937a) (ReplayFast.packedGroup 6 0x8ac4bc831b04e2090c43e88f690c31e441f3896f00f63c9c27889910a7e13d4279832d074a1d9c4cc861d1312306433b8415236246ec4358aa90d6637bc85b48538c96263405d899d0f220f9c4b7807b10a621840288a69089a03e48a9486192de1d9c32589991312112c20a91b123762e4435989911fd608bc1138dfd1b7e2112429c96f13321d9c4c680bb0f220f9c03d85ef0a9214fc4c489910cee10548d8884f087e36fc36186b3115e118459488eb23d920f63b990768d5f1bec3b38915123224cc4b287330e7234ac35786bf099a31c23fcc9a714e22ab2395c7670e562cd43618f01157a0cbc30e8e9b117a21343fc89091fb620f411388451bb204e465288c6907b21ac4e647f9910624545188365175a3dbc7b8472b865e18744a88957110624545188a0d121a0d945d68f6f09f23f6c1088bba8b971d9c602879b1a3a17342e586ff0e560c148a787e908261fe4821822f183d00fe065803e905b0cd44ed8883146240f4591879b05ba1a743e5870510a624c2158c59b09210636361863a81770ac40c680bb130227b468b8773231e0cbc43581c7037e220c5188b2306ce35143cd879d0ac2437c37c882c856306341cf8980831b218441e818d017604243c884fd07ce46ac4b98a9f12f2269c44a82b1137a1dc254fc5ad0706326c54f83e3001e01b45908319061602144da814703050f8e0a58c9f06ea0bac14989b507c6060c86681b300de3c142484b21870608e40369095057e0b2414586e7136a409c2484a9f8b5a0e0c5868a9f03e6019c18c8183030e052c1b680d1005632f2430c3a5072e20f40c691ab12e625ec1c1836f0ebe09e44cc8b21153e25e411586bd10c20d1254fc383187a327c5868c9b1aae31ac18c8a9e96430e0c61e8c9f05ee0c044bc8c9b1aae31ac54fc00f21d641ba41ec18d153e224c44a8a31137a27241a2833f1b22272c3aa875b066225ec41e8b2119de1e6c4cd86f90ebe266476d822f13121f8453d89910b96360a41ec0bb153e22544de833f06621d643aa8d91068a20d444e81c7031a0d841cb8aed12f20e041b7837104f204d40b08163002e16342bd87e10ebe230c4cc86f90d5a20f2576c3a91b22071c816882f1a1e01640b081670af6050a54fc0bb038e0fbc1d483970176071c722818d07ea0c14180897907020dc409a875f133234ec43989d7060a343c05d81c716d625ac46e83a9101e23ec40387ff0ff20c048d585ef074a330c08b8111153e354c8038799215e37f42bd919e953f13c45408d59191a00540308aec8a6714f42994a8b8b062a7a392c53d0895082e2eb8a8a831b1c8453c415f81fe2c0205dcc0302be02ea0aec18d03b102ee39080bb235617bc0ae820b180625ec4c090a307da447c04a87249807082c0ae8721017629e48d5879107ce25ec4b7897303de16b46018979134e22544de8aad04563392601c383180506360c68d4919a71d541a64c0399b2326c40cd11523f11f2e19a877323c240f2105c20b112a26f40ae8771939625ea109ca3113b6065c0c98b210699082e39080bb07da0fbc0dd82fd060a05748d585ef0e4202ec53c897b065a379c4e5915d100e203c435887310e2288440c884d11f6276c51889ef139e392c834820b0e52330c3cd420b94621f2c126875f0416084c4cc8d3f0ee2231a409c4f31025203620d86bb1b891f2e4ed86fb0f9633ba0aec80d02be1c8405d880d02ba46ac2f783ed060a0bf4392c3ef0e4a2602406c96f02ba1c8405d8a79235625cc2d6838318060ac44bc472583b245943b9832f0f3a32a46d3415d8e4238b40ae815f912a26f4669415d8e4238b405d83ed07de06ec04a89810ee60cbc699833f133621ac4398259110628c41b3879b02be04ec0ae86f50e4a1cac7398a2d101a106c4cc516587de0fb404a91e29b1713c46c54d0d84ca34321f9c1d707e5415e3b790569c2719dc7094f998d623e625e5c6871795444e25584ad0f1d44263b391fe9a1b0964686401d883200725f9c67917e540c633a9030a14319e485051078a92444a7ccc7751f313f0633a8fc0a19b0dfc8ec4dfd866637f2859c04122112f2e2a08bcaa1370dfc85950278706409a84ac3812301419602791749d471eec8664c7783ee31da633c53f18cd370e25a8dc29807326c5869115180538b653c80bb12de0ac44bc8a351336426c6724a3592aa09641ad906101e242ea158c9a70602224c44a8a31137a0d1419f822b0eaa28d44cc8cef05613646199833e86570064030424b8202021205dc3a5073e0e5c53c91ab12de26044bd8ba1133602ec4b98383049625e48328ce4849747244aa911481770e5c1cf8981074a25ec5d0899b0df62dec226899114f20e9c8d583e702b636444498895122a26f44e483450442092c33991b71312152402880bb04e6120c13b8255065536461d2897b072e2e844cd8b7b13223644701c30516bf072c1fa40bb80a20e0441c8371141e441c77380bb02ae02145af856d1255364668784f107520e9c6c887551c7a16345f74d9189e2364446e8a211a7633926c8cd590a0614142bd8a490c4632344358a0d125a10746724c8d868a473c19f4b6b944220ec1a2833f02c2005c4964a798cfe268a482c1c702211f2e3cf8e2d0eaa1dc41a685170b9d19fe4ce89050cfe3a8c4bd467f8f962414646899b13ca25e43b3825914f2))))) (q (q (q (ReplayFast.packedGroup 6 0x21ac4e18a31112e30147b783ed07de0254638484f9de2205e07c8c210895159e4b7879107ce01ec00f8545072e0e944bd856712e603248d64567803e1d8c2b347e38df619e432b456793120e5c4b783a512f62dec4c88ba1133610fc4d189990cee083c2be859119163c0454f44a394420d12107cc6523ca21bc4a8841308320cc41998bcf125a1f5435988bd102e159a011c02f001d007e01189a30ebe007a011c01f131a02ec4ce879107ce25bc03d85ef0ece008c344820f0442128c171897b065a22348c8815d912a21e44b18b4b07de23dc04a82cf02b90b8e2a4805114d22b1c171844c8947008c4c680bb133a1e441f3896f00f60e5c1d282a712f5083e4b7879107ce01ec4c680bb133a007c011820f0d1215242f7884f12f60144568800f01e2454a153c54900a22dec5d091bc841f1a24023842b1fe5008e3b3801f131a02ec4ce879107ce25bc03d87e30eae008c1d28f270d16266c51584490a7e4142011c98d0ece1f8c3ac888d0046083c4c4801f017626743c883e712de01ec2f7897b0d162184325862308960a9c46382210ece18a405d88bb166a1dfc35584a30af2192436588bd081e08a46fe87d8854f1f8c4b7879107ce01ec4c680bb133a25ec01188610c461d9c3ac888d12e6083c3ab822113120e5c153897916f608a44c8843f14c215e42c58a9fa22e39ea530cc65215e36bc4a887d90fb6104440d856711791f8e3c883e712de01ec3f1897b074a298429f8a71865a30648c54a61803e263405d899d0fc625ec3458767132211242788f2723ce266a3f1c98d017626743c883e712de01ec430864b08961f8c463d1b313211f8e3f1896f0f220f9c03d898d01762674011886113121d9c00f86290bde13c48a58c830af2162c45d8b35118e25e4365904f20ae0cbc4c048c784523adc15288bd07da24b44608894917725444ae88df146222748458f6f22c91f8e4b7879107ce01ec4c680bb133a008c43089890ece0e5c1cf898116f62644463886b12a2364459a877f209e128c2bc89791d6e08a411189c4854f263405d899d003e1b6c1cf8aff1301008e4c48767003e263405d899d0f220f9c4b7807b0bde0a9c427897b0fc61d64446833d12e621ac4e181ef11be28c444b8957166a1aac34588610c963dbc2258b91132210fc8458c270b7e459406b839702620d541318022909f1d9c1d2832d155a223443589c313b628c444b88f70f3a1e6c16e91648fc70a9c4c48767131a02ec4ce879107ce25bc03d897b10c2192c2258b91132213c421f88bb1bfa36fc6d7858b109e237c51888c72116309c3cd85cd1f3a03a2153c9890ece007c4c680bb133a1e441f3896f00f614fc22482a7133619f443091e712f50a9e4c6879107ce25bc03d853f1322452c3b3801f0c5202ec2f787e30eb2188c312833d10de21ac43889c30af2162c46f8a3110c6225c4ab848921163dbc8b28b3510b231c41cf86cb05120bfc561808b054d1f8e4b7879107ce01ec2f7898d0a7e26442788f2712f610fc8a58767117637f46df884f11be28c44638c2721163dbc3cd91650b9a1c0444a80e90fc62ada463c397087e237c48a8c272116035c3cb8e7f06a922ee21f84f10ece105c42788df141a309c8458331066617343ed9162909f21ac1a247938f2e195a00fc98d017626743c883e712de01ec00f899b0d0a1d943e087930a92138442787450e9a3c24189859903ce2ba23c9c79107ce25bc03d898d017626743b287c1003e266c3428999131221844bd88bb045625e436f8acd1376139c26d87090e2202142488a0f0b32176c30a853f0f2522ee45d896f0f220f9c03d898d017626743b2834510d6276c00f886112f6379406b83a511ee090c4cd8685118e264476886690a5e213c2eb90d2918f25bc3c883e700f6263405d899d003e21844bd899923ee262245dc98d12de1e441f3807b0176267400f886112f60e941a2886b13b623dc121899b0d0a14fc224866c90c3266c342811b220e0964770835b008a03e4078844904b6003a429c76701760e941968aad10de21ac4e185790b16276c518889712ae23dc3cd8b4b1e020b3c45d484f8f821c243888a0f21a2186a235c7c11ffa0e048f5843ba19e1e3a00fc999131a02ec4ce879107ce25bc03d864b0c3a214c4d187c108d625ec427886100a21a3c2708ddb159a103c4bc822b155a21ac43889db139e379432080d70d561d14717848d0e1a10ec507801f025521863c8896f131a02ec4ce864b0c3a213c1f3807b1312112c8db841523ee2aa44c88c670626218243ec3810f1d21861158979131a02ec4ce918b0dbe0e943c883e712de01ec3e089db1462379406b852d0b7e1e743cf87730dea26043a583810c0a1e3a427c3e700f626342a4853f13121e4e8fb899088d7263405d899d0f220f9c4b7807b10a6268c3e089990c96213c3c980510d1e13848df8acd003e11aa3c9c84f12de192c4c68989089646dc20a8b9113223fac21f8793045e089c45788d3228a35dc822484f92de1874325898d0f220f9c03d85490a7e26244c891b7082a10fc3c988af11a624242328b291aee3f6c31f803b044e41123c9c43f0f26213a429c999131a02ec4ce879107ce25bc03d876710a625ec1d28f2709e2264429f886100a21a3c5348ddb087a103c43e8a6110d625445568635166921f630e8aa90442) (ReplayFast.packedGroup 6 0x8e47c445679e26209c2df80d70a6a308c2254551872e007c08589951346266408489910aa23c5c8d58973131a408c4bc842d941e326c2d8806f085a1caa085c9991346262400f810b0397072c4c04515873e1d9c43c89db10f622144f1889312ca0d9c7808b3518ca2e6460285612169072e1cf87671bea0cbc81190a31a9e0fb40e8811b0d72072c17e8b35045e3aec4ae411b93720b4c1668f350f35042e2f789a31332262400f811b12f60e9445d89910216263429b8a70821722ec1d284150216251c4298de31bfa36fc06e822f044e258c3ea9009180a23cc6a9411b9332268c4c4801f023620b44b98515131a169c811897906fe326c58f8839136a3f340c34515803e268c41689730cfe145481189788a2b10545f68de30ae222545a783d28237266428a89a3072e408c4bc811b1336308c60980d701fe003c11c856712e60dfc5078ecf14f2263429b842c8acf255400f411b803e268c4cc902312f20e5c28a85ef1312192c2258567131a14dc29880d701fe046c4b98c9b21b2283a08dcf6720460e9c1d481c7109e071c08d8a1a8acf26647b3899d003e408c4bc8767082a2fb48a591b11bc636fc2b8858b12e61acc41083d31cf606dc6c64515803e268c4c489910892231c4c685cb105a25cc2d385151336408c4bc8a35133a072c1178566946b096434283d30cd61c444da4515803e2644463898d0b9620b44b985a70c3a19dc7b3899d01de25e41bf83d3036e26d428a83d1044227967678a0e87a7326c1bf831b13ca283c1e983d1010a139c03389231fee060a507c37f18fe30f424849e599360dfc0378ecf030608e47fb482d905a1562077c22b01dd172e00f8991118e26340848397204625e42e5899b1846035c791895512e60dfc2d38c7f187a0dcc248828b00de47724aac1c7022220844de87930689172e00f902312f20e5c463898d0bde3d9c4ce85cb12e60dfc2d38c7f193630f42488ecf00de08e4395c00f018a3e922e5c43f0cee187446381c70e5600dc08d82270b95231e20a84f10a0a36fc80448c59f86266a1f1d09b07c513563f788c909a922ee1d28eac904f209c5f448b38c46195a437c9bd13d921860e39082909f1e4c44a882107ea043401c89b88f27089c117822b0f252116370874e8b97187421f86770b9600e4395483f83aa2084088482d844e08bc11581c707de22543c9c9bd13c60cfc59a8f011d360ccc42245678ece1ae42b38b3512a225745188a210f361e7437f85cd1d091cae08b8be1103e1d6c46f89150f2614622e5c3a71bae343c4968bde8acf0c142668e6c83971ae433d8b3520aa435208dc6770c3a03bc7b383a707521d9c01b80391372343c82083450396046c82d4559838e145656783ee884f370c287438f8b8a3aaa171c86b137a28c46d6917082371b0c08d42a789b61b846bf41cb868a24b4707411b8eb6435443786b30ab2164a077c6c51dd9007e00f8761003e1d8c07789a30ece072c4ce811b04421e441f3896f00f62664115897900a21a3c18d827105c6090c4bd83a520d21fcc43c89db10f6278c4498965166a1dfc7808b4b180a1e6c6a486c3012a155c1698a4881df007c3b189a30ece072c4b7879107ce01ec00f854501de26041cf82a712f60e3c4ed8a31105a2c44602851501ae16fc2978990871f21ac4f642a781de26041cf89991312268c0e5899d12de1e441f3807b003e0d1c427838f10c226444b986770e5503be08d8999045625e400f879107ce25bc03d80ef054e266c4b7801f03962674342897b13461d9c3c883e700f615148f3905108910a9e4b7879107ce01ec00f811b133208ac4bc80ef12f6268c3b3896f0f220f9c03d801f0a8a272c828886b0a2a2642077c54512aa083c7de8a0f01de04cc022800e841f030c8be41cb803e1d841078721023608844b7879107ce01ec00f85ef134601443b1899920963d9c59a899b03961a1c563897a841f007c3b1801f0ec2046c4cc822b12f2262433d872112de1e441f3807b003e17bc4d1904b1ece2cd44cd895112ae28c4459890d039625ec4278a35132226041cf85ca839720fc4ae411b803e1d8408d415d8196432a08dc79107ce25bc03d85ef13461d9c08d897b074a0cb4556886f10d6270c4de89db1462225c4ab815d11ee1e6c1f78b35039606ec74d859105ba365a08dc20f1346007c3c883e712de01ec2f780510236109c3468ff3133a0a9c6a689e5166a25e43558c4a854f25bc3c883e700f6007c2a2917f072e2dec5d0844c823725bc02889a30f220f9c03d801f0a8a26642b388bb14d20a9c734844d02363b82153c68f12de1e441f3807b003e151446382a69177268c3c883e712de01ec2f788ba854f25bc3c883e7054e01ea2b3c96f0f220f9c03d8397054f0a9c5d0899d1ece266a107c01f0f220f9c4b7807b0bde159c1078973071e25ec55689bd02b90e3e03d85a70a8a032428781ef118a46b409980f106a60114025800f20c231bc11a82331b860e3a107c01f0ec6083a463c3d307a20c4c507808500963024098420f8ace268c3b38999041e25ec1968aad10de21ac4e1857d0b22276c518889712ae23dc6f28c050f360fbc78082dd0336072c524420f9332159c4c489a312de1e441f3807b003e17bc1a3884f1322083c43088bb933a412c6a68b34841f1d9c33b843f041e16446458f01068a)) (q (ReplayFast.packedGroup 6 0xea41d38973130215c464d837f11e23f3405f842300de003c0c281870022051c102808700864004687803112ba24b41108874817f046c4ca89a31e2e25cc2e2801f03aa1d9c08483e7148215442b880bf1301046e08d8763054d046e2f782a709fa268c085801f0f220f9c4cc902312f2046c4bd83a5065a21844638973034226046fa851507de0fb46a7906903a245820d0cc9b06fe3f345ec842907c6003a08dc01f1332268c811897902160a9c2a18767034220b44b9820b130237d419783ef07da353c0e8811b003e37d41f683ef20460bf486f8a6b0719082e2d3842d19360f447e689b50acd068600f89991346408c4bc810b054e150c1cb839f07520e9c4c0842d12e6071c0d083f520821e4c44a41a1803e408c4bc89730416267418d810b0d1e13840e389810ece04243c883e71372021c04682e312ba25ac6328b350ae21aac3a486f50f3216fc30981ff034606840418c230e3e0a4c1bb42e3944220ec1a2833f02ce058411783330afa24b47d342a7931a46ac4d182a70216263400f83d3104e25ec75689cb132214f4171482787a602ec00f88bb1302209c4aa48bb87a6007c746897301762674413897904761b6c57f4827904e225441cc9bd13c640ec8168eb70af2162c45e4827803e1d9c41c83ef07da209c0df81d105f22c1c3f4483982be2fb42c58839112a26f44e4919d068a006c540483987de0fb40df81d105f241ac3f4895d144240b21e9c0bb133a0e7c4c083d312e620e44bc823b06361b6c478837f16e920e600f883903a20bfc1fa8ac3112a08a481d858b233920e61d383a90ece343c4078b07205a072c5a443d3803e0e9c1d4839f01761d9c0e38a130b1e257444e8a2110760fd40b38aed23890a9e4c691ab133226344d1810b054e264429e83d312f60e9453843d3854e264400f90230176267408584e10ece29ec4cd88bb1d1a25cc4a083ef07da0f4c0df81d1130232b441c4941817622548cd8e6687a725e400f876707de0fb40db81bf03a20f4c41c857122ed22ee00f80bb133a408c4bc831b02161a3c3b38791072e0e7c1d483a7130222ec4b988f106fe31fc03786e1058a1d24145871e9177071c509858f12ba2274510883b07ea214c69d42a7803e408c4bc80bb133a1d9c27888bb22962fb40af897b12e615c48048505081e0a9c47889411302255668b8df513da0cbc0df81d107da21ac4dc8883059a2c8a4a0ca0f07a60f444da48f1872e0e7c5078980884b111c6dd868304b611ec241800f084a3c72235c3a70752075423545cb81c2172a463c767105221ee2da895c8b9717142e54853811a059a301c14302c111ae2c48be92076257444a8a2110760fd469d808d150510ee270906515950e3619787670d7220a44a89201110628c486a8b230f36089c6c0420b8ece20a44ae8a21113a071c41683f51c8a0ea41828d3a8217042c3b0838d08762624085879107ce26346af80bb133a1f043af8999082a082c4c0839f0ee60cbc4f6886b10e6220c4f783670a1204d42b8878f12823c22105c79107ce357c085898d0176267400f8989071a1d7c4cc84151bc620843e0843b041625cc482885301ae25e436f878f08d6112c29886030a69082e3e0907504163c221c6c10b0ec2007c4c4810b0f220f9c4c68d5f017621ec4c0839f0ee60cbc4f6886b10e621c44e1888313de273c44b836706ca0e344bc838b12e6071c09b8be107d600e416689b8871b26042f7898d13121de41508281071a056c672822b082a3b6c284875709e6190436388f090f7042c4c68989003e0e041c1897912e63394429c1c7017608ac20a8e89068a378c01b803910e621c4410896313de273c76d850922aa29d43a9875709e6163433b86410d6a39ec53982f91b4a352c3d0443b82161d7c21d4551873e154221dc10b08761e441f387611abd10ee4cc89911312042c21d89812276213e27890b113d910ee4cc8991021610ec89d467f9f9a159a21dc989021602ec278899d1db61f0446e8a21068a0884115897906361b7c1c091eb212a10ea2e5c87f175e289471a455194463422085c01f1346042c2a8897b074a19fc2a8897b0216172c288910d074a007c4d1832d17da0cfc2bc89c3112e209e3b389e707de0fb40df81d105f2202c40788f50396173c57345cb8aa225ec4c888bb003d15464d1810b003e172c2a8867f92f2443411d8767017619fc3458c79081e378c44a896307de0fb43cd81bf03a23f122a8c10b1312268c2e588270a22443400f855117da15e42c591f1112a258c1f783ed180a06fc0e882f912c120e66778f6f1371209e08589890b9626442248fd31336443400f862913461d9c05d867f0d162fb42bc858b23d22cd48f989790d9608ec34a908518f1172e08589a31312172c886472b8aea072a2e5c397073e260400f80bb133a452c4b9872b17da162c2bc91f11042172c01c8d688b970e9c1d485cb1a1d1cae4bc823b06fe27922e5ca49205a27c475b456799360dfc0c390cd14b5072e36486b71185057e2bc84f31905042e00f810b132a2c2c4d189991312007c0af81ca8aa31d9c4f3801e82bf007c085899503aa268c4cc876702be0fbc44a89e31cce389c7d1415f803e042c4ca81d51332268c084879107ce0e5c2a88d5f204625e42b3897319360dfc507806f0b623f340af8185030e003c0a382050146) (ReplayFast.packedGroup 6 0xfd40b9d03b112905ae0b5814702e624ac0424339867210944f643398bde0ea41a3801f13022d6c1de893b03a20c14445888f026a0fd445488ed113611042e983390cbd0b9e2ee806907c6262429e83a914f6468c409899b0dea1c841a38779072e0f9c08484910e3615545a982cb0102020c17882ed05ce10f432f839d13020dbc49d814f0ad607fc1ca861308de11c45589189001d197e00f84231386246419f89ed0eb20cc41de865f23de222a211c89712ae108a409c0690e420ea41cb848b091a135c38d82cb0102020c1768813073a26041b7893b02ae05cc0b586129027124c245806907520d1c413897302ae071c49d881313020c1468a482789260d1c00f85ab0c2606dc409830507ea345444a8981077a26f4586888b205a25e2409c01f0fd22d6c3b689ed1a2a2c1c4e1880392ae39e21f1c5dd23962fb42a88895104224d42b8858f12e6063c41388030e2a12447c089810eda0e6c59383e290072fb42c78973239624d422786f50e420e5c4cd844b0cf2200c16582d107361c6c399898118fe1b044bc4803a39620840c78bed0b1615e42a883a9068e007c4018b5b10262922413c18f17da163c4b985790ae2113c37a85dd0e420ea43bc848b091a209c38c8259136a20b4168839b1302439412584dd0c26149c7e9904b133219ec399482d8a2a2c9c73b4827891a063c5f685790e420ea41a3801f0e36266c22582cb1006209a0c7c18f20bd209e246848b0a2a2d6c409c7690c4603b2401cbed0b1615e43ad8535067e035c4e1811112ae06fc4e9406980d226723ffcb871c32422a034c39717da15c42c787bb0f5a1c2c38987af0bc22be478f84fd021212444b9843b136a136c03447f9854e27123f2c0d715e10ea61d4839912f50ea61d4846b9d6226521d4c3a908d625ec1d083a31396270c4ab82e30ed61da42a88a4888d70ea4235897a8f2725744ab8a2111ae0cfc13e8a808acf063c0cc8e0c8aa32fb42c581d1060a4752235c3a1074611aa212c9c3112e255c21243e39cee2fb40af858b07c511ae43d8e7705c60a9c3be8a491d52272c0e887e487530ea43b4876b133a25ec8eb839707420e8c2358a488a2b12442498a488937272c0708a1c87530ea41d0897a87530ea41d1897a875326741cb8109003e13f424d8a130efe15c43dd87ad0e163c7c1d48490896b32bc70b89ca875325cc26d87bb0f5a1c4c3d785e115f210ec4da806980d20ea465d449b872e21ec5ad846b810e10ea22dd12312f111564da85ab13c110ee3dd87af0f5a17848624425854e108e73b82e307c7292473c8d9487a7021408480d71e46341c5cb8973136a16ac1e8c06902fd0ea62a783a58626316216bc56d14a90aae37a8cb480f30b5c16f88c30fa61f7440188c911ea0ea42e8885d10be237c49a85190e6e1ccc22a807880bf0b5c16f86c112ba255c4ac886511ae234415582a90e6e005c24d805f0ffe232c1d28a8087530aac154801700bd0e9e60a87ac80f301e416f91d0874b01e416f87370e66116c268439f932a32244c8438fa07e2be44c8438d832a02345ad43398ed615e440942e38b163a5a153c76b235d09f68e78344849f0ce413e8b228343093c10f411b85ba1e6a085c4b5234d03b61978e0f13d902fe1a5834d0492091c5c940bb84561fe2021c7590c81007e021876100861d7c4c680bb133a010c085801f017e25ec1d291ab0f82138407689730b5a08147568aad1322270c29e88970c3618440db85d707d63c240d040ed81762674085897b2356138402187c1074a007c0ad81c7040a0cb45568a7301da21ac4ed834b048613843e0810907ce06847848c0d0b322b2a076c53d14a203844c840bf931a02ec4ce804302161e441f380bf023603b42f787c109c208141a2886b10e6270c51889ef112e0a9c4b985ad0c3618440db85bf07d60bdc347874d0dea44243d042a7803e26341f38791008603b405d899d02161f042708205068a270c44b8871139e21cc4eb811b017e26640e383eb054e2644212899b05c6043406b84e10f82068478485d70a5d0b8e30e803303421aac3478c1a83430bdc5a2411b803e042c021898d0176267405f8397073e26041f3879101da1f0427082050342046c4b941a18f82068208dc11b09c21f0408483e702b6410417b868f0e9e3c2436785990c2210ec56585d70ada113482c808117c50a9e278801f068a21cc4f78505083a140c2b88d591386225c4eb80bb133a010c085844f038e3a24482857b07d6036c06f8d9b107a260415389790dbe21f2153c09105f2282205fc98d133202ec4ce80430216007c3c883e701da17bc3e084e10a7a264427880bf040a15641a2897310d621cc4e185ad146227bc44b910907de1e740db85bf1ae108164cc822b12f21a3c56640bf808602ec4ce87c10216113c00f8397073e0ea41d38981023625e405f897303430e0c83a8c3d1e11046e3e086df070231ac8f5878f18c2124205fc22b068a4104744887305fe27bc8b58a0880870a9c3b1801f023626540ea82a7134626647ff902312f625e402180bf071e0fbc8bd8eab132237d44b985bf1302326c8d1852f085a0f4400783531956092a05fc043003e268c8118979054e046c4ca8397073e11ac4c0842d12e5010e00f89a3204625e4153811b132a07543b3810b02120f9c29c89910b8a0e3c78b85511482))) (q (q (ReplayFast.packedGroup 6 0x270c44189d713de273c44b8b8b16fe0fac06b83d505ee129423987930d561e24784832f0c8215bc20e8135007a0d9c3fd8d84894b178c78489b088ab265427e81090aa6112c4c48531082a035c6f1883e859b0754002897b0ee20cb443589c31bf6276c44b803311ee0fac12182f704ea1a3c342865e8563177486b84bb0f762be40d78ec10e26021406b8d9d13460ac43af90d112e626642128989082a37a213ec69f08d61eec2ee90d71d822be438984bb01ae06bc002827d038e163c4a3808512f6021c1ea89810eda27b4197886b10e6270c44187ed112e255c1b3836502ce36dc1f5878102760b3434c84a5149109f63dd8d9d12e609f442f82b1936a115415889e082e705cc1f7488b89ca2d1243ec8d5131111ce297853508e6154c236874e90d32a74051827490cf021461687190f59217e616843a90bb37541ea90fe897712ec29a472582ce12943c044738a6a11cc22544bb8e4a14ba171c4db0e1e1a1481787b10e8a2a7417143bd8d561b148d08b32872b0e542ec85e1010a0c4c2738cbb0a9e0ef434783a50e162ccc25d8490908b1ed44ce483d800a1e4c4f689c3112e20b64fa8994812327b4435887313de275c4e1889711060cbc0028979132a26440ea8dfb1716348c27883eb0122036c06f8d591f5d1e4e4be81d50f25209e3ba87771ac1204e1158b8c8fd715fc8ac4793800a37dc4c04717834a0f7a076c76d01d91a7e002899d054e2fb41f783ed0af2162c0df82fd164e39e20e8c00507de07441f644258f76313a153c8952076162c4de83451bc6006c8cb899c83a306fc4ce82fd03a21e4c6c3427d88d61094153827c884b00144bd8771128e270c06e889708490a9e002897b054e251c4c880d70bba14f4297442592f626744e5911f084909f634f897321ae09f234fc00506132644153cead12f509f63dd872107ce14442ee869f036e0a9c13e8309130109f62ee90ab04fa3b0234fc0050cbf25ec4c4899b13960cb44358be113b600e401b80be8ba3066c2e8462787aa0d5a304ca431739159e3b684f101c20cd41a68dbd1fe221e444289c906ca159c1b346078c8210743eb45d38db21a243a2459593d21df2184c5950bba0c222cac0050eda279c4ca801f071d159e2b081970d3e17446ae88f2877b1a3c4df43959ae2153c30a43099d821c2c17983df136a06ac1538f8b09210b8e25b8616854f16ac6b9427d8e1612420e8c2e3054e39e2082c979060240fa03bc32f17dd0016002805f803e269200ac8ff0bf5001603b801503aa07440e3800509e20e542b3805f072e25cc4ca87b70f5e16fc2f0810513020e6c4f6832f21be203c435887317de228c44188df13de2cac6ac8d850b2a28342ae836b042a375c52b8ce4820b14440848383193e04145784077802a07540028567132a25ec3db832d139621ac4ed88df199500d63da8cde802b001424d84f1072a007c00a8821104626f44e48897067e27b454083f504fa0b4444583bc802b001427883950222045c00a8981073627b41978d1510d621cc6f88bef0122220c4f78dd7101e35646c28a0d0c4e0854524855d06d50056002811101ae126c578897a800b159c1cb800515f62642002c00503aa2652002c9910c12197c00f856712f6001440f8821104626f44e48bbd112e24046c88345067e27b4691857f0b060fd43aa87590eb60cc44c0897305a214141c1801b04fa24944e28869111609e41de8077033a1d7c2ff899906121ab479440058ace0e5c00f818f0222045c00a82d101220014407900716b626746c8833309ea42bc562886b19e6266c3ba8da0802b1fac1fa8895137a36442e9833e800b045c088818f006a27b41978d1510d621cc714809113de201c4079007002a3614535800509ea0a1c34f8a0c806b007c5ad83bd212e00d444586071129197e30483970ace0e641d083a3139621cc4eb811101b227bc69189c3112e240c3f6832d17c2007c1fa89810122201c4078a7711f6050c2ea83e30bfe42948ad8973070602443f788c910ce272c1b782790ebe00544cc84d30612187c20a845f155118261cb856715f62652303c92d1c29174e1988b3a802b0754439890313de275c435801f0029159e02f89a28aa31a9c176871a88df13cc281442380ca0b0a00ac80b11ea348c08b85d50bfe393450480150a0a1d4c3ab8f2a87c7160c0b143a99a0e0d6202fc01f00be269219cc09117c10c860df81d11c61017e02f846a85cf137c190884482d70d1c4c08b5b21ca021c6f9808480f31a9c034c93b1e462bc202fc16b09e20e545f6858f0b1615e428880690bde0ea41a38397003e04244b9855105ce0b441cd89810672308c791837106fe25e4360805f1cee01e219cc01f075217bc034816b09e22fb42bc858b0b1e0e542a8834705ce0e6c4c083e305961c8438d833887c70b444b983970d2631fc4bc86c100f10e560ce85668673266c0b58511089a01a42a88bed0af213c439083a9068e1de41cb87b30f5a16fc2f086090c0e159c17382cb05be0b4404283391312013c241847d0ce61a34207904b15022a543994339a396238484542e7803e2d6c21189c313d905ae1cb85ef073e1bd44c885dd00d20ea41f189890a7a29ec8d1899b05ce123c38b86a7072a0ce40c4839d13020dbc49d816b02ad0e561d4839705a20e6c4c0836f127605ac4b981c70b1e) (ReplayFast.packedGroup 6 0xfd444a89bd13c63baa0ffc1ff134625cc0e38979068e1e4481f8589207605cc44a83f505fe0be41cf8b5b032a330441b87ed1386256c81c439f8ff62ae20ffc9a3000a26344b981c712f20f9c084839f06021b041fa889513c61e0c2b88589132a14dc2ee86110a5e185408080ab03fd0e7e4b989a3000a267417189950b1226344bc876313321b147f08e1085c714444c6839f084a0b8c2254497846a09ba22fc32d17bd0b8e38785dd225236741718490884b17742128d9d1fb90f6e3d683db0f5d0e7e839898c871f0fbc449889513b6278c669877c854b07541528592864337e459641158ffe198207fc005131a1d844bc89a30cbe266407f822b0d8a15c4645878281ff0d7c4bc89a30cbe266411586c5068e1e4407f81d50d321ffc70888731386416c4eb8903112e255c75a83ef0efa3adc3c182ff05f22d6c0ce876b0b0a066447588cb022a17fc22f84d281ff25e44d1822b0d8a03fc448898081ff268c1b0897904561b14002898d068e1e4407f8991071e384443889c310c6225c15483f506420fb21c7c3d5132a25e43c8810506021eb44ce86f50e1e1c4c42e899b136a2bac4c483590cee0acc21f80d71c72242207fc3d5132a25e4362898d02b61e4428885370bba2be41c7839f01fe14bc08286f50202125c68081b71336184c8a1871522060212152c6c90d6e0cbc3b682ff05f20a9474789cd148221ac4e185751106225c6d38a48904f22f43b58e948b271b2435b859303aa0bfc17c82a51d1e0d1443588731386237c4eb8903112e17fc2fd83ef0aea2d6c47581991196147c08a845709a5198641386611d69209e0ea82ff05f2209c19f886b1386237c44b895707de1df47318b5b0ea645ca413c1d50eaa1d6c3be895112ba237c44e83ef1cc645cc5ad47ff8eda1df43fdc95d0fcb28844f645938d820c0433090be892f29141fa88951132278c468877d1cee1cdc3b584970b250d7e34f835e8f2708ac556469f800a44ea34cc6c5217e0c0444a8b63137a1d544ff4661912a2d8c4de8755067d188643d8eb5212e32e21afc35f03aa25e44bd89a3065a1a6417f82f91d7219841a683ef01ba22544de86208d33417475a466187460e8417f8cb913e21882299c6c507a308ac159435f800a25ec4ca8395134625e41af8791065a14cc81f81050d820f441d08d87109a197c4cc9063045627fc435887113b6218c1a791df0551197e002910c8a6706dc002898d132a0e544d189790a6626741e8839721f21b0419690630456266c86a8c690cf63c7c2488aeb1311188655682291d090f461e889a68a6700144c68995072a43e419686c5045627fc435887113b6273c1a6834f072e090c3d6843b0e1e30344cd82b3131112ee3d68f1f08761c2c19384a5a1d22cca239c9d1056511ae1158f7e87b716fc37a8f9086bf0d7c4bd43d387de0f464ee88f886bf00144ca839512f20d7c088830117c90e564c680d701c2264429b8a7e86bf26543c889cb10e6270c4eb889702220fbc0708397071d0b361178ed6854f106c74741d184aa0f6c1af40ff8bb242aa048cc9b193e0dbc1b8800f0516051c64b901a806b010411c8030800b007c4d2800501fe0c2401a882d132a20f444b81d510461f94088403581fe26442788035133a07444d18005061211542f7809107aa30b44c0808713da0cbc427807710d621cc52b888311be275c4f78d59054e28341b386210c3e15744e280db0272358c59542a79b0a209c3fd81c7007a045a048c7b7132213c478f87af0b7e1784048899b18d2219c8688491184609f64c8810901ae3c8c6838e0d036e071c1e889728123264427881090c3a19d413e886b121227b47db898112f22bc41c090c0806b001407f81d10612268c4c887b5054e265401a898107aa0b3201ac2a7132a03fc4c884f103a2268c19780771ff615c44b9803501210b363d785bf16fa3412153c0ff132207444d1800506121154153870f158a43f41ea85d913023c244278ea313110a9e07f899103a2268c002830908aa1134153899a84fb1ebc3d685bf0dea09f2153c85f09ce0a9c1ea898113da213c439898913de013c347909915010a9e19387b51e3e1ebc78485bf111608163ff898883a3081407f8991054e0742102c20508d509f646f89150a3630dc32c42058f7603fc00284fd02120c244c8885f09e2020410283d5130201dc2b8858f12e607cc1ca420590be01fc040899109e21eec78f87ad0e1612441e9835881ff081413e800508aa03fc4168895112e22644de89c91046234419f83451b221d6c198822f1db626744ca85051a82075431c86370fee045c59c803c81ff09f422a8205000a177416680ff18a6268c57d83d5133a26244c084150cf627b4439887113de273c76d8a751dfe13cc6f540ff8bba115425d80ff13462bec87e8c2d07b60f541a9899d13361c6c4c086a713da21c44e78fb72179115667289a2859b17744bd89cb128e21ac439887101ae276c45b89ef139e12ec299853511ee268c4ce898904861d7c87e89990cc2105433d8a75044242a2158c08515fa26ca102c27d05621c8400289a3132a21140ea82cd040a1c3c562912907aa3c243c989ed1386225c1f582f70d0a1d1a102c00504fa268c1588721108a265416690c7010e1d7c4cc81d509fa04244cd861d08aa113c272820510ee0d14435887310e2)) (q (ReplayFast.packedGroup 6 0xfd2158c2fd060a2d6a105c9a3040609f44c08005131a1e4429b85dd0a5e035c105427d93da0e741cf8d15138616442be880284170d1c002898d05420d843b189a300c225744cc88290eaa2f7a030c89d14421fc441d83f5068a0cfc08682fd060a0cc4199801316b630040ca87fd02c605842c880608407268c002898d021225cc150820313220b9c1d482b0840714dc3b1820b133226040b9c76d13da27c441441159346005407f897b022a00144c68791036e071c0df81d512e6265481f82a513020e64101411592f60054002898d01fe0f9c08a8df707de0f4c3f988611302225406b8395048625cc4de87cf06fe326c7e68aad06362c04110826f001e1d0480d411592f6268c08a8995065a272c4e1889712ae0fd419c8cb8822b00144bd839508bd005634f8014820b08e42114015820a00144c680ff134604544ce801502e606dc0e381bf03aa25cc4ca8215854a2604101c32f0eda27b41cf886b1386220c44b895706ce0fb4843877c82e703fc0828115002a268c4ce8005131a04246fb83ef1302225444b83d5106a26f44f188230f5a1ebc73b820307520b8c4b985591d360cfc0b98331066616441b589c50d4e005c49d813502c1080e1ea8005131a080c2ee8973132a05ae2c48172802b00144c68015036e07544ca81c712e60a944c089a3133a01e63b6898d13da270c4ab882921f1005613e8991072e268c4ce82a10f5e16fc1af8973002a265410a8078802b162481d801480f304244c083a912e60e5c3d687af133a17840b5819500f23c7c4b9899d09220dac2498821106a26f44f18161067e0d1473b8e9b002e35aa1d4c28b1f0e07420b5c10902d60b441fa9041112a20d44de89e320760cfc73b8e9b06621644199839b8fba271441880170c050dae3d68d250e3505ae4c083470f222d6c0b580871e460214145893a86bf0e5c3d7827d1322268c4ce8005131a0a8417182e7930208561cd839d065e1db44f6839f1a2a21ac4e183051106255c03e8e770efa216475484f70aba03b41b58215050d0b8e586837f010201fc61e82b10bd109f64d1899d068e09f44b983970f221ebc57c85bf132a162481d839f112a23fc84b83f50bfa0bf43968b5b0f0606544ae883b198109f64d18005131a0e5c4ce87ad0f5e2be44ca820313020e744f6839f1a2a270c2c285751005080e586842d18fe02042928c230e3504564d182e30212001407f8105022a071c1018df702e626042c483d504fa2652171c9a3072e042400280ff020a04540e382030f5e07fc2df898104fa26542c4903b11fe39c213ec7ad0f5e16fc3858005131a3f7442f85e110ba0d6406b827d0eb62f7a101c15b06360f9c1718995040616240b983970f5a1ebc863870b0bc6124403584df05ce249c057411581fe0414002898d021225cc0488981022a0d7c4ca81d5077a37da1afc5a706360d7c42f81f309ce278462b87a90bb2317c248435f81221ebc1af85e107510ef607f810512e602440ff898086bf1eb4389885f0b4e26d478f806702fe2dc41ac41ff873a0e6c197872101fe0a8468a83391371045607f81050122260400282e3132a075408a8df681230f54048411581fe04141cb809113020e741cd800505c626540ea87210542431c04389b91a2902461bf8a0f0dc20242082c69f12f604544c881ff13460cb44ce80e1000a263407f835f036e071c0df81d512e6265408282a5208e260443c89db0eda22144f1889321121df21afc9a3133a0f4c1d1810512e6272c4e1889712ae0fd474d8ea920fe39e2082c397073226044d18005131a03fc1bf8c9b193e3f34007806d0472402c3b1899920960ac44ca8105131201248a642b1936a0a920ffc97b022a07fa152c5a7193619fa0ffc32d01fe0c6c4c880e103fe0a941108aad10d626f44ed8baf069e0e5c1218c0d087620fc4ca42a58d1e0cb4070826f0486464c1a741ff93220384002898d0212262422482a51332251c1cb81ff0ce61a144cd861d07b50a9611d86db0d162b5c4ec86490862014a0ffc3971512266c30e867707b504564d1897b000a263407f865f133204544ca81ff133a412c08289890a720a94158905d0c410ac60ea832d07a61fcc4fa80d70486225429789bd0bce2d3478c908f04dd0a960ea832d0ce61a1c86a899b045e089c15283d30fe627d412488991726234459c42a5865a435411783a10746188444a8899137a234459c8e84820b26740ea832d0cf6132486a8bb1045e089c17e8305020a2e4c1e941ff83fe270c4e541ff822a26540ea889712ae3ad41f78cb907323e3c04389810bce0ac208ac005131a0e5429b85dd1f1e0f4c43081b71d0e25ca082c99d060a3e3c65c85bf1f76256a07fc69f03fe264407f8973038e25e41af83470f22268c1528115207e041421242a5934607fc4c880ff12e6071c4bc835f068e1e4408a8995054a134c4ce42a5800a2634330854313121124252899b10be0c9c27383bd0b260a944cc822b08e60d12252c2591cbd0a9642f868b094a12ec2ec856f072e0f5409a89810eda0cbc65189ec822b071c2c4811520760a9451d44a589ce0c9c345902b094919863b1885f13320c9c362822b068a21c44e7866120ca44fc22646619312112415988c48b2715c47ee8dd520562604807899883ff03fc1af869f12e6071c4bc89a303fe134e18084258d82) (q (ReplayFast.packedGroup 6 0x164e223859294d71c3c3d54a69a24e19aa530c5391191296e21e865694ab1c243544a53a24e1f0c19286cf0e121d1a2aec24f0ab929461da86ff17fa23da521c117022607145c94a41a07a2c4412680d91aa90f861f0844b1de1264e39089930e1e449c3d687ab0e8e443c0d98afd05ca30b41ef4103820628ee0d781a3081128d6552837085c30df41df836f16c21a7c7a782e116ad28b61be857c945726fc0258c30945330c420547fb87961fea513c3fd06ba30ba512c2590c85288e5a88a269367097402689b2894b1dcc1d887030949287646f89151b3d0a5618e857d03ca26da0d0c2950341286e1918c28851f00341478c9b20a528668988c29154a253208dc11b11ed284e552808515e6100a507c58f17e127ee129866a93eb17246a485fa93d32e4407c853f2221279e34784e51d7d266e38983cd0f6121862c78861068621cc4e189ef12ae3c0a430c7550eb62ee23a2c5810cf6105435c8ba90e89192e32588609007192c40145518c961542321c64313352796772899a816702cc4cd422d8c9608b24f0cfb11335277e7e9899a93bb3a4c4cd4207840e266a4eccef51335274e516899a937f2e844cd49bb9376266a4dcd0f71335096e12d899a936b2f2c4cd49b3a26a266a4d8cc21133526be87d899a92fb42e44cd49619ffa266a4aacb0313352506609899a8cdf19bc4cd46f38de6266a496ca2b133524ae5e1899a92533b4c4cd49279da2266a492cac71335097612e899a920b36644cd48fb981e266a17ac2f5133523c665b899a91db31744cd48cb9452266a464cabf1335095e12b899a8ccb19944cd425384a6266a223c44713351c46388899a8e331c644cd47158e2a266a384c7091335096612c899a8d031a044cd46878d0e266a341c6831335231e32589fa8e37192c38d425f8c96097a338c671133519ae335899a8cd319a44cd466d8cda266a333c66713351c3e387899a889b192c226471f8c961c7a348c64b0d21112e325844a917726bc4cd467d8cfa266a3a2c4150b022c5460b85008d9b1b343a248b3864a31ca451c317081111be2bc846e895f12bc276489985b231c2447c22b041522161be857d080e0c8c5524877809604aa433c76d20f92186179871e90bf163c5de482d80a203e489c882c90bb0f2c777484f877e0dba426cf1b13952116025910a907f3f844e5483d8fd220f45244121a262048454c483d859a349a41bc2cd117920d673982030e6520b62a08c2a863b1034203831d1549057e3b5815e8d930dec19481f11d962a943644329880e0ca42064823954a43ba194c3291549205619784fa90071394040868f0e9a3cec44547fb8f7a45223fcc37b077e41ea3e8c0451ed5125e12884968e5b1dac2ba877a8e571dcc52946f181ba06e4088420b8416335a364c31508091b1e2c18ab48d3f103420383c9185d1a660788ce922151a161b38a190ef919fe3bf872b0ef9198635c867b0c75197e0e488768cab36443fc464380a21a1c13943e180a214ec1f0407b8a562d4c2f1807a8c431a348bc46038ee60a0440a407d81c20cb446988dd13b6237c51087f1208e0d3c6138341022604440c782db0026023c504807d087e21440d645fd865e1dcc506459381e614c21cac589072915f6206840503ee2a92252c4a50f421d5c67b455d8ee60d9c5918137027233222acc1f70819137e48588c11fb60632269cc6312c6278c5f4418d89f213dc6ec8fa1031912ee5d689df0565129669c87a0894308ac58d8343082610644358dd91f5506661a7834b033203aa239ce771d3642045248e7916bd046608c80b91bb910ee4e89020885f1b1c15784a10c8510b600a89a4852f237c5188296884b435421787591799108e3b9892887b70bac35443bd8eda28321d4c52308910e9e110822b12ea09da1cdc5b511b90e563608782871b27244f18cb086d713943a6429d853a087a1afc5c50a3d0d161e08c9c832f0ecc1b381970f390ce618282fd03b10b9e399873b0dfa324a171c1390fb10b6637b88b283773a6c1f683ef037639e2158c2ef04d90a9600a896e84fb0ec41b282d90f35085635c8f7f20b62fda106c48b091e1bc2105caa3170d080e3cc879f05a238f20ffc2512185075634591a4838f1b145b341bf833623e20cad0190e0d05ae1d082f907d904561d3893a821b1b643a740ff8caa1cc2048c9e317d50056002898d0ec2005203cc20d0fa1018637390f4802b005407f83e7134604540308079132a1f3c0ea8df7130202440b5897280f301844d180ff002a00144c687910bde40fc03c81b7038e06fc10a897280f300543dd8061000a26341f78895137a278c4d1833f0eaa438a030c0ff002a00144c6879100c206dc0e381d512e6265481f82a5130201e44d14061934604541a3879100c22654086858920760e7c44a83f505a206544ae8b0f067e21cc3f68a83071a33020cac2d1144220ec1a28a831982005c04681951d09043607f8115002a0f9c03087cf12e602444c0801507ce07fc3e74061934603fc00a8115068e0a843c885ef207e080c105899100c2257473b8e9b05c609f41fa9041112a225c4de903b10460cfc2c8810d06620ccc56d427d93460a84030895d1cee3a6c171827d056206745ef875b1c190b8e13e80db01be0ac41fa9041112a20d44de903b067e1644198839a80c309f444e80611cea) (ReplayFast.packedGroup 6 0x26cc1058c6084bb09645b689bf07960d6c078839704ba07dc0408087040e08844ec88bb182626cc00780110056009c11c8923026631a438e848d091e13a45b885450c1605fc4bb820b931226644c8898d041625e24bbc98712fe265c4c789a1131625dc4b8832f170e460c2ae4c6984b226ba633c545131931864ec88bb1339317e4d28973131226044c689910ee617142c184c914b13176136811f009628a224fc50f09521d8c21b4499893e12642304b6583f2079c04247178a7e2d943d58aff0e2e185257ec7ab0f5e1c5e6168afd05e61c5a62cc1f909c6186262bc4e30c350bfe17f82f90fd1193612186730dea19343344c538a86313e270861a9897122c26d8617036617b2620c7c7203d023e0478a08986f2bb430b4c358a9230d2615c15306e51e5627c80e50a351a6e518869b0886372c453876f11d51a6e3ca8a0d0ca21a6c22188a91179308e18891309843094c00746519462237c2e287570a321d443288dca983f01442a3813298371f1c0fd840a98331f1434f8bbd03d230bc2024b3b864a2cec3e3840496771f1c5de411382222cec0894c178fba3332413c4250d6626f448589e3067a3b6472188268fa71f4c3fa4c158f8e298a609c2591f950eee1a482db139621cc4eb86f10226117c04783ba981f136c21a4c0983fa07a4042871104ae274a602c06714692efe2c08bbf0eaa2b545e04c039726044a51fc589147e280a5fecc3117ae3efa25ec7c709791c8e25f87231cc12fde34784e109092b6612b8ad897e327244858dc4828b03c40608ce9028a02124d8c2430cd1081e4d880f1040d2fbe3858d9d0bc20c3a0f9c1f30109232606b88c897cb072c8014be3954a0dba5efc3c91d9929ae2ec8a6a8bbf07a42ef861897b30c9c4014b178d1e2c5a5e7c68f064a31025e6c087017d2f2e30a84ab0c311cd626687349787376428d4bbd986207f434f4ba9910615725d0c139027627125ccc4490ccd0e761ce8dfe968b0c6c5a24b978e1e26ea5c6c2c90582027456949eb93d60b125c5c48b091e1ba25bfc53d0c210c3e187874a96eb07a40fe808496d71a3c3a3482386fa40742db901710452da6270848296cf139c30c49d193a214ca307c74d0e9e1a8c38f44bd89ce183c514443989ce1d2a035c06b097a10e4017800b1f6527ce3b689f295f31a3c57c4b658bba1eba5b1c04f04e12d7e3a787a50e912d6e189874c96af2ab443889c3139e255c5b2864096ab0de418e840503fa2a925a9c0f903f604c40268c3116f52c2e27086830a7a111c5768b0b0c36120c61c8f1c95db1f1c0fe81e915d92d3e09c8162969b070452448ab915623d2366c7090d99107e20f88a511792d2e2ee87bb1b392d26197833f10d6276c6be8b8f175e126c50f83ab1677023c6a34b3389b6186a594c9df04b22e6c2244afb8f8a2bea593c4e308f92c862ee8b1f8a7e14aa4b6c3231f9e25b413b4b158f7a0c9420247398dfa0bec39c4b0f83d20212586c4e303fa1862585c4470a7a11ea583c5a30c352c0e2738ae29603111c7644aff8c2a02ac3084afb8b521e3a57cc4e10e9d2bce1298ad08903120c24084a909212bbe308861b034e07f4576c08516861c443a64aeb8a9207ec30d47cb875e1f2a574c67b238109f63b9827c832f1dcc0cb48138d7a204a08ac3d502290e9603f83a4959b1a3c5664adb834a3a022c9c5410b25286e0fb8a1a8ba713642e9499b8f7a266a4cac68b18d905762a3815c8f931f0c56d45ef8bde1f222a5c5ef0a95154e2f785528a9b17bc2a642018bde08022dbc5ef0b6d1f3e2f787ce89d717bc27544ef8bde13ba274c5ef09d117ae2f785ea8bd317bc2f445b98bde16e230cc6191329184e30989948c2f185c4ca46158c2a2652308c6111329186e30d899483f307e44ca41fd83fa26520f1c1e31329079e0f3899483d307a44ca45d78bae26522cdc59b132916662cc89948b2f165c4ca41fb83f6265229bc537132914fe29f89948a7b14f44ca45498a922652306c60d1329182e30589948c1f183c4ca44dd89ba2652273c4e71329138e271899489c313844ca46058c0a26522efc5df132917862f089948bb7176c4ca45d98bb226522eec5dd1329136e26d89948b47168c4ca45ab8b5626522d4c5a91329135e26b89948f771eec4ca45a78b4e26520f7c1ef132907ce0f989948b5b16b44ca47c78f8e26522a2c545132916962d289948f831f044ca47b78f6e26523dfc7bf132907d60fa89948f8b1f144ca45438a862652573c70916a92b6e3da805e8afb0df43e1857c95a3111c3364acf985e102a566c32517f1017e02f8984959718042fd80991d1d02ce1d780b2906f063c7a346cb906e1b2a14ac37905291d063a08d88958f0c64885411fa262095408f8a98917728ac45d4661882a141c3ab8660958b08ec160434586f20d12561c2470fad2afe197876d030e05f42b88ca68d0b446c383459581e22bc219cc76d16d21a142ca818b06712af63478f2e956f0a4c36982c682c301540b04ab593c627242c78f029563094c32143bd866a0ef254fc1f7237115f6192857c93671a1c4d94a9587962d7461242b38c3a3fa41594899887e19e43608767166a1bec84889511b920bec181891515de130c44c4a8984b2303453fcc31137d12c625884ab090929ee2c78bee94f33d340424a738e1e1eb2538c1e51685)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x160c4d2808713d216fc1a187730aaa21ac4398883146227bc1b387a10a1204dc380870308222922090c44f023e088412e834702ee035c07880f5185e0a9c0908123132210fc78789990c3a19dc15d898d0a8a0d74007820904662b844bc8691196626942e2835f1cba2384472890b116a233c31e85331fb6126432b86b513461c0c6ec87c321e215f45dd897313020ccc09c880486bb05dc078811f1e1e26644c880f5185e113c110825d047225e41ae89a50ff6267434886bd1efa090c25d435d823e08e44bc8011054e0974110817701ae26440788f0f13320aec4c68545087e048407a8c2f1c460d7c4ce88e911c22224485853313461f0c878857d081625cc4c0839718620cbc043855c857710fc6138f9719e90a9e4ec82a703ee265a153c17701ea03c4227811f04ba04cc01582bb1862021414b8a9706ba0a9a15dc11f026600ac0bb80f5185e03c4227825d05760d7400782a715c10d76099817701ea30bc659825d023e00ac0bb80f5185e03c406b8221068e264400789a5087e0824119823515c217141af8979133219cc47088e50c3a397448588cf0c7a3f6c32b86950e0612841998bba857704cc0bb80f5185e03c414b835304ea0aec59d87c709ce207430d817b10a90aee08f802b02ee03c4227825d054f003c11a8690852f047c099802b01ea30bc078822104ba2a5460d87c50f7e26744d189a5001e3abc11a899882ef2a6489882670262047c54c913104ba26446bd89a5052e15144c6817706aa090c1308fed1836102c4cc899d0f8a08ec4d1889912f105de4c882970a8a2634278811f04ce35ec4d2822104ba0e5c61883bf010e26040bb899d174a266411d823512f244641978973068621ac439888313de3a942ae417798620c8c08f8a992262099c094802b16761f1c25e8c29057605dc4c54297953244c41338129089e142c2a54267823e098c0258c3106a9047e1fb89911542047c133813107ee1a7c14b812906ba094412182a704ba44bc5fe853f16f626044d28977133a44641cb8cfb0df619e44b9896312ce160c4e488cf23991a7e52f8988852f0fdc08f8aa104ce04a4098835d04a20a5c34f82a704ba0c942058abd04ee30c41df86730d1626944bb8989223226044b98991133214fc30e8415065e2e1458d88d70456255c4bc8be9070e268a1fbc11f1542099c1ae8243052e1a7c12e880312da0d641fb827712e225fc4ce89890d163fb44cc498b80ea12e4625497f84ce047c55081311006319a4b8c267023e2a8409888030a8a26341338297023e1a7c12e82a706ba2a84401896d06b20fdc13b8673077e30c41cb8251048613c44d289892232260437d843f12e61dcc32e832f123e245c5108889139223041a183670a0a3564312862300362e82133c35d023e0a5c0258267145125b602885490261200e12e8aa106ba094414b811f0d3e0a9c4b68a2700a204c409485471006102c19289a1131613c4228899f222a22144b8897f131e457a401cc3107ee200c4ce4a278a222a8408f8a2716fa30c4025854b02612df65508358944f289c1ae4aa186ba095414b8aa086bb0a5c08f869f18ba30bc1fb835c944f0a5c08f825504a2083c513804502522a8607a835316ba0212513c96d023e0a5c4ce800f01e20c9463b8a2892db047c14b8a27081625b46184a27823e30bc07a82970d3e0fdc1aa826702523b9c55082a70a2209744d2820f0df6289c2a5411f9846047a54acbd30815289e028812114ce102c61780f508a22a8409489a3222a22144b9898122be1dcc74f496d84ba0a9c4d28e231312014414b810903ee0c8c5ae896d04da0d4c346813113323d6453342a7952a0a5e1538a2704aa09448988b5116fa264414b87bf0f7225dc88a89a322d225ca14bc9a5054e289c128825516a244c45be8991052e1f144bb9115134645444b94297854e289c128825516a244c45be899104ba171463087c312ee44544ce89731c46457c4c488d300a2390414b4c6193460a9c513825104aa2d448988b7d132211444bb4bd39dce30ba5bec0f922662ff25a8d131153e2d440964a27944e09b44ecc04b132f30c461246518f8e2672153c99700a20a9c513826c854f265c5338a5f09e209742a480510242090c12a82510ca2035c07880f5023a003c7968c2f010a3db47da899d010e266423b8db30062269403180650f7225cc4bc89a30b060e544a8895711be245446b851b1e66140437b86fd054d194612884f104ba35ec09489a5222a25cc8af88d30ca217f44d9cadd1301265e12e844b136627641cb8c3107960efc1fe804b130209b413b825106a6446463b89a512e6083c4bb87730b06152c4cb89a310be320c515c9631ae9265e3e1899693b326cc12e8b7b13b2090c1ac80d701ea048c61782771312152c51589a30f8628be3b18690945730bc13b8673132210fc50e89511f061de4515891d11ce0d7c4d2877d0f7a4382515c991175a43e24d9c25d0a7e1efc3e385450f8a26244c889a5133a26344d1843f0ece19e437d89b313b2090c5be8e0893b3289c1aa812304d926ce12e839718620ff4517804b1df5265e3af8690931f1dcc19788d30ca228324bbc20f131922ee533898113222f4c4d1425d84b2276412e8a2b04d909765158207044209645b6825d046625dc3b0820713b222ec60989879302268c825889092ef) (ReplayFast.packedGroup 6 0x1a344ce89990c3a030e278832f22be234c46b8e25122a283448085c70b8219643ba90dd0dfa292201ac121023e261400f89a5002e144401a80f10b2a442c4c0804b06324464094813112e6030c4bb80010a96457c0e7858311ba288441d89cd02ce088402a827708f230a2090c11f130a007c4d2884503fd00d6007804504720c2c090823112e644540368a23026600d423b8f7a8243003c022811f130a007c4d2910b103a090c12c8989002e10fc288811f130a007c4d2910b1ef619cc0228001040e26342a581310266035c88a8a1d024225ca103c017087e3dec3398045007e083c09480d7040e28744574231823e261400f89a52216005c2888239144a1134022811f130a0c640328f7b07ee30a424b84bf08ea073c01a8977150a457a0ffc00d04a2207488540e98bb2166430b40b793ca1c3c34184490ce100ee21e8e8b184d000600081f903ce0214185823904aa07fc77c800e8003000400f910b1349000601d800104b23be440e40018a9226242a2898d00fe07fc00b8001092e26640078ef904863fb2000c5491312005c21f801f134a15144c6807f03fe0c6404382a102120d1c3148ad7047626741368679048602dc06b8af1223226044b986451c36311c0cd88d311ba2454510865b0cba273431286fd10161fa440d884701d2000411846458c5215762c78454816f0c6411d826d04862b5c4ce8679002e10fc278807f03fe309c7048a1d11d2239437b88af11a6233c32d87590c4a081c5789119130225cc2828c471ab2105c2bd8bc7174202da103c07f03fe0c64078811d001e019401a80af081e450201dc07f03fe0c64043801702121a5409980d701e2157456b823b040e09b413b82430ce61a34107898d001e44544c4899d09e23824008806512e610fc37b80af143a12fc45788d308ce311c6ac803b0af61f4a2aec69501e201fc0ff855d04b242ea2aec69501e201fc0ff800f092f0c6424b450b9fd63fb41108efa892f3dec0328267015d048e0fc804b015e04cc09181790c35099e271826687c323ac753423d80a215245b440cb808a032c11e82a304da027c8854369846a3c64885436393ce00bc79642a3886208f4018414593ce3cb42728313092d04963ac875106cd01e61b1875506d1005e4c881250a82205c4c881250a7615043818647072e142c07c85350b7e0a8c0a2801f131226344d2897315e2073c2c189811466241c47f8a21107627244e68167002e01e2151c99101f22abc007899101f214d402280110c8e16fc4c881250a76150438183970a1603e4557801f131226344d28af1185a260488c8973039e28cc47f89c9120e01e64c68583170a2f0419785831442222441d89cd02ce0f8c09c8365054601e2092c9911722264432280f9155e003c626870122ce04945b6825907c22f5405581eb010e090c32381a5153a06dc381850b003e112c4c689a512e62bc43d387a90b0626042ae89990ff219cc33a911c8ff31874197844b087a196c48f8917144220ec4e4890b068608841158227045e471c400880d133919164c88b910c8e1c0454e899122ce049401582770ce600445b6825907c203e45ea81eb010e090c0d281b70e06142c21e844b238e3db400f8999131a26944b9899d0c3a2bc42c1865b1302247c48b832f04321912380c647132203e4098805100962db412a82590e020212381c647132203e429f8b6d04aa096434a8bd5010a25b4380c1b30896320234ac04b03f204c2323cb7b13211916510883b1392242c1a1880d044e20022aec68d04ee191c242450b823e261225ec3d506de0dc416b835c89432cb45478fb68933112446544978c8a2d7a1fbcf6d015a3dda1afc68b0fa105165b6825502890c2e1858f9a86bb15443d94333808a3de2153c251092e3e7c18942979c32457a133c4e70d210976013892284371d9c7ad4219865e3e4a0bbc9e310cd048e42a861a8243234c8af411f824226240bb81ed023e032460f411f82ee047c0918f0f1332097430e8121131220b44c8898d09e2086c88a821904662b344bc899d1f6e242413383cb077e26942fe898084cf05dc4c6821b16ee445210dc17703da097408f81231e1e26640908989105a264402882a7186a086c61883cb06a630344d28f591339086e0bb81211312014415380f5185e1fe40f68133186a20b483d8389117505de08f81231e1e266412e861d02422624416899100a208844b981771302099c4c68c3f09e20a9c4e6886b10e617f44f789a522be0f2c10d4267823e048c1978f0f133204844c4825d09fa099c4bb821904662b344bc8f931339099e09089890a8e2d4454f83c7184905de09181211312047c0bb800f04ce00ac2a38fbd16a1099e08f812302ee003c11c8979077e25cc787899902422624416899100a209744c68c3f054e099c14b915f134a23643fd89cf1f6e2672153ca99226204a214bc121131220b44c8898d09e2035c13385c522be386428d426780a2086e0fd8549052d05de1df811f02463c3c4cc81211312088412e821b04320dbc566862706fa26744d28eaf1345048e0908989105a2644028811f04423bcc078898d153244c44b68129018225cc8af88dd144227344d94121823e088412e844f089604841f080f9225e2a641338aaf130244c409881290a7e00ac4c69115001e44144b98d7b17fa3ea41cb83c9065e)) (q (ReplayFast.packedGroup 6 0x261400f89a522160d64025832701e23c3c13b4023933a25e408f8985003e269400b851115e23ef431383d5013e442c06b80f504860964193844d06c62624011835f1331008e33b843f003e269472e8f83143a16fc4a887af0f6a2aec4d1402189ca0082006c00112f2047c4c2801f134a005c2888301006a088400685950c4e027c787824304b209944cc844d0cea3edc35e890d097624dc4c48ce7004100360008979023e26144c08035003e269400b910b0096008c00680f106b244641cb89730076266401f86950a8a04744c6403f92e60c040e783f1112a278c1ca8fd48077003400486290481008e08f8985003e2694885804b000225e44c080350442005c2888f0f133200fc0078023002200ac0618133043200ec61a8545041500ee4df839704b20cbc08f8985003e2694885804b010e005c06589890d0e299c856847f007621d447440cb8d7a0c0433d8b2d127a24d444e886512160fc421782a9055e073c0e1827b1ca5030e08f8985003e26948858301036e07e410c8259137e21a41cb868707e20c844c4403f92f23c3c4cc8981043225e478789990d7a2604110803f1122268a01fc11f130a007c4d28251002e14448858f0f135e1bd45bb87a50e2a1ea401f86870cda10f443490ad155e035c1cb897913321af44c0832f04420c0406190ed0c2e0d0c43588711386237c46888970e6e387c1f840c393020cbc11089730ec2263461f8c3501230d0c50a915e807f25e44cc86bd130a260418089890cf602444d18221007d02463b68a38807f1d8410540358002047c4c2801f134a005c28880351f0a027c01f82590c863be42248091001d00fe08f8985013e260401f801f134a442c02580170186032c00780f1223225cc08ec45509e236a2065c0c31332005c04f8981007e25e408f8985003e26941288aaf06d2035c3468989087e309c470817708a9030e4bc809f015308644c0409f823e261400f89a50b2a45b4313403f823e261400f89a52216012c7c28979002e14444c6803f04e63be43138b37001e2604048809f14ce0864853409f823e261400f89a51f0a189c00b85112216012c1398b3701221c84517409193720a7201fc98d023e261400f89a52216012c4bc825104b2003c4bb80f11de61a641ac812f025226244b983970a8a06dc7b184a10b12115201ac11f130a007c4d2910b002e14440008035089226240228979012209644ef892504da266433980a9013e223c35e80450016047c4c2898d12ee00fc0188545081e08ac5488b2c8123005c2888001006a26244bc843f0122030c27e854b019606dc0f581ff12e5032e022800b002e04cc098911501ae25cc14b8c268187132408f89850cf2005c21f8087008a002c180801f134a26344bb84a11332032c1518243013a018c094897301ae073c50e889311fa24cc1f885ff0b0e26a42de8739033a1ac4524409183f2000401a89890cf2005c21f804512f2042404881330252151406b898d184e238447288e71392242c45a88cf05b213c433c843f00223edc4cc80c312e642cc20785011aee11848a284c30fee23ac3ea855b066218943ae40c38c8a311a048c679002e10fc0438011001625e408f8985003e269488a897712e6024408e8af106b20d6c4c08397048608642ae84f10a06386c4698883122a287432d865d0336189409286fd05c61fa2048c4f1087e1a5406b8c2711c2272476d855d188d00d6022811f130a007c4d280170a22289422680350a92442c0fc8b27005a04ca01ac11f130a007c4d2910b023e261400b8511144a1134022800b12f20c041fb89990d7a187433a8035131a024409080c3222a25cc7db8aa322bd030e0438045023e261400b803100c6027c4b9826d039e030a090c4f1081e00b431d81291212244448680d711be27bc49b851b0a0217c439d4091810e047c4c28045002e06dc0f580a912e6030c13640358a8e10a473e803e8003048401a8091001e011411c830b00022d94103899d03a2151c10784291dc600c40328084840f0c6c55e41d1931a074400b8121001e08e40008a25006a0114185893912e606dc08f8985003e26948858087103a030e121867509e2187400f89a522be030c4698e25130224542df82ab1e65074600b85110242003c11c8001144a11340228999214e1a341fb8f7715ae152411f84ee800300d40228239061624e44b981b7023e261400b898903a2266456b8001133a1d8c4c681ff9516457a0e8c9890472011408f8985003e269400b862903fe0744578862707aa442c06b824304b23dec72e86910b7e1ebc39f8cb483ff005c4c681ff04da090c7f6825883ff047c4c2801f158e26920e8c629006a048408f8985003e2694563804504720c2c49c826d06660964348910b00ca3b543b08390812300d408f8985003e269400b80f10b2a3be40e8910b1302090c12c893903f225cc0ff8989040e1d8c4cc8bad0ec2245c04889a2840f005c08f8985003e269477c8259006a442c0fc898901e2074449c89730632012c0db898d09e2160c28585031332235c56b8901173a26720ffc03501e2047c4c2801f134a074449c8973221607e402585951302005c537898d03fe08848af8a15139907fe08f8985003e26942ca910b006a03c40e8893912e607e40258a6f131a005c4c08ef904b20c640438243159206dc13b8f2d0ce6) (ReplayFast.packedGroup 6 0x26043b3832f024a048c0fe80f5177a0e144b981450c2e186c2df85370a8626442f68989091e10fc04b871f01b6037c0bb826f0ce612943f48307031607544ce86fb0d5e33e43ab87e2831719cc4cc86910c3a0b343a58d0b139905de11d82bd13320c3c5f9899c828b42b40538a6d04cd03d61e589a50ece0efc4c083970ef20fec3e3899d01ea25ac4b1888913c60d943be82790d562b14825412392f21de4091858912e60e1472c81f100ce17bc0c380c51f9a3f1c1198740824726944c0832f0ece048c4bc4125877e260419783cb134a1d9c4bc8c31072e15c40928123957225444418a3106ca33f413c8123132104962b883cb134a1d9c1df898118620e5c2d1859709222ae44a88a3101ea1e6c4ce86f50f8e139c62a412397362bda04bcf390eda0cbc21f851f11d223944718a210fe222d44b28343044209bc1368673006612942338465021e025c24a81b91a56135204dc09b21f103ee3e380fa823b2b9443340fb8d16139c3a6874f0d46192a07ac397079633ec4d2409b8d8a3f2c4c0843b0456187431482a107a218f44c4867304de3df40788d8f04810046000896f013603d44c482f7002e00041928317133a25e400880fb048633948c28fb7134a24243dc891515561bd47994101835215ba07dcf9f185d004661780fb134a3e7c61783c916ee0c8c1888f31001e00444d1831712f20c9417b826104d204744cc81011af504863b6846a8203267433a86c10792035c08081b1035226441ae87af12761efc4c0876d10ce28e45d98f7f12a21bf437b84cf098a089446f8e8f178504761e48b771e62003c0248fd108561884226835908fe06c425687af09de1efa07dcc2f01f60f241ac40fb93460c944ce86fb062e25e43608c2f07920bdc07d81010352113408e825104c2003c75089991eee188425f8737126a278c25686ef1ff2219c4c0411d820203ec52340f5802e00040658c2f079203d45ef83550202291a07ac325062e25e41918c2f05ee090c1308269133a19e41e4844f1922264421f80f5023a269471186fb0f8a07a432e891712163edc4cc8121056a13b43718648824332444c8835901ae06c470486170b4a263208ecd7b0362217207ac3c91922264421f899d0cf2268c3609091134a35ec06b81b1143a1ebc49985bd0f7d032e00080a5813625ba00bc00112de005c04dc0231309005e00687210002005c07a8989014a032c4cc86eb0ec2026a07ac2590d0e26fc078c3c9186230bc60540cb8002003422780a51332026c00b8979089e02944cc822b137e304c4c083cb134a30c4043839713320cbc061902110d61dcc4418a3106ca0d9c13e81970f361e7413c8281026a1bd42df856117b61aa428a40c38e42261a052c259137e1a045948c311e1e3c6204dc001001a005c4bc8c130136260204fc87310e227bc4e78efe8137263401dc32f04562c64409401794fe1c8400b868713121a0418b825912de0204655835b06ae0f2c01d8b9b001e20741198c990146026c053821f0e3a19c42948527013e0adc05287850dd217bc25b8612813f1c8450382c912e60e1c1fd89a32096254c30c403b9826260412c8357079626943b9839701021c8400b86810d0e26bc37a871d0d4e1a8c01d89a32096344c4e0403b862e1d841c382c51832019c62f4035921e270200bc31704b23f1c13a8b9b06ae30c402784490cd9003612c800112de2674893800d0636008c4c28a891f8e2e6c24c400d92f226748938259000225bc0068023130a304c54483251302262413a826f1efa26fc197803300a60e5c1e58087134a00d41108b9b002e3c3c007899904b6241421e86f506861dcc4358873110628c445b8b230f4209ec1408cdd0982104c2314035975611244ef8240802f14dc00b4023803e10b200bd12704b20c943e38b3b17363df44df83f9001e0d6c5fe825b215a14a430c400d933a449c12c896f131a00144c28c1315120c944c0827504de3df44df832f06b600cc1108053072e0f2c06b8343010e269443588730ee6220c51889d706ce0d94087818b04f60a0440789310e0a1e6a000c00d133a000412c9127013d0006000811f130a0034011899d003e269400b8511089a00d401d898900a21a3c04f8255004201fc88540218d1e0c4c796808500422a3201dc001001a267401180170a22113401a899912f2260401d8243175a247c51090208077047c4c2801f134a005c288844d0002003401d899d004600d44cc89791302442c1ad8357010e012c06b8397173e088415d898d01861b147e440c3865e19dc21f84bb07a2242444188df1c72147428f82dd0ea6171c62481948077267401180170a22113401a8999023e261400f89a5207e00fc4c4803b22160d6c025832709ce035c5cf81230442151415d898c813f047c4c2801f134a27dc885403f8d1e08f201dc2431332005c08f8985003e26945d689171392442c19384e7024615145c3898c806b00fc04f803b007e09545b2868b054e047c4c2801f134a442c01a804b064e139c1a987d116be02bc88c86d900e9027e01f82550d16047c4c2801f134a442c01a807f028900fe34582a71df23c3c0078045173d00ee34582a71302047c4c2801f134a005c288910b006a012c193835304ee088401d87630a9500ee88c8973026204bc055897716be160c35586d7201a268a01ac68b023e))) (q (q (ReplayFast.packedGroup 6 0x2c8c27b84f9044e0b3409b8283090e137a07ac3850b4e25e430d86c5045614dc25d899081bf03d406f87c701e32dd420540df81ea269407880df12e503d661883fb17b1037e4d28f3913221a3c06f8bd91f9e1394882840104b903c61bd8385130220544bc40df9e722ff44c840c393321c844d2898d04a2095412183e716761d844d180c301be1a3c07889731e7207245f4899112ba14e4510883b1506015407a8403220a012421483a7090a27340558a13130103d661883ff09ca0e92078cecb08060f2461891c7009e139412e8a010481037e30e898d131203bc4bc80cf12e63b2c7e68403072e30c41df8067157e2602067c98908963ce42c481c91e262fa44c885bf12a225744ad8535122a1fc448180d719d6043c22b86008187269459d87670c3a10147a78a93072e0d4c618898112e6134c5ec832f17d216244c8844b12a2470c49f401d8002005c00880cb012e006c4c682431f92269400e899c817b14dc298401d803a44344cc406b8a6e14aa00ecf371d65006e12a82430036268c00e899d00d626948388b75017a057c0618973070a25e489e86c10ece1bec08e821910ce0ec41d9889112a2255c4ac8229044628c446b88d11a56033c2c580df117a29244e288a5060635dc21086790e65037e3118602819f311c66d90671aa5030e3b386fb0b1e217c7b28f3f0436245c3ab84f11332088432c89910cf23f444c440bd88062ef41cb83bf13020cbc08e80f512f101ae00d89a304aa01ac3df85811e3602f41108bb6817b006c4d18255003a01ac3df85810796267427e80bd1d963d742018981070a1db44bc8bd120521b044c889991fa226242258553099214ac2df8e6a817b25bc2c0838d11fe0f2c4ce84fd04aa25cc06781c91b6a39c44c485bf06ba030c4c08add127632d405e88ef091e1c6a061c5810eda2ae45e8895d12ae264441d88d7220a012469e406b87961ebc20585bf036e3b2c5ba89730b020e3447f8a02803b006c4d184fd04a20954121801d079632cc3de83dd1d9602144b980cf0156028c06191c704ee262434589991fda2644650806b2209030e11082651e862182035ccb30f7a0f7404280a3013a02ac5ba8ecb0b720f2c58a91c704ee00c4345843309161234259815700d604541c9401d8036268c4d28767003a1f1c2c080c3072e0f241a983bf13023d5c2288c83071a08844c88963238e112c6ba40c38036268c00e87c70b0225bc4d284fd04aa1144632821b132225744ab8221220a20ec46b80c312e63b2c7ae840313020e144bc902901be26647da8fd10496112c2a985308187160427e815b0392033c69e804117f900764d2801b134625bc27e8255003a1604061840b036e3b2c2288c65071a086c4b980cf132225744ab88ff0442441441d88d70d8e34f425f826b0c1d030e4d285810ece0e5c1a98c3117b2112c2288c83071a28ac4c8401d934a1d9c59d8b75081630c41df80fb17b2139c4c0899913120cbc30e8677082a0074092858f013705144bc401d9332262420a8677065e048c7a18f8c803709544b7801b0f92030c4bc80f101360f2c00e40f18f920b844c080c312f2037c8788973065e09540788cb310ba3cf405580a30e9e09dc78482210bc605de048899081e31f241708981018625e406f90f112e61de412a801d045a102c05580850346069c22a8583065e08ac4e6809110e626444f78b830a6a14bc236898881bf0cbc339868f0d1626244cc861d082a049200ec9a50f920b844c090f112e61de41cb8c31010e2f644c4801d08a9030e1c38bf50dbe34c47618c31171a02ac686401b84a20954121899d003626041df82e106fa3d7404d87b90806284c4278973134a2b6c04e858301860a6c06f87850591037e110823b2026266448b8b2481870efc1be837118ea02f456e401b933a1de400d83cb0f722fd44bc821908a9006e197899d04a2095412189a50df61dcc061839707620ecc04d80df131203c40079105016226442788dcb12d6258c51089c911820d046918d591502006c5e340f19eda266459287e5123d037e04d89a509fa113c7118553132232444d28e231322113c22584c90cf21dcc37d8085010e203c29585bf1a56296451b896719e6233c34b865881871de4078845481371f1406f8b0f0815025e00880cb002e025c4c6835701860e5c1e583bf1302026c4ce89a5195a33ea078c99d134a1dcc197861d0cea08644bc8387183233ec4b5896312ce28844e4890b1182233c6f783410fd63bf411388d51b15026e1df8981065e30c404d87c9181a26644c4861d0cee10540928979163634c41c386df04422e32061c3bf13020cbc1e58c31072e268c061898901e2062c4cc861d0cee105458d822104de05dc2b8812283171a2c07d826f04423d5a078c9a3134a1dcc4ce811d19f62ba44bc89631332278c42f823b0efa25cc3558a0681870efc61880f1181a013c346899d04da088406140ef8cee03ba0bbc9890ce62664348861d082a04944bc8ce11346048c2c0858f167605161c28972824b08ac58d41238eda262433989990d22187480784150e42396c7c68b1b09e613d435986c30d95025e04b8fc881bf07f43e2840a81371f2434586d7215a1d3a00ec32f0c3a08ac33b8343003a2ea4435409781960f9c0088017000225bc04d897906ae0e5c1e48c3107960f1c1df8087134a) (ReplayFast.packedGroup 6 0xe161c2897886ff0dfc4bc4387872e2f34552437985e61c6a0dcc4f1066a126c7568a1f038a06e41d58de114110dde8b2819d07c1065e3b6858f0a12237446b8a2112ae065c4e643698c32185425584ec832f065c3178a7c832f235c4ab88d3044e08bc3b6832f14fa283435986c3032d0afe04181e522410a2e14589788503160c2e282808247048c516412f844e08bc6684025857e23dc5ee839701ae424c4a681f7154e0114012812e85bf09b413780510d210b7616e82df11ed06fe0ce81be86bf0afc4bc435d8b26111c343801d168e003a1adc76f117d02e609880b90265070e0e18444863f1b9c1c387c3063e31ec67043599fea0bf43f44357866a28321aac5d70c290d4e04f89ec868313843418aec866f1b3c38586a91b3a1eb417585e1010a0c4c21c43318f7617743d843218db625e2122c3ab048a23da169c73b05a61cc212cc4e104b10c662ee871684771a3411d8f2e83bb202c42081dc86170f0c61542e5863e0de420442e3872e0ebc202837913010b8627880e1198a2eba16bc4e115d50aee3b386c50f010ade2cc82b58b521242155c37903ea166c0a78c0503050a9e4e1895710d6220c4ed832d0ece0ebc55c89c1162216146c942a38d822cc214ec0e11a050a5e75b867f0ed62f947484283a06e3f8a140c98322bd09f630e8d371a5509ae1978ffa84d3171427885cb01c232bc196807d171e0edc70688e511c60d042828d591dfa348c0e988d112ca18dc41a4267847625e2132cae104bd09863118f9884bb171c8b9425b89c21eec308425996ca186212ac5c51462237c6e581a90f3e1d543a9869b0a31094619a83af1645092e63c8978848316043bd423f93b6245432e865b0dea35bc4d6423d887e237c48a8dd1211508c635c85bc845b18742788ff0844b0c7c4bc421f86f225e210dc6d117dd084e88f80f51125082e1eb836e83ff0b943d641f38faa35b20f1c38712f1074630e84150836362a08ec3af0239070e4548d348347068c30041a98b8638da0d1c5570bfd067e0e181d7100d066e2b98500832f13d40cac4f313890036006897a831b1dcc1b3824f1741062e0f181f283131384607415f872e0efc2e5897a81a300940684157800225ea059c7730165051669189c4824b28241da80be8247308c442412184ae2fe2077c1c1076e03ba08ac335075e1dcc1b38d1f0e55043e390897516d504163ab818c81f707340de830681eb24544ed89ab04920e844d640f187460d32077c0dd042617240cf40df944222747868e03223e0e8c69d40cf8f8a1e3a061c04b154902f624f861a81471da43b588bc80831ccc020873081330cdc8cc40698f8e101c0348404812f07ec2a48b53080e10341e583c9186202b462c8fef0c3501a60f48b4280cb449c3a640638f8e2be2020c099060d00be3de899b16ea185a010c7bb11d900763438af280371eec539401780fa3b6a008c7c30459000604b82550196004400b800112de006c4c6801d079600844ce802f1322018c05e80a310ba0d744d1806913021db43b189990082412c0618f7f0b8e019420182210dd6027415f40c38002005c00880cb012e007401082550796006c4c6896f005e018c05e80a310ba268c1ae8991133a2664020904b0382171c6bd8a3f1e4625cc49d838513021bac03240bd8f7e03c2051c5bf00fe26741e5825512de17a4247856d0e362aac3dc89a30ec626648258b8b00ca26045b0837706f237b2032c76d13823dfc4ad82210456240c4bc8e71140e25ca031c0cb012e007412a808500c6005c00080110196025c00d898d003a0954042818907961ebc3df87630081018e0d88d7a8083000400b80110196025c00e8021133a266433a861d12de006c4c6802f13220f2c12183e710ba0d744d1904b1af6035c7918ec712762604197876d13823dfc4a8895912b608ac48a8a0d11a2240c79984f70a26292c37e8b81060d00be12a802f010a092c2f385350a5e14e4225402f87963284882899d04aa090c020802f1d86100c4d181b71d962dd40558973097a16244c08ab912a225744ad89151442240c4e68b9d044226247e78f6d0a7210a4339899908fa187483c402f879644140178387070a0de403289a312e626043b680630f5e102c2df85dd036e3c42031c7bf08022fac0e48589124633c44ad402f87964414020807f19422674128825512f200bc3dc87bf1346018c1c980a3196a0d7438d848f1c0d018e0208fcd1eba018c151898102422662051c97913461b044b98393072a254c5788957131214a4292890d1f6e429a017c3cb19421ebc20585e31d96055c08a8761072500861e5801b131a094412a8cb30f7a2c541ee80850156028c3b180bd0d1e222c8e382bd048200bc01080cf090a148c22640bd803626343de83cb162a09546598ecb07ba02143b189990c3a094412189890cee02f48828ca1019e178c16b8aab0dea1c2c32c8491123e28840618979022a08ac4e6898081870de406140cf8f7a4402061cb730dc2041205ec9890f7a0f2c3d789910b7e397406b8d7a803b000400b80110196025c00d898d12de00743b1898d1332030c7e4861d134a263412a824301be262422580bd019e03bc04d40bd84861f1c5ba840b072e0d4c61883bf010e139c4c080f512e603ec05e899081f70cbc33b87670c3a2eb448f89171442222446089cd06ce)) (q (ReplayFast.packedGroup 6 0x269403485990ebe017c1fd8761133226341158011130227b44358871110628c44e780db131233d408a800c81b700bc4d282b512de1d844c680690f82166402f8011130227b443989ef10d61dcc3af89990aaa138406d83410c3a17f427882d71321036e22788df065e186c30b853d0b7e26442788a811656036c6ac8a570a3a246a008c0690b32017c1fd875f133238443e080690b32017c1be878f0d560cdc27083fb0ebe2664115802f10d621c446f89cf07b62cfc1be8673064a2f64785801105da2f8a1edc7c100d2166402f837d0f1e1aac19b84e10ec2263415a896f0ebe0d045858617132216fc2b68caf16c225ea19bc0690b32017c3b083fb0ebe2664115898d13121054708809f813e21cc43889ef139e16e4320431597ae2dd216bc5d716fd0ad618a853f0f8201a42cc805f05ae1d841fd875f05690c563e080690b321d7c02f83fb0ec207ec16b8355056b26644c88989131a47d47084205a24e1d3a02fc02f00bd01a601789a500d2170a0c6cb650a7e4482034c7c100d219cc7848325031a1d3c4c484db092246d452941ff8e1a0f6a074c1fb081901a6074898106fa01a2074c0e90d9e1d844c6802f134a1de422a81ff044208ac00081e3044a25ec16089ed04f221ac441825083ff0cbc3e085a7131206361928af881d33c2424887c10b521d7c4cc8afb06fa260419783fb04563ee44b98493005e26941a1886b10e621c444189ef139e03a43b0898d09aa06341d7815681d3187c35a863c805f03a401785d91e1100be10281ff0f8200bc58187ae840b03a42cc8f0881d3153c0ff831503f60cdc3e080e9056a1f040ff8205062a00bc2f08b43010a1d2c3d48b5c862b07fc3b087c10a9e08145ba8603005e0c542f08b4300c5180e2a787c103fe08145ba80e9066e0ad22a7c1ff09ce2b8c3e087af0bc229e218ac02f0c3617742a74205862a321a0ffc7c1040a183c30185a909b62ccc0ff8b6512de00544c241ff8e2607fc3a54603866e124410287c10c0517c62ec85f08c1f08143e08f090c0717642cc85f18c2a2bfc57e4205866e17c42ec82050dba1242102c761040a25bc4c28005131908164c985f10bba26443bc84550ec226342f885490b7e08122f8c3370f8217c426d84e70c161ebc3d58713010a06ac2b784908be326142f887c1066e44ec002896f03f2185c07482b48be30cdc15b87c115fa185a19bc7c1066d17b627888da8b970c4420145c7894208e41af45c3803e26122e0caa506e5008627080208b7b29ac4d245b98eae18ac28245a7882a0d0c58d88730eae27bc76d44818a8201443478929088e01ec24045958d8a08ac4304593891221622a3c05117f2125c12b8547001d161e0f78972837b171437d915f0502073446988d7037a28c44808dcb1682356c1da8e3c88e7012c05c8fde833b0c5c0f1840c8083067402040c9819225ca0ddc89712ae447c8408473074606ea2aec6f105a2290c7628a088ab7074c762811686ab16641aa446588ca25ca2abce010fd1151e89880b88a73169c4b942158cea0852295c5430682313a294c1f512e50b7610f837085a30b7439982cf05a223da293ca51060e1cea194c68f06d501a63e3832900d108ee18b823a8a4b00742c9800e8a471c4414582f487e307ec1f8451d8eea248228cc7c705ad145613c82c08a270bcc5b2446b88ca4454608846a8a1b186c30b85d70a9d142e3848c14821b136c08645018f8e14dc2cb85d70c2a2dd4295844b11f50e6e2c7839b0a1113be1d7898089bf1b1420a822b00863b6c3ad875721ce27fa021c22b0d8a237446c8a21139e010c4ff4329954a07f419440a39f46401405140f181ce03c214bcf15052d106620a819684eb1aa41468084847f10fc196861d0f2208ac3c98aa910d610644ed8915047e0d3432b824704920394342426584ca09d200bc4f1002d0d8e005829f058501fe03f888b13ce0d8c7b0402d8a1a00b472a41d1883a074226ac41d14e900960128978863f0c7c4bc423b847625e2172c2e512f10b8e171897885570aac4bc4333866625e2103c20712f1130663d8978861f0c3c4bc421b843625e225ecb5512f112ee5a28978896727ac4bc44ad972e25e2252cab712f10a5614a8978851f0a3c4bc44a1a13e25e224fca1912f112664788978892f27744bc4495928225e2243c96112f112164dd897888fb228c4bc431d863a25e21a2c6f312f10a861a28978841b0a841064477993225e20eac1d512f10186030897888eb26544bc446d9fce25e2235c81912f1119e84a897888cb326c4bc4457a0de25e2228d04d12f10556150815485230a444bc443b97ea25e221cc2a11bd910be68c8978846f08dc4bc442d9b9e25e2215c94b12f110a64a68978882726dc4bc43fb99c225e21fbc94312f10fc64a7897887bb2dbc4bc43d1962625e21e4c2a11519019e0338978851b0a344bc42b9857225e2186c30d12f101d6150807485270a4c4bc43c78daa25e21dfc6d312f10ece15086ec80db01b44bc438b871625e218bc31712f101ce150807285370a8414d429985420a62163c2c712f10b0e1618978858b0b144bc406f80de25e21d8c6e512f10eae373897885830b044bc42c9859225e21c9c2a107250e96368897887231b844bc438d8dbe25e215ec2bd12f10e061c08978847308e44bc4233846625e218dc31b12f1) (q (ReplayFast.packedGroup 6 0x294c102431fa24e2de2102c989131a1d7c4cc84910f861b74364831f0702089488982048d9300443e186dd0d922e1446e86cd94423842364c3890b661e3a35ac5710b061ac61c4878e86d71a0c1b546af8b6a29a2354c537054a14ba0f7c05f03dd013e1ec831307ae02141ea804f065209942da469b80ce060a34cc5bf01ae255234bc2491a8d1a1606485390a1d010637d895112b2245451888d1135634ac0208cee8cff17a431245eb836217aa33ec6f50c3d19c637a861888db052c2364047808e031c099452d94b614b2335c1eb010902be02784e300ce02ba059c0b310d5197603782c886f318941bc862082270ed4089464b8bc202120dac1470369191e198814706e1191689386668403177430f415b82b608022dbc15b0b6d0e4e0ad839281a7056c069407582b601d2038c15b00e105f60be89728307060c4b9417f82fe25ca0c2c18512e506060c0897287170e2c4b945ad8b5a25ca2d5c5ab12e5166e2cd897283bf077c4b941e183c225ca033c06712e505d60ba897282f305e44b9406d80da25ca063c0c712e50336066897282f705ec4b941f183e225ca0f5c1eb12e507b60f6897287070e0c4b9437b86f625ca1c4c38912e503060608972818b03144b9406f80de25ca2d8c5b112e516ce2d98972829f053c4b9416d82da25ca0b8c17112e505260a48972828f051c4b9416982d225ca0a6c14d12e5052e0a589728bdf1e442f743e58f220f922f5c7910bd5190e3c8871e8c571e4438e46278f662692312c7ab134918863d789a48c3f1eb44d246198f6226922f0c5e11349183e3df89a48c071c544d243d787ae26921ecc3d913490f3e1e789a4879b0f344d245e38bc626922f3c5e7134917f638c89a4878b0f144d243cb879626922f8c7a71349177638989a48bb31c2c4d245b58e1e26922d0c7a91349167e3d189a487ab0f544d245998f7a26922cac7b51349164e3dc89a48aaf1d5c6c5454f8e4e1c8a193c823002101fe193807e82bf057c2e144c1800a2d22097c22b025d123624684c0893f0c5c24f43fd8f8e30da1a0c58306810cde19a8336847b1dd411e42318cf608c212cc54904b1066e279819a85630ff41584329864e0ca218fc48d063d018e19280628a57152462c45178cfa1b3226fd12715b10c7610f831c83ab0c6c0ea44af864e222a256c6cf14a9127605084ae892715c44f9433ba0ba269a14bcaad1386225c88f895710e2218c19680230602269c157833b0746022c14b81d88377272c4e181ba88d7447c2ab418b831625ca22ac5910e4910b62ec89a487b712fc2fc4391931a00144b743858f6e26921bfc51708890dbe3dc8f5513490db61158aad13e20aea1a0c1c902cd03de288844f00a21a7c7978c2f03ca03da19fc36d0b8d0cde1cc834a8417082c4d242cf86960b3c0cf42c3918e0b0a198c37f12e5082e145820a863312ac27441938326333a172c2930d510ad63dd89a4855738143be42a58bba2692151c3250f8e03a2012c26d0486231c0124287a2be2e1434f425b987a25ca0c3c18712e508fe38882ef0cd508f635a8fac8437464c81e41f58ece3d020f7c21f06dd065e29e85d70c310456272913681f31f1c29540db8b4225ca065c59f12e502de384848480bf0a2c5ba847c802b0cb43bc86290b86261400d89a5133a412c00a80b71302017c1158aad01760c047a982a316ae21c41d183a106761dac3b4849d10c6292404582ae816f0cb41cc89c106723c344ae405f930a170c4d2801b133a0a943bc862920960cb42da895d0f0615c402f89730376270c19f405f86fe07bc235402186ca0d9c143813b0b25006e02185c3134a017c052801b169614fc2ee849109b618643088b65096e1c4c3a58a9d0661006e0ab80a500361134010803f1311008600d805f0042124426d8991008600444d18069072202dc2da891e816f19dc21f861d0cae1bd418d874a80d308ac4e88aac8037017c01084910b862694021801b00d221ac4ed88f7048602da034c793072212b200dc5c3134a0e5c00d40218b862694021870b1b3a17841898069224e00845cc40698086170c4d28c7d072e36742f080a51322032c4bd86930e42113401f89890cee08fc10d83a509ce07fc042405f8b8626944c285d900be01a44b78005131a165c2a1825a80d313842e189a5008617642a48b1704b1017e2e189a5008600bc4c680a50a8a165c2f840438e421f1c2e1903e805f00bc469886b1312105400889a313da2e1c4c08991008625bc26f8005130a1424155858f12e5010e2eb853f0a5e03e43b8402f9312105400889a3005e25bc02f85710b3625cc0218069134a170c14a8197130101a64c4802f12de29ac22586770c3a2c8403440438d8a08ac708804310e2141c4e78e3280bf00bc4b788df00be260406d81fb022a1b244b941158022268c39081150b7e175c4c8908b23ee003208ac61709ce2a942ca82e481b7170c4d28a6b063219dc30e8069847a264202fc02f12de00444d1876d065e017c2e189a514d60c6430e87cd1321017e197833f005e25bc0fd887313de01a430a85d700bd01a629f805f970e2642017c88313b610542aa80111346137c0028985000225ec196839b12e607d4155842d0b360e144c083970eda27b46be836711ee0d946fe8871026a04fc1088183105e1f6402a82cd006e1f7a008c721005e) (ReplayFast.packedGroup 6 0x270c44b887111a2273c43989ef0fda237c701880f0fde1fa446687fd01fe1ab435d8a490af615940b2832b0a0d03fe33a861d09e218f431d82cd08360394268852101fe2f721efc549070a1a1c1ef86250d06180c0f382b70c290f7e4bd832d070a1784341861f072e26c41a5437980220e141c585ad0f1e0f1c1d58491085a15bc0a781490c4a18841bc85fd07bd01962da80648d4b01442a48e5112d9005600a899883f307e45b3466589c2199457c46558caa2ab200ac001002911ee198847a802b268c00a897a8d47187c4d782ef07bd1a260d7896c890b16d42424655844e08bc78086548d0715242fe860316ca021415b8c5684b31764017408381060962289c385054a00bc30a85130c4111ee105847b010911c623d820b08e2061a338c2ef01090f5e1e28b5d141602141b5c3d704010a762cc836b053900b60168518862b0f2c18a41078bc2041a332c00d0c2109662f082588cbb0f2c1ed4503864a449c30785028c8f14a430783c506f6101a322c1eb03be0214198820a8bdb07c40f0820b01090ce61cc80230eda0cbc19c86bf13da3f941cf886b0af2220c6c943b38b5a0e141c1878f0b0e00442a486150c36178488984e3076602141eb86a48bcb1a8c495458d829e16342de45df875619722dec14f0d36060c55282b906e505e60a781790b1b07c451a44a796b2101214fc26b0815002e005829f0b8d0a462c6805d0822356426188d7094d0a36135862082f30a840a7869b028d05d6112829105820b24146817502f205c4033806d010a1024628800e8b5f16b4358459d89720b222b6c1ed030e04a40be80db16e115665a185588ad7168430b454d8b6201bc0c34147946a051c04245038b6a1d34273829c89cb16fc33844df83e20212186c405080e0c345ba44b783fa3882256c32304d5124e65f817c88f70f64323447180ce0212213c3970c3d009e16282c1004e01c21f0c60f03f6012c13583db881630bc1eac5e10c410a76135829c86db0a943104327933a266433d898885c316d430f42db8cce00bc224429d8b6a166430f41ad89e203841708c27053a23a46f08a2111021084556834f11420b6c42481ac8243048489842bf953e0afc1508084861714e429b852905d3109c0c3429b86f6100a131c00d0e8e18343a44075872601d455284e714350456278807d0a0501ae2f08618805f0a94312401b854a01aa006c00d0022268c017912b133212dc24886a3225a010c3558571003608ac0cb87e7131219dc08a400d8022268c017912b133244b42b887210b86065c1b68263001900be02182e90b86065c14d802f13310ba62b480430022268c35582e912f618841ea849313010ba600889a30d5615c441f42bb81ce0f8214dc01113461f1c3558571225615a44f98981041a270c4ab87810ece0f14310420d9396055a0cbc01113461f1c355857109c2083489586890ec615a42b5898d13e617b44c089910a7a065c58685df16ea2a945a18c430e99083600889a30f8e1aac2b8829b041a08944f984bd13010a6e25b84910d460872017c597005e263214cc04b04d70f3c1e6808484c7268c4c489990576243c299421d8d1e13843e38a5c805b15240288c35005a2fda0d8c009008a09b40158133025214fc0834115a24e189430f860503662d6a080c2b50b7a1242050c3cb0c4101fe3e1807f0b6a187c1e78b43079a02141b58625043a178c224864480ff1f0c050868300fe04043c58a62820301fc1c4837d0142004408084470ec209aa080c2630e220284272808509b21c2403f838906fa00442488761020217941354101822a1c44050826309ca021426c8709092204043b0807f07120df41748010820306c40804151892205444fe426384c61e2c03f42638f860c7a08ac1150b3a16bc5298490822b1d7c03f85710712078c1be80a10d06004408a844704c615044b78999131a26040e489ed065e08ac5f0901310e600cc41088ff13de044428480d7081e255423f85bf07b5098e61d8c390b6d069668d847e822b01fc1c4837d04d60042081c48f01060a6c185407f8142087434187c300fe04543c7856b146a0c943a3840d080a1c440d28c3107c901fe03f80a10f860c942068405034a1a0c131874d08e2137c08142638e2219946068084820713943a18ab3010901fe05086830cce1c4403f91310f86404203fc0a10d06199c388866d0f860c9403f826315663cb203fc7610022028434187c30ebe0874245866700fe1cf414c854d0cda123c1c68439118a0c94121872108fe3d8400481030a6a15b41ba800d0436260203fc0a10d061d8410e86670e221f0c3af8011022a1b443c7856b0ad201fc51a82e98a6a09aa14cc47b1e3a120a03fc32500fe28ec042426b931a26441358980843b0a6405087c30d060c9c1748683043a199425690c909210c9e05086830cce02843e187090db10a663b080a10f861a0c14c82e9924e1b6214cc6830f861b5c27284d909221c2436784ad064e1d1c174829904491b5e34187c315ce1b5c24846d98922136436bc6dd063d17ae53085eb160102863b080a0840b0c9436440a1840a262424587c30ebe00443908999131a0034192832d0daa0c7c36884eb170a1b4c05088dd03c60b245108c948dab263420a809f871a08ac355809f15591b4e1158ad517091b461c480db0f1d1b260f6840c840b))))) (q (q (q (ReplayFast.packedGroup 6 0xe84028887d04990bf62c08157065a25bc4ce831b05fa2624028868f06121acc361838f12a225744ab89db1442235c5568d911bde088411386390fb609c45ca881b048606621c7c58102ae0cb432a8e9d0efe028c43588731386122447587511152276c48a8903112e24bc748835d059e0fbc1d08aca859f0fa4167435d931226744c884410902195c76e8706861316042128783044208bc113895112ba256c13889db1442240c1218d9111ee0b343ea83a1033e3b7c52242fd8b020cb420a9187215e36fc17e86b30d861b2c6cd8aa885fb1e0c7c689570ea22ed2071c96f1332038c33a867b130a005435c83090d721c841c7898d0f9e26241ae82fd03de16c4065849109a2180c1ec867e871f1ae45ff895d113a288484b8d9102ae2ab4166846a81c7266400a898501c61ae4184c5890f06257406f815681c725bc4c28999002a0f6c07186b905fa03244cc8985002a1ae4212822108ca262402881ef0ae21e0c4ae889d212e0c24058800f00da453217ec7ff1301038e00a81570992266435c8425176221ec18282fd0d721cb474c80a31e0232e44758e79059a067c071838e873b36441acc39d059a0d621edc6b9131a2ffc4ac88d116722574510889d084a3644184c2cd08d6055a15bc2c90582019c03688c7211908662d0866683df0cc4064803a837316544ce41658c060b9201dc64508e1005600a860f03de00444ce81b903c60df44c0803b16ea0fe425e8219133100ee0f78761002a07bc15b81650076266215bc60f0cb900ee30783db03720e5c1be898103c600444ce860f06122634152802f00760adc4c4853d0c2905960f78999002a183c4b78123130207ec0ce811f02ca26342a285a50c2a17841528acf08e609aa0b2c22b002226744e6821910e2273c409898902ca25b461a85e1054a393a0dcc60f096e09ac0dc44bd8bfa187a22cc1d10a1106e630781f90c3d005e4c8897b131a005c0dc4453930226444bd84c113190ade15b82190c050e1634d8d29030d0de64c8897b022a26320f7c1ef13450d3e18b8512862b0c5c25e42b383fa151423941f9880e10140f488b883df07e400a81ef0c1e18820fcc999002a07bc0ab860f072e0f14135898103f20acc4c884b7062a026c296904685670acc4c0431593020cd43b68393128e272c0f3886b138626344ed888312ae0d2c1b28a7d09fe0c52159c157066a1db415989471396079c43589c3131a276c44189570b1e0d2c1b28a7d09fe403c18ac21105aa1acc01042b3810e183c07a8989056614dc29c8afe85670cd43b6898d082a27b44a38de31bfa21ac43989c301ba21e444189ef12ae0d2c1b2846f09fe0b5479241f9802a0f144c0826b03fa0f3c617899903de0004307896f01d214ac0fc899108e615144c6855f133226242788157002a0f144c083350eda026c362822b0566140c6e6899c83f3266400a81ef04d6183c2958989079e30bc074804b078a26043b683cd0a7e06340fc8aff133a412c2b8817b0f02255c46b890d0cc225dc4c68ae100360e4c33183d083df266400a831506f20a942f08c2f03de0d3c4c8838506c2055c307839318b6126a1c2c999002a16fc15285e1185e0c541a781570d8a26443078529098208ac810898d10d621c429c88df139e114c629899d1e8a0e12229c99904561b140ab80e1002a2624034851b0a061d5c193863c869f26440ab80e10c1e0f9c4c0832d13fe21ac4ed8baf069e0eec10ec52906f610220f7c2a51332005418a83791322055c07085e1185e10b42df860f0a2612d4756832d13962634435887310e2270c4ed88df13ae273c4ab834f03de26043b684531312150c22c8085070a187412383bd09f208744ce904b0cea3d144f9863b045e1644774421d8bba087222cc1fd09c6186c2b88bcf20961e02229c0e117f61e5428d851f0072116422987571b620b3431f41ef8c1e087c0f7452d90f226f48104379802a0f144c08315054a26440ab837910de21e218ac5e1002a183c2968015054a178418a826b12de07f423985450ec90c5630783cb062a2b3a2afc6a508e615144c68419131114b656781fb12dd14863b58769083d144e294809b08111346301861e87bf168c59943b389c62baa1c2c5430c1e187c31085fd0c0617842168b75010a12442718b0686f30e5c1e291a9175d0cae2cb849083cf035c07086a9132103d6152860f0a7a2c34146408b8bc2185200ac08b0ec20052045c0f5002a26144c6800512de00444ce8385133200044bd808b0a7e00bc28982b720c6180a045c015130a2634000897b01ea00444ce808b132105961c281650c4a1a0c0f3868881170c044cc86bd000a25bc11590630f260cb4435887113b6218c4e780f105520abc40989890116016c02c8165072e0d2c1a682d5042203944ea4165870a188430f85e10d05022e4cc87931386225c4b783b313022b0413d808b03b103d600a8985131a2664002896f002226741c2800112f6272c435891501ea0a9429f802f0c42144c37a8397056e251c30180d70c3a19d429640f5800a25bc000837912f6272c43589db002226744c891f7131203d41ef40ff865a187450689db1fca147419b877701ca091c4e240f5939621ac19684f10c3a283433a80f513b603c44e188971c0603fc407855f1ea103fe4e5886b065a13c430e8a0d0cea03d44ed80f123ee) (ReplayFast.packedGroup 6 0x10f411f406582ae262467a91270b6a0b844f08625072e066c0d988f911ee0c4c06b824300ca40bc35784eb01560ea443b407982ae2614003899d0602266435e822b007602ec3c98397073221c44c088630706323c15440558ea6097201dc007002a26644c28009934600240ab403184860d42004c793065a270c7a9889712ae16142ba8f011ebd001e00a8999000e26140048031133a0e342ca848502ae00ec1c089812276073c2c189cb10d621cc4e189db0fda225c19b83e302ce2b041248137238900ee011896f02ae0cb40e7899d06360e343c787610ae226344e58ffb10e626443f689ef02ce0a1c5c2805513120b24028868f046608e4258800f228e16da018c99d063616541c6838b0f1e16cc06d84910002176404687470e96187c34789c709d500260ab8985002a001c0048031070226041cc918c80632614003803b130a00540048007133200c433a821322760cb40e785832106272c7158399074621cc43883050fda27bc4e783e3101a201c6ef8a77083a158c2834031865a261400a8009000e266406f88dd2276457c5c28e2b050e26444c482f70a4a111c4da8239005201ec03082c88013001c4c28031001200ee3b083908013001c3b08999000e0e2c4c28015131a002489280a3007626041cc80eb13223f9406b807900de12442f1852f0a6a1504225407980f2066c4f6823313860b2444b8c4480f3061c0c281b703be04d41f784a111260b14441827900f100ee232819b0075028e892838b0d560eac24880b113020e640518247018e2624075899114be178c60e8fe481d7028c12383990cea084c19684f103ae295c2bf80eb02b21f5428e819f174d03ae2788d9101fe21aa063c4c9018e1bdc85040b188ca07ba004c015133219d4109838b0d260f1c04689810732028c1218247018e262402880eb0f1e0ae44c083990d26123c0cd8009001e02c40ac899114be03cc626812b0b3e069c0f5827482b30cb427881d714ae1f846794009801201b40c3818503be0562075c01507160f1c4cc808d13020e640518247048619d4109857103ae26443c3824d01d60ae61198476849b01b411c82c705921a9c25085e70c49075e1969187215e0fcc3ec87d50fd2067c07383d281d7003c2b8832d0162461c1f987d90faa11ac3f4819f11360f4c4818daa818f19d4109861d082a37f4554822f0fc21f54679819f0c1102361c58465011a11b4007408d80da08e41ee403b871600ea018c0070ec200c203bc5e312a900c64c28391131a001c1c58985002a266407589810062028c12180c7224a1e3c046868715a219a433689910bfa167c21e807700ce01bc0428491029215ba03bc981073212cc17b84a107da077c449818711be301c03b408d93321c844c48327011a10543568da30fca244a063c999002a028c12186930c0626bc337808c81470e643f9833703ae21e44ed89bd11260e74556408d865a1c844cc8989064e10546fe808d0ae615fc05188bc811b10546fe8399065a02341f980e3113a28841ac8aac8063261400380eb13020e644c6838b068e005439089990d560eac1e38061224a1554126851109e200c403b82b913120c9c1674077865a13c452b819b13da3f9403b820910d603942bf80c685731a1c02883c7224a0184075838b05ca128415c8497001e053435181810bfa19aa172c1df0292060215cc68700a2128424b800f029a06040c2856f03d60ae42f8859f05ea0212167c32d14ae0e6420a808d1bfa15fc6cd863b1552242411380c78a3a2712018c0c700da011411c8187006206dc0ef84330fe6128434389f8849b260439089991322178c2b78149049a149419382ce849b031c12642cf932214944c4841506a5093603680450472171c005803116e60bb4337843281d70e2c23280eb224a07be01d819b818e03040074199940a22a469a82d281d70f1c0b24007930a008c00389a281c7105446e819b1a6a028e16685a6811b132420a8bf107e6225443c88b111fe11ac47c84610bee22a41bf4007930a00544cc80e3133a25bc0ab832d000e263405180eb0d561acc3618635067a21ac43989c313b61fb444b89571d3a23ac74882cf07de0e6465c8981011a2a0c12640a3800e26340ab832d12de03ac35986c3014615c42c4857503de23ac4c083992322225443c8e91059e0fba051c007131a0664075815712de21ec4ce89890d1e014436186b30d5626340ab832d06362ae474e877f014626042448751115224bc12681cf05ca08843658271048640ec44a8879122e3a445ee80e506b90b9619e8b1d10e6107c3f68019150509360f785b1019612442ec82e4833303ac36186b302ae0cb40cc85890aea22f48c8824d12ba28847418aac849b23ac44a88791d220b3c1f78cb90732021c23d8980833303ac0ab899d063621ec36186b302ae093481d8e9d112a23fc74881991ac9093655c89811d3a1b0c35986ab02ae1194198824d04421b2c16480b105fb01b4007424d9d3a23ac1968827112a21e447f8e91059e0fbc0ccc4cb197103ae0ab883f02ae25bc43d8589019215c44e08981066200ea003c157065a25bc4ce831b0b020bf40038635067a270c4ab877f0ea6285a003c6730b02055c196878312a225744ab89db113a288446b890d1c022ab46c88def0442089c31b80070fb62e54428881b033203ac12188f904e2)) (q (ReplayFast.packedGroup 6 0x1d3481782bd040e13aa058c599052a26040468225081609ac02580b10d1e26242cc8225011a102c135804b0162449c33983970eda16244f986b30d86272c30e832d10d621c44ed8883139e23dc1b38fdb048e2e8206fc96f004600542c487790006001c06f8981078a087c14a8599209610a43c181b722622574145883b06e604d41f140df804600544cc8003000e037c4ce86b917fe255c48688d712a224544488227045e08843a2832f0eda162418b89891e5e19cc40680a30c3a155c72d413988160e5c135804b04da00c409840df8b320894046800108322624028868f157a037c15e8265022b17743a340b1801209dc15e848480f7000c0038015016201ea088c067143503fe04d85ec80f7026c03d859912de263418b81ed019201e4201854d09d209ac0338c28816313f401187790ec9028e3438f2e814310a41059130813b12f4042404f822203645c987d90ab6133c0d18d3480473f244d180ff0006001c0278015133202740508023131902860f18593079610bc05084bd094d008e4bd83170b06078c2c9896f06f2008c11082270146134431085e300c212442ce878e81470cb42c1918703920e5c1358a4f010e03644e58c0117c221cc3fa89ef170a00f2011c32d0b06461c08a81c9155a404c439882111fe27bc08b81110de22e1428487eb1a4600cc01180d71312103c4758687088e01dc349847f2226124204ec98d000225ec2c180a30e420c5c0f185930162088411781390812187c3108551034e0d7c04e815a82730cb44e5886b13b603c44b740b18cea0cb430e8593155a21ac439887113b627bc4e78b850c7e10744b7805d01e219f2051c31703c6164c4ce896f071a0fec1bc80a3018e154c225822118760b2425c85b68147028c2c984af01620a3207fc003000e164c0ce843b03ee09aa078c397179a09aa06fc5b5044a0a7206dc09b062e1b22027c00700060c5c027809b00d101ee04d831700d1017633a861d155a21cc4388b8f13de273c3f58d231a4e135468888bc809f164c4d14035872e316a00cc687183e44c41888120800700d40018999002a268c0ab8589065a3d4a001c035133208ac003801513461b1405588711386218c4e7895713821df40e390051e021cb45df87511302230c320805d10b6267433d841f0006006415782ad05f60a2201ac04f006a00544cc896f02ae44ec7088873120627bc3f689d710d6276c1158283065a07242c186d306820f8c5f090af230e1bc469180590046282453b87d5048a050a027c0070712164c0348323185e09ac0f0807a806b001c2c980350246260201ac04f065e44ec4cc822b006a001c00a84fd0da602444c489910d3e01443438447150e03da05dc26112320b62054c3351b6202fa034c405081a07c4135405d864a036a02dc58319b6051201ac999006a001c00a80a901be08ac30e8157134625bc05586c500d216240e4887310e2270c3f689ef139e255c0b380bb0c821e0402d805d09fa148206fc22b01be26747db80eb8946244a06fc22b064a055c4d186c5155a270c4ab89c11302036e2cc83c506f60dac2048621034e137a05dcbc5131902a64cc8015000e00d405485930456000405d80c78ec226244bd86d50156263435a8a3c815302a405dc99d1f6e1b3448940ab955a055a054c1570ec20cb44b78593045618744c68aad10d621cc5c789db13de26443f58d23014602c431286210dea0e5c1e2826b06960d344c080870492037411e8a488147164c1e68200811b02342028a71080d00ee11585830da61d6c7094035802a266401a8fb7121a255c01d83951346001c2c980351332048c054403b93323edc486893712ae1af401d8007002a07b40278989134608c44e082f713020f1414d4093931208c44d1404f809e001a01ac9990076001c00a8989133a055c1928599006a024c4d186c50a66162448689570f021db41eb89808127266400a832d000e0c942cc80350da644ea01ac04f0d92268c1bd86c50a6600d44c0408d879e1564135407b8b260e24203403181ae00c201dc99900762674003811f20c625ea01dc999000e00ec028811f064a1a3c0048265000e047c4bd85990bba1864192868f0e8e101455e822100a200541e4832d00f60dac1c9407b8f1a3c240ae85e302ee263203cc0c9183d00ee027811f00a207b401d899d134608ac10a404f83da164c1c48407095a1b2201dc3250b321a3c004840a800f001c4c240238fee23cc01e85d5012617e2004cb0904c9001e011896f000e266400a803b001244ec0278157065a1b4c7fd8989132212044ce83011c55013e0ab85830456073c8318aad065a26740dc886b10e6270c3698ffb13b61fb444b898913220f8c0b3805b00b2013c4c08ac1066e04dc09c82f91679013e347804f06d602c431040659412300a01dc985004625bc4cc80070076005403c8761130a055c3c9886b13b6023447c80d711ee21c44e788df0b2a08ac4c68065089e1a3c03d8249048e02ac4c8869f0146177429780b18b2a178c2f38f09095e0212055c79310d6276c47c89c3112e0cb427880f101ca295c3ec87d505fe067c1f540a38c3a165430f86250b7e06cc18987470d563c2431e85e30c9e391c4c8408d8b2a0e5c1cc89810706109c2ec91250f1e0dc40a78f0880f71a3c4c685b505c212043128329132216fc0d980851c8e) (q (ReplayFast.packedGroup 6 0x78c2e28403072e022406b80e702520304140915f1c3a07344698ced14623922044c87f06a101564c48003003e261408f8007062e00644cc805100aa297c0ab89a309e217140de832d03c609f40f68773080626040048aa508f2044202ac003003e26140488583000e0c5c00c87211332055c0de899100aa0884117822705be090c5928917123a24644e4890312ca2f0466d8d6703e633ba02ac0510006007c4c28091000e006437d805501121aac0ab89a303c6024c4c082bf052a0c5c22b80d312920ffc05c4093939a257c21140899332187400186fb1e8a40c4484890d122a28c449b8ba31dba06a45828441098a133c0444091930a047c0038003013607b406d8429131201440998131035e066c11982b108ca0f9202ac007003226643398675062e0ccc2a38988803326744d189890002089434781e30f8601fc02880090809001e00c8fc9131a01544c48007133208ac075881280ab00647e480548057266430e80030df60cd43b98883122a28c4015836717461e842798137088222ac2e74079888e009402cc1c90b06207c46988fd022e14247b986c680ab26340ab89a3000e2664115832d068621ac43889db139e3edc02a8003003e26143e2868702ae113c02c896f00f2264429e808f13020df425b892b154a07e202cc01f130a1f140fd812312da33544c04055800e266402a8157065a08ac4c6834310e2273c7db86870122264402c803c811f23245884079865a000c4cc84f1096a3ab450f849b14ae17341da808e80b3263402c809280ab0064001801f130a268c02a87c50b5e16b41c48529000e1c844cc8157045601e44b780ab10d621cc43889db13ae273c7db8687013e264482380e1031e044a04fc92b0bca2b44178862a80f326141d98c3312d901567e4805480cb25bc0f6807880ab0154032809e812726641158003000e1af4049409f931a001c001899904561af40ab8093815621ac439887113b628c44eb89ef139e2344691863d0ab60b4469f87511e91019602a80599332001c33a8673000608ac227801f0d7a26340ab80ab04d221ac4398871138626444ed8a3113ae27bc48189cf11a2111c3f585b9004a1904207841d00b201940498737097e17d40d2405980b2027c39384cf0f321e7c3b783b5076e0ee204fcd230e6e17fc37f86f903a62d32049c6f50f2e3af433740658b920bec181872919ba019471e827f0d410166181872f0e5217fc0e0820280ab25bc227800300aa1a1c01e89990456001c028898d02ae26441968059068501564cc822b0006001c35e8fc10df63d148c284cf098a242417d88df122a28c45d181a91c7e022422085c51b9601541014089914e22b4475880f0ede172469540598b8a007c4c281ed10d621cc46f890322ae2cac6ad843d01ae095409486f513f6066a01ec44712de1444001801f130a297c07b8051150d00ee28c819700c500ae3b98356804b28c44ed872b0d322c42011c7dd138a20c40a08808802b14ec47d9120800f000c00a89a32276268c4cc899d0022001c001801f130a01fc01d89890b0608ac0ab832d155a024443588731322276c4eb87ed004625bc3788341230e197c02c812480471a3c19287c30006048c34f8051159a03dc4c083c9048600ac2634007800e268c00cc003002b055c19684fb1331001e0ab832d0006007c4c2899d064a00044cc822b00221f0c1c4807f0d921d8430e896f018e2634055886b10e621c44ed89ef139e1fac6918007002a2a941c384af083a027a00ac7c3071210241b8816d029e3c243c740079106276c19689990456000c4c08773075e2c441b38d930132093c6be8606800700640118003000e00544cc80250392162401e86b90f06257441d8163026a27cc044403d800207242c4899d12f61dc42cc886b10e6270c4eb87ed12ae3f8c0b18135007a02264c083c505b900f60e48a830b12058c196876d169e27cc09d84550d561acc24288eb0fba18743fb83bd102210645f09187011200f2046c16906e501ee066800e804b000c003809b004626640128981078a03fc2144025804a05cc4ce406992ba28841064025813616641128068803301ec4b780df000e008c0018015133202340018007003226041e2821f014100660038003002a008c2c489990d721e0c4ad890312b223443bc83e7065e02c44c68019004a262404984c905a603ec3004025931a055c19783170b121ae43c18957121a25444ed805114ce028c2008139023e0c5c7a582210049028e02881570eda0c5c2c486b90f06255c486895d1076254448a89db07ce307c098820f01ae08cc1e880a30486187432d865906a226ac21e854f075a2ecc18381cd10a502c6011876d000e000c18b80150b12266435c878312b6240c4ac88d112ae24344a889151106276c3bc8157131a006405889890126132416987310dea04642058619036e2e2208cc3e7072e09ac1b38087026e0c1a058c98d062e014453380b1036e07dc898826b023204e63438120823318747a5822104da090c178865b0cb2186421e854f171102c618b8c1f016204e200cc00700060c5c39089990cea0c9c0518019016308cc107408d933a055c000898d0b3208940468295130202c40fb913103ca0fe42ee86190286449c347844b028a1aac3a584eb0956122c25485e90a7614c408c850e828b16244f941438e8e) (ReplayFast.packedGroup 6 0xb43e3854503f60f7c003831b08160a5408f8501225a1244019906d000e000c0d9860507ca0bcc18740338066000a016c1fb005900f61d280b6806718540d981ff07c9008e4ce87c7000e0c6c0208157000225bc196802309c2150c34780630cca003489680f918a6175c0db8991089a0384241803317cd008e4b787c7000e0c6c4c48023009e00f401a8990807b449c3e380070a6e00f4280912d016e1242027d127000e000c10f89cb009e26044358991075e276c29b88f7007a090c28089270921008e196896f00061f1c003831b0ece266427e861d0cee112c02a899100b6008c4e5886b10e621c44ed8883141a1fb44e78fdb00b226041c38c4100be06dc1b98451026a058202cc3af162240f402c836680b7266433b861d065a000c3b380070136087c4e5898110d621c407683af13b6220c4e7894711ee0d9c7ed805981b2091c09d816e80ab013c01ac49b006a3ab2027c0070006087c2778eac804714dc0114041933a00444d1403d8f8e168c26d8aee8047395c185401d808220a200cc003003a1d9c00c8999131a055c2c080230d7209044a8895b1462240c4fa898d12de1ae4120895b12062b7c2c0895711ae336c4ac88d1121a25444ed832d0fd6348c01e82d11079008e00c896f02ae263400e8999004610540274023803a26342c08999003225bc0ab832d230e000c1cf8767111a299481286b30d86234c46e8a2101de02ac113862f1aa2008a027c58113320cb48c380030ece013c11386390c62090480a895112ba255c43c882111fe258c04c80ef11ae117416687d503a61fa46b6811a809f000c2c0876713322efc80986b30c5a21e44b1804f076a046a027c58113320cb48c380030ece106c02782270c7209044a88a0d01320652027c5810ece21b4809882111fe258c41b90da807b00f453290250c6a2b5201ec6370c662efa00ec003003e26140038317003226644c68157134625bc01e807f133a007420a867b01aa0cb402785710ae615fc02a80591302016c11085a680b7078c2ef8467012101662648d2108461cac73985f30072045c412846880ab25ac4b18a211392242c77e8efe809f000c4cc8269099219ec20a8007170636e446988dd11b2235c01c89db146203bc45a88d11202149c2309035038500764c486870006007c4c2807f133a263400c896f02ae266419682691322111c00e858300f201648c3804f044e01743f580550df2016a02ec1c911ba235c3f889011c16045c6b380d921e501560018a3103522664113832d0b06461c0038cff0fd6336c5e08d790eae016c166879b1086215c1da8284809f160c0e49013104223fc70586990bf500760ab801912de2634001801f130a01fc4ce899904d2264400e8687000e078c027898100aa08e4007814b08da28d489281f10d3501560f183170bbe3f3c2338491154a096a027c157003225bc4c68003133209a44c884470ee60ebc496403d931a268c00081570006266401e899d0cea1bec02784150992428419687711bfa2884071404f8006268c01e899d0df6001c00f8985003225bc0ab898d062e266402a8583039219d4196805d230e089c027405580061bec4b780071346078c0ab8999065a0174110822f044e177c02a80931301013e2c1804f19fe14246918d7903a2247c48a87f1110224cc2ae404f8cea187446988dd11b2235c48a87f111a224044d5804e80ab000c37d89990cea18743b9842300aa258c4b3857f1182233c2ab409388ce4494048c1790921015600186fb133219d430e87730846258c4b389c91182233c22c403d800e000c00f898503c600644b78001131a0c5c4cc838d07f61f0c35a8379007a112c2a980c71876088416484b90b6e05d4248403d8006007c4c287c3000e0fec1c681e3062e043c25784bb09b200f4892870d08762a6c0ce403d800e000c2db8027091e0bb432140198006006400f8999131a160401e8c6512ae235c5c1403d80aa055c4c28007062e1de40018989007a1a1c39083330bde149406d82e309a6264202ac00702ae0cb42c080030ece266430e8055007a10547328c65127e36fc35986c312ae13d448686cb19e901564cc861d00061d9c00386b90cea0104120403d931201440ab832d0b02000c4cc899d0d1e31941d38dc6803326344cc8019082a00f42278003003e26144d1807f133a0c9c26480550b062e1446c88d7116a234448084611ace3bdc2bb86010bee11140c8819880ab1324001844f003e261403f8327000e078c4cc8415062e07b420183970126260402a87731322152c57a809112d200cc737409383da125455283c10336019c24f8319030d0156003831703c607b420183970992000c227807f064e266420a8055006611a445788b114622724485904906b6024c1138a74812735dc4cc87eb14ea08bc4e2405583da078c02a819b025215b407982fc812307b4099819b00ab094c1e8403d931a266400c84150cee1874001801f130a001c18b844f02ae268c01e899d0d22132402a8583170a36e446c8033139e284202ac1e3023e0c5c0f680db08060024019804b08d22a94457898114620dba01ec0070006007c4c281e3062e266436a83fb0f8615f424680db087606740fb8ad3004d00664c48007131a0154001801f130a0c5c00c810900a21a1c1998bf9007a125c09081571346090c4c8800f065a)))) (q (q (ReplayFast.packedGroup 6 0x290420b803708c5022600b898d12f603ac4ce807f007a023c04c896f139621cc4f7865111f602242b8800d0ad20de4284831f081e139c3058055010a14bc07e80a08113267447d80eb011e01fc01e8099013e194400b850d09ce022204cc07506f60a8a044c325154a021410e85db011101fe4ce832501d61944047897b002e26342708af90076003405a896f07fa0b5c2df84b5132101962da9127056a0194270807f01320402034c04f00d102262b78ce302a60e4c620403d862e031404780170f8e031c027807b007a022447d810b086a087c1b140758f8e0c9406382a31836024403a40658b6a0ad416d405d829e15ba005c0eb0c8e183c046818b002e026c23e80d5079e09ac02e806500ce002c248859b070903be1e085ca81971bd406540af8c1e0c5c1a780af04d5011e294854900a202e4023800f00c22ac2076c37b0b361632075c02701cf268c00b898d0b0221344bd40e39346005c758898c811b17f404640d5802e031418b80d50145037e1928079811e024461080788067026c0628317006501a603480d582160b22046c257011900b6016899c8063220401840d3829a05fa067c37b029e060a066c37b02a9032e04285e10c4d001e00381ac800722cc00140c7821a000a062c267000502de11d8002816b44ac00140b1846e000a055c45b0005028e24c800281433c3c001409f9812000a04cc5170005024e252800281231f44001408f8d02000a046c9d3000502261a2800281030754001407f8ba6000a03dc475000501e64be800280d3092c0014065877e000a030c2350005017e003842080bb0ec4001405b8862000a02ac6490005013e1908002805b1a2c00140278ebe000a012c68d00050066001868104ce0c5c13b82990815005e3b18002800f18a4001c0170032055c7e48003000e005c43d8be8800f000c00385c2804300944c8400780aa0004003401d80ce0b2200ac09b154a0f0c013400780423f244bd80170006001c01083e7002a00744ce805b01361194016804f03c207c402c8085154a44b4145814f06e5013e112809b005601741d28293058a019c0b885c0803b000c4cc86750d7218743b38007003900560038021002e000c00a899d00b6089404d8487092a00b4027805d805615340658490802b008400b8003002a016e4c0839f0aea0a9c4f64015800e0c5c00b8721000617bc24a802d002a07c40204015802a001c04d8017000600ac204805b02be264202dc017000626642b880cb1c7617ac4c44059813607840f88413154a0214145808d0589005602a896f002a008406481ed000e026c00b80031346055c3b3832d00ca262406d84290bde0e5c02c898100b615c40c082e9026a14ec4c8836719523da202dc9990cee0cb400b80030ece187455c893f12a2255c4ed8883146224341b38d211ed241247ed8193016a2b0c1a84059819207b404d802b154a032c033912d07ee05f200ac01500ab1d84010404f83c207c40428aa50a4500560ab896f000e268c00b8019000607b4064806501b617bc02780151321013e00380c9013607b42148397065a005c0018767133214442e28c63089225ac4b189691112278c4738795009e090c04480d701ce31dc552898113823a748028dc0809f449c33640338592019c020402388ca066c01540218032005e01180171319007e0fd809b0852000423283c1154a066c0c68067092631da00bc007002e000c00f898500420fc44bd832d043e07ec18e80330852268c5528767111a019c2328a1b0336183401540219302001c00b8003003e26140fd81570066268c010809b0546412c3ff40219332272c2c7886b13e6220c35986c30041010604d82a1028d005e00b877900461d92015c187030201b40a5814f051e003a013c0670d360cfc1c2401782ae001c0018023003e2614196834712de005c294809b1332268c00887c50b5a16bc23e806107560e5c2de8ce313020f943b9808105e60bbc013802b132208b44d7402b8a7a0d52013c4ed0a19005e0ab800303ea005c0038003003e26144d187c50629005e4c08999002e163c4f689f310d61acc36188830042055a00bc003003e2614003896f002e00cc4d14021865e000c3b98007075e086c12882d50041005e0038003003e26140f48b7503fa104c4d181e3002e16a40158789004d00ae001801f130a1f1400381e305d60c3200bc9990006008c00f8985000e268c008899d03c60b2c4f68871139e21ac4ed80cf0d56055c1a383af1d5a0104015867b1312005c29e808e808327b443889cf065e000c3b9899910d6220c4ed83af043609447568367042204ec01587cb1482212c1178d3e8057000c1d7899911aa00aa010c211004100ce3e2819c8047008c7e4402d818a01ea011c023000626640348eb28047000c2e18007133a0c6c02087c7004615140fd811f052a102c1ef802d02ae2624019803d06560152019c9990f8e001c06d829513020cd4016831b03f6102c1cb8003023e15141ef87670c3a19dc2258033132210fc027890912a23f6c02a85710f021acc3618059175a3e5448b80d7118204b40828209041d016619a8249048e00846ec888680ab151400380030c2a06cc1f282ef036210dc287820f04663c1a027c43f133219dc30e833500061d9c4418915141a2c8c5d6865709f213dc34e8249048e04bc7d08b1a8067) (ReplayFast.packedGroup 6 0x26041d78b11006e35f41b3824f01b204fc00987d71066015c04a822903960aba012c005139621cc4eb886b13b60cb41f3821d072e2a941c3894711ee021c79080dd0d2d00564bd896f0092194400a81b70a52126c02e4015800a00644c480490ca21bec4bd896f002a26440708fd92315005600280490ca225ec00c851100ba005c015898106f6022418b80c5004a005415b859b015500961bd8049004a16ac2cd842a805732b401940258136031418b802b004a02ac164806f085501760028767139621ac4e189db1462255c69581bf00b9016e2a28685019214e402d80bc80d30a9458f406383f6183c016899d00c62cba033c00507ce0e5c13580f10696021c34b8f2080cb01243234063864a183c03140358ef2012430783e701c200d47568bdd07260d841dd406384d6139c001874d001a15aa01ec04f0c1e00b404084e704d60f5401e405f800a089402787c7005a020401c811f018a0ccc06384e704de01c4161405d9d3639dc8408c1680b3001437d87670d82010459a84bf12a2184c5188d2c80a707146c6404d802200b403a403b8d56145201cc7c70102139c01680db069e026c618803a806f00140ab832d12de083422f8be110d6036401c803713b602a405f87d90692088c10b4043800a0c5c06281ed013610a4135804b00ce09b4463835e807700ec0214049804e038a00ec059013611f418b80c5003a2a92023c00503da0dec077840301860992021c019133a0c94062899d005a01a2020c6c11b9100ee00283250032026c027807b018a0b2402d82c100ce231c02982708033009c4d18017003200be4c6858f17da2632012c949005d006607180190a52268c01280f50076183c07a85490a52000461a86a502f6022a01dc60f012e1a941e78406804b02dc00285490a52055c0008041004a014401d896d0a2202e44ce8cbf0d4a028408e81af04e62604463837b06e500ce7aa80048033038c4d1896f0032055c0008033133a1b0400b89cb1386255c59a864701ea114a019c0010a52005c02184e100c6065c05a86170bae00cc2294019800a011c4ce852902ae000405780190df626046568422808f013c031404180a200944c88a5f0172028407b403d968604540424033819a0284002814f019a123c012837b0066040c0078c2f009209c412f8439206500ce0a7848f004a0dec0d0814706462d8c21c8374805f053c1bd80cf01a20602010c017131900660028025062e0314150804108ca097c5b1400580020012009c82b03b5001e2e88c26800b009c075802100ca26744bd89a3000e26140dd80eb002e26340038985000a25bc2c3801313460084032899d12f60ce44c08019092216ac01186c1060220e444a8935067605ac1fa839707460764046808701963f5a011c331004500660108007130a268c4bd80eb00ca267400b898d0672260400980050c0600641808839112a0cec0b583f5072e0e8c0ec8627011a021c3254019804202ac0b240138042001c4c289a301d601944ce897b037603ac00b898d000e2614010842d0b36268c032899d12f60ce402e8980800f008407589a3000e004c017860f008e18841e783c503f6183c00c8c2f072603a2017c9a3002603ac00381fb0042183c00b86870a9200cc01785bb09622f2c02685e104d60272019c60f085a14ac1464013800e0084075860f006600f400985ab0922180c0238624802700f4019800701d607ec0108013008f023c0fd860f054a17842248219159d004e01080eb0c1e189431080130c2d00f601980eb000e07ec010860f00ca10b42cd8617093a03ac0fd80210c1e10b42cd86170c4209ac05380ad011e2b8403c819b01a500ce0758047000d00be01080eb0c1e0ecc575826b09ae1344248400b885a166c30a400792f60cb400b898d01d60084032899d000e163c4e5839b14f6270c207875312ae1e0435586c10145001e003896f0066005c01080eb0c1e2634032899d12f614a4323898109822644152800b0d8227cc2b88617004203ac307802f06da004e301826b09ba1242005c0210015001e01080eb01ea1a1c227801712de25ec196898d13220de427880e100fa162c2828007087a110c33688a70486227c4a28a4d0026017a019c97b065a0084075860f002e26342168621072e0f141358981010e1db42b389ed128e2644435887301ae276c44189ef00ee23dc1b2836713120b541088135172615bc2b88cc68043009c01089a3007a023c3b385c30166268c4bd832d002e26344468099015600ca010c9a3007a023c3b385c30042027c03f80b3930225ec05989ca813f25ec00b898d01d63d042cd407f934625ec03f80998d8221ec3be407f92f6005c4c6821f01aa3d042c64021934625ec19687670b86005c4c680eb013202dc4b7888d0b3601fc4c089ed098200844354099807a268c044c97b0d8221ec59a407f92f60cb400b898d043e22340bc403d8b8600f404780eb0ca2267419280c7092202d4285403d81d6170c4ce807f007a023c328801712f602244c083af013215c42cd800d0ad201d418f894712de182c06b852f06f102662e180891302123c075899d00fe00f40478651064a031c04f88fb013201d460d80df07ca03040a8409992f60ebc4c48017131a03ac4b7850d13963ab44a384bf10d621cc4c880d713b6220c45b85d70a6a0944127843d04f6)) (q (ReplayFast.packedGroup 5 0x2e4083836880230014003897b065a07ec30780190896009c4d18011131a00745078990803b0a9429f8615179630ec2dd4011800a0064225801b03f6183c1598317053d001e002897b065a07ec30780191312009c4d180630cf2010c3608011131a00744c8843f09e20f8432389810eda02ec5dc85790b161f7447a800711d223844728a211102272446088cf11a22734282822117920394402813d003e090c124865304da292417b8734803f001430783511c120e5c37a806b159d001e0038e46803b0014009c019089601a2008c1fb0032016a004c001002a00144b78019131200244c6801312f60cb402480030c1e0e6c2c7885f082e0de443c80f106d900264b7897b0012000c024800500322624225801b132210fc0f3860f1396251c435839711be3f64272851e80130004024899d0022268c4b7897b0012004c0178005009200444d189cb10d6276c00180190896006c4c883250069004e024897b065a25bc001860f003226240328981002e114c4e5886b10e6276c4eb8d7d00ce0db2004c049133a00f4001c00100920f9c00c8989002607ec4bd80030012007400a80050cf21bec08487671eea1b04020895112ae374c26684c31462235c17d8cef0f320edc0ee880b11ea007c4c68c851aa5007e00287671eea25445188cef076e1bec3cc895d1076151402c85710b46165c24886931a8615840b1401d800625ec01389a30ece0cb400b898d0b1e3214632899112a214fc518801d0066260200ec005018a0c5c0fd821f08520e5c5528cef00961a544b5803104d90026024801300062674026801c800700144bd81fb0032262401389a30ece000c37d867900123dd408e86c112a226046e98a3106f60bdc6974009800a009c4d180030ece25ec0fd809b062e0314214801f072e2604677896b12c622244f1825100762cd2001c005002e07ec00c8651133a00740168205064a306c04880c7001210d402580730006066c0bd812700c2185413781b30ce1000e00283251836002402580c7008e07ec01280a1005605fc006859b04c6000c248870d0c160f940d7812c805706ac0a68085016a0bcc60a402580aa09bc00680b505de05fc0a483e4803b017c4ce40138002004c00ac0271345004e00a897b12de00644c480490026009401580891302007407680aa804b001437d89cb00ba42744354013800a1d9c4bd832d12de00644c4899d0026272c43588731386276c4eb89ef12ae005c4c6839b14fa11bc3788053081e105c208807b017e1adc1da8a488027267419280150ece25ec196896f0032262402483e70072005c4c689cb10d621cc43889db110627bc431846f004a) (q (ReplayFast.packedGroup 4 0x88488f89a707ea0e5c1d180350062001439b8087003219344c48bdd003a00e406b801b0086068404285e10369001e01f84650662001c2cd85ab092211b40588015001d0026001899d01ce40fc4bd802d0022268c00489cb002e00ba004c041000600f444a816b11c226740068989065a002c4c8801f0066004c01b8041000600a40128008802700ac3b486b70555002e001803f133a40fc01d82a504b2002c5e584908023004c027807b06360042003c023000d010e0cd80068007000c2e1402186720082020c003130900fe2c38006807b20e4010400980120dda01dc53f000d00e62a48006806f2134010400580120b9c00240358012324a019c00521160082018c00903b100be78d80208057188c00240298b160082012c5790041007e2788020803b0144003401b8256001a00cc6790009005e2c78020802b0cc403680930921004e00b807b03120202006c007056a020c0098313001a2be2009c007000a0ad42708549007e1844152844c8023001c00280c5008a00a4161827080130424003c0a500070004004800300322624024897b000e018c008801b131a004c4c88015000a13c421f86c10b1e2ad41488bb91c3623843b4876b0576309a009c0050012012400180128037001400c80630e4207ec307844b003615141f082b30262) (ReplayFast.packedGroup 1 0x40138041000625ec4d180e7001206ec01f80211302001c18086c1007a0a5c44a8879126a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486090 : (runProg 6 (evenMask 217) (s2486090,get4 s2486090 0) p2486090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h26 h28 h30 h44 h58 h59 h60 h64 h84 h92 h122 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2486090 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R u1 Z5 1),(R u1 Z5 1)⟩,Z806,Z1648,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z321 71),Z3579,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1032,Z1868,(R u84 Z2677 84)⟩,⟨⟨Z538,Z3760,Z538,Z538⟩,Z1197,(R (R Z2138 u44 44) u58 58),Z2817⟩,⟨⟨Z701,(R (R Z4062 u60 60) u124 124),Z701,Z701⟩,Z1535,Z2341,(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3433,(R u65 Z64 65),(R u65 Z64 65)⟩,Z864,(R Z1735 u33 33),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z364 71),Z3632,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1076,(R u37 Z1912 37),Z2722⟩,⟨⟨Z579,Z3801,Z579,Z579⟩,Z1224,(R Z2196 u59 59),Z2859⟩,⟨⟨(R u71 Z733 71),Z4164,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1558,Z2365,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3472,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z915 u90 90),(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2566 u58 58)⟩,⟨⟨Z467,Z3668,Z467,Z467⟩,Z1124,Z2022,Z2768⟩,⟨⟨(R Z623 u5 5),Z3835,(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),Z2258,Z2896⟩,⟨Z765,Z1581,Z2383,Z3304⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3530,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z997 84),(R Z1839 u44 44),Z2626⟩,⟨⟨Z503,Z3718,Z503,Z503⟩,(R u71 Z1158 71),Z2054,Z2795⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z3881,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,Z1447,(R u37 Z2291 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z787,Z1603,Z2418,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R u65 Z21 65),(R u65 Z21 65)⟩,Z811,Z1656,Z2469⟩,⟨⟨(R u7 Z335 7),Z3596,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1049 u5 5),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2685⟩,⟨⟨Z546,Z3775,Z546,Z546⟩,(R Z1205 u20 20),(R (R (R Z2143 u10 10) u44 44) u58 58),Z2833⟩,⟨⟨Z705,(R (R Z4111 u60 60) u124 124),Z705,Z705⟩,Z1542,Z2345,(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3439,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u26 Z881 26),Z1753,Z2541⟩,⟨⟨(R u71 Z368 71),Z3645,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1098 u30 30),(R u101 Z1932 101),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z593 u92 92),Z3816,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1228,Z2214,Z2866⟩,⟨(R u71 Z742 71),Z1563,Z2369,Z3257⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3498,(R u84 Z183 84),(R u84 Z183 84)⟩,Z935,(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2590 u113 113)⟩,⟨⟨Z479,Z3689,Z479,Z479⟩,Z1128,Z2028,Z2773⟩,⟨⟨Z629,Z3854,Z629,Z629⟩,Z1358,Z2267,Z2908⟩,⟨Z771,Z1585,Z2392,(R Z3311 u124 124)⟩⟩,⟨⟨⟨Z288,Z3547,Z288,Z288⟩,(R u84 Z1003 84),(R Z1844 u44 44),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z514 u3 3),Z3724,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u71 Z1167 71),(R Z2058 u103 103),Z2800⟩,⟨⟨Z680,Z3885,Z680,Z680⟩,(R Z1471 u30 30),(R u101 Z2304 101),(R u57 Z3110 57)⟩,⟨Z794,Z1614,(R Z2430 u103 103),Z3334⟩⟩⟩,⟨⟨⟨⟨Z35,Z3401,Z35,Z35⟩,(R u1 Z823 1),Z1723,Z2482⟩,⟨⟨(R u7 Z340 7),Z3613,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1056,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2694 u124 124)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z3782,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,(R u84 Z1213 84),Z2170,Z2839⟩,⟨⟨(R u7 Z714 7),(R (R Z4144 u60 60) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1549 u90 90),Z2349,Z3211⟩⟩,⟨⟨⟨Z87,Z3446,Z87,Z87⟩,(R Z887 u20 20),Z1758,Z2551⟩,⟨⟨Z387,Z3653,Z387,Z387⟩,Z1103,(R u101 Z1936 101),Z2757⟩,⟨⟨(R Z597 u92 92),Z3825,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u57 (R u26 Z1244 26) 57),(R (R Z2220 u105 105) u123 123),(R Z2880 u64 64)⟩,⟨(R u71 Z749 71),Z1568,Z2373,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3505,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z945 84),Z1819,Z2606⟩,⟨⟨(R Z490 u90 90),Z3706,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u7 Z1137 7),(R Z2033 u39 39),Z2783⟩,⟨⟨Z638,Z3873,Z638,Z638⟩,(R Z1367 u59 59),(R Z2274 u124 124),(R u57 Z2923 57)⟩,⟨Z775,Z1590,(R Z2406 u39 39),Z3317⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3568,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1019 84),Z1851,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z522,Z3746,Z522,Z522⟩,(R u71 Z1174 71),(R u57 Z2067 57),Z2804⟩,⟨⟨Z687,Z3976,Z687,Z687⟩,(R (R Z1496 u89 89) u125 125),Z2329,(R u57 Z3117 57)⟩,⟨Z798,(R (R Z1630 u30 30) u64 64),Z2437,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3425,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z840 65),Z1728,Z2486⟩,⟨⟨(R u7 Z344 7),Z3617,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1070 u69 69),(R u37 Z1908 37),(R u37 Z2710 37)⟩,⟨⟨Z573,Z3787,Z573,Z573⟩,(R u84 Z1220 84),(R (R Z2191 u44 44) u59 59),Z2850⟩,⟨⟨(R u7 Z722 7),(R (R Z4155 u60 60) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1554,Z2358,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨Z159,Z3456,Z159,Z159⟩,(R u84 Z902 84),(R Z1762 u97 97),Z2560⟩,⟨⟨(R u65 Z415 65),Z3661,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1112,(R u101 Z1940 101),Z2764⟩,⟨⟨Z605,Z3829,Z605,Z605⟩,(R u57 Z1253 57),Z2251,(R Z2884 u64 64)⟩,⟨Z759,Z1574,Z2378,Z3294⟩⟩,⟨⟨⟨Z261,Z3524,Z261,Z261⟩,(R u84 Z952 84),Z1828,(R Z2616 u59 59)⟩,⟨⟨Z496,Z3712,Z496,Z496⟩,(R u7 Z1145 7),Z2049,Z2791⟩,⟨⟨(R Z651 u69 69),Z3877,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u37 Z2281 37),(R u57 Z2927 57)⟩,⟨Z780,Z1595,Z2411,Z3322⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3574,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1023,Z1861,Z2653⟩,⟨⟨Z529,Z3756,Z529,Z529⟩,Z1184,(R u57 Z2080 57),Z2808⟩,⟨⟨Z696,(R (R Z4014 u60 60) u124 124),Z696,Z696⟩,Z1528,Z2335,Z3158⟩,⟨Z802,Z1635,(R Z2457 u44 44),Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3380,(R u1 Z6 1),(R u1 Z6 1)⟩,Z807,(R Z1653 u92 92),Z2462⟩,⟨⟨(R u71 Z330 71),Z3589,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1038,Z1869,Z2679⟩,⟨⟨(R Z540 u67 67),Z3762,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1198,(R (R (R Z2140 u10 10) u44 44) u58 58),Z2824⟩,⟨⟨Z702,Z4075,Z702,Z702⟩,Z1536,Z2342,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3434,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u26 Z869 26),Z1749,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z365 71),Z3633,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1082,(R u37 Z1913 37),(R u101 Z2729 101)⟩,⟨⟨Z581,Z3805,Z581,Z581⟩,(R u84 Z1225 84),Z2201,Z2862⟩,⟨⟨(R u71 Z736 71),(R (R Z4165 u60 60) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1559,Z2366,Z3245⟩⟩,⟨⟨⟨Z180,Z3477,Z180,Z180⟩,Z917,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2567 u58 58)⟩,⟨⟨Z470,Z3670,Z470,Z470⟩,Z1125,Z2023,Z2770⟩,⟨⟨(R Z625 u5 5),Z3837,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R u26 (R Z1313 u10 10) 26) u30 30) u58 58),Z2260,Z2901⟩,⟨Z768,Z1582,Z2385,Z3305⟩⟩,⟨⟨⟨Z284,Z3531,Z284,Z284⟩,(R u84 Z999 84),(R Z1840 u44 44),Z2630⟩,⟨⟨Z505,Z3719,Z505,Z505⟩,(R u71 Z1161 71),Z2055,Z2796⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z3882,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,(R Z1468 u30 30),(R u37 Z2294 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨Z788,Z1604,Z2420,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z814 1),(R Z1657 u92 92),Z2472⟩,⟨⟨(R u7 Z336 7),Z3609,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1051,(R u101 Z1891 101),(R u84 Z2686 84)⟩,⟨⟨Z551,Z3776,Z551,Z551⟩,(R u84 Z1209 84),(R u122 Z2159 122),Z2834⟩,⟨⟨(R u7 Z707 7),Z4136,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1546,Z2346,(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3441,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u26 Z882 26),Z1754,Z2544⟩,⟨⟨(R u71 Z369 71),Z3647,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1100 u30 30),(R u101 Z1933 101),Z2753⟩,⟨⟨Z594,Z3820,Z594,Z594⟩,Z1232,(R (R Z2217 u105 105) u123 123),Z2869⟩,⟨(R u71 Z745 71),Z1564,Z2370,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3500,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R Z938 u3 3) u20 20),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2594⟩,⟨⟨Z481,Z3690,Z481,Z481⟩,Z1129,Z2029,Z2776⟩,⟨⟨Z631,Z3861,Z631,Z631⟩,(R (R Z1363 u28 28) u59 59),(R Z2270 u124 124),Z2909⟩,⟨Z772,Z1586,Z2394,(R Z3312 u124 124)⟩⟩,⟨⟨⟨Z289,Z3563,Z289,Z289⟩,(R u84 Z1006 84),Z1848,(R Z2643 u113 113)⟩,⟨⟨(R Z515 u3 3),Z3733,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1169 71),(R Z2059 u103 103),Z2801⟩,⟨⟨Z681,Z3886,Z681,Z681⟩,(R Z1472 u30 30),(R u101 Z2311 101),(R u57 Z3111 57)⟩,⟨Z795,(R (R Z1627 u28 28) u30 30),(R Z2432 u103 103),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3403,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z827 1),Z1724,Z2483⟩,⟨⟨(R u7 Z341 7),Z3614,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1058,Z1905,Z2700⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z3783,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,(R u84 Z1215 84),Z2181,Z2841⟩,⟨⟨(R u7 Z716 7),Z4149,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1551 u90 90),Z2351,Z3225⟩⟩,⟨⟨⟨Z141,Z3449,Z141,Z141⟩,(R u84 Z891 84),(R Z1759 u97 97),Z2553⟩,⟨⟨(R u1 Z398 1),Z3654,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1107,(R u101 Z1937 101),Z2758⟩,⟨⟨(R Z598 u92 92),Z3826,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u57 (R u26 Z1245 26) 57),(R Z2221 u123 123),(R Z2881 u64 64)⟩,⟨(R u71 Z751 71),Z1569,Z2375,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3506,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u84 Z947 84),Z1822,Z2607⟩,⟨⟨(R Z491 u90 90),Z3707,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u7 Z1139 7),(R Z2034 u39 39),Z2786⟩,⟨⟨Z641,Z3874,Z641,Z641⟩,Z1384,(R Z2275 u124 124),(R u57 Z2924 57)⟩,⟨Z776,Z1591,(R Z2407 u39 39),Z3318⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3569,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R u84 Z1020 84) u92 92),Z1852,Z2647⟩,⟨⟨Z523,Z3752,Z523,Z523⟩,(R u71 Z1175 71),(R u57 Z2070 57),Z2805⟩,⟨⟨Z688,(R (R Z3977 u60 60) u124 124),Z688,Z688⟩,(R Z1497 u125 125),Z2330,(R u57 Z3118 57)⟩,⟨Z799,(R (R Z1631 u28 28) u64 64),Z2439,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3427,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z843 65),Z1729,Z2487⟩,⟨⟨(R u71 Z361 71),Z3618,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1072 u69 69),(R u37 Z1909 37),(R u37 Z2712 37)⟩,⟨⟨Z574,Z3789,Z574,Z574⟩,(R u84 Z1221 84),(R (R Z2193 u44 44) u59 59),(R Z2855 u103 103)⟩,⟨⟨(R u7 Z723 7),(R (R Z4159 u60 60) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1555,Z2359,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3458,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z903 84),(R Z1763 u97 97),(R Z2562 u58 58)⟩,⟨⟨(R u65 Z418 65),Z3663,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1119,(R u101 Z1941 101),Z2765⟩,⟨⟨Z609,Z3830,Z609,Z609⟩,(R (R (R u26 (R Z1309 u10 10) 26) u28 28) u30 30),Z2253,(R Z2885 u64 64)⟩,⟨Z761,Z1577,Z2380,Z3298⟩⟩,⟨⟨⟨Z264,Z3525,Z264,Z264⟩,Z958,Z1830,(R Z2618 u59 59)⟩,⟨⟨Z497,Z3713,Z497,Z497⟩,(R u7 Z1146 7),Z2051,Z2792⟩,⟨⟨Z652,Z3878,Z652,Z652⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u37 Z2284 37),(R u57 Z2928 57)⟩,⟨Z782,Z1597,Z2412,Z3323⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3575,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1025,Z1865,Z2659⟩,⟨⟨Z531,Z3757,Z531,Z531⟩,Z1186,(R Z2086 u33 33),Z2811⟩,⟨⟨Z697,(R (R Z4047 u60 60) u124 124),Z697,Z697⟩,Z1529,Z2336,(R (R Z3179 u58 58) u64 64)⟩,⟨Z803,Z1636,(R (R Z2458 u44 44) u64 64),Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R u1 Z15 1),(R u1 Z15 1)⟩,Z809,(R Z1654 u92 92),Z2463⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3591,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1044 u5 5),Z1870,(R u84 Z2680 84)⟩,⟨⟨(R Z541 u67 67),Z3763,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1202,(R (R (R Z2141 u10 10) u44 44) u58 58),(R Z2829 u39 39)⟩,⟨⟨Z703,(R (R Z4076 u60 60) u124 124),Z703,Z703⟩,Z1540,Z2343,(R u122 Z3195 122)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3436,(R u65 Z66 65),(R u65 Z66 65)⟩,Z871,Z1751,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z366 71),Z3635,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1089,(R u37 Z1915 37),(R u101 Z2736 101)⟩,⟨⟨Z583,Z3806,Z583,Z583⟩,(R u84 Z1226 84),Z2203,Z2863⟩,⟨⟨(R u71 Z739 71),(R (R Z4166 u60 60) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1560,Z2367,Z3246⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3488,(R u84 Z181 84),(R u84 Z181 84)⟩,Z928,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2586⟩,⟨⟨Z473,Z3674,Z473,Z473⟩,Z1126,Z2025,Z2771⟩,⟨⟨Z626,Z3840,Z626,Z626⟩,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),Z2262,Z2906⟩,⟨Z769,Z1583,Z2388,Z3306⟩⟩,⟨⟨⟨Z285,Z3534,Z285,Z285⟩,(R u84 Z1000 84),(R Z1842 u44 44),Z2639⟩,⟨⟨Z509,Z3721,Z509,Z509⟩,(R u71 Z1163 71),Z2056,Z2798⟩,⟨⟨(R (R Z677 u10 10) u30 30),Z3883,(R (R Z677 u10 10) u30 30),(R (R Z677 u10 10) u30 30)⟩,(R Z1469 u30 30),(R u37 Z2296 37),(R (R u122 (R Z2998 u90 90) 122) u124 124)⟩,⟨Z790,Z1605,Z2421,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z817 1),(R Z1658 u92 92),Z2475⟩,⟨⟨(R u7 Z337 7),Z3610,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1053,(R u101 Z1892 101),(R u84 Z2689 84)⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z3778,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1210,Z2161,Z2836⟩,⟨⟨(R u7 Z710 7),(R (R Z4137 u60 60) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1547 u90 90),Z2347,Z3204⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3443,(R u65 Z70 65),(R u65 Z70 65)⟩,Z883,Z1756,Z2547⟩,⟨⟨(R u71 Z370 71),Z3651,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1101 u30 30),(R u101 Z1934 101),Z2754⟩,⟨⟨(R Z595 u92 92),Z3823,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u57 (R u26 Z1239 26) 57),(R Z2218 u105 105),Z2875⟩,⟨(R u71 Z746 71),Z1565,Z2371,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z185,Z3501,Z185,Z185⟩,(R (R Z940 u3 3) u20 20),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2601⟩,⟨⟨Z484,Z3696,Z484,Z484⟩,(R u7 Z1132 7),Z2030,Z2780⟩,⟨⟨Z632,Z3866,Z632,Z632⟩,(R (R Z1364 u28 28) u59 59),(R Z2272 u124 124),Z2910⟩,⟨Z773,Z1588,Z2401,(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z290,Z3564,Z290,Z290⟩,(R (R u84 Z1017 84) u92 92),Z1849,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z519 u3 3),Z3739,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u71 Z1171 71),(R Z2060 u103 103),Z2802⟩,⟨⟨Z682,Z3948,Z682,Z682⟩,Z1487,(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨Z796,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2434 u103 103),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3410,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z830 1),Z1726,Z2484⟩,⟨⟨(R u7 Z342 7),Z3615,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1060,(R u37 Z1906 37),(R u37 Z2703 37)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3784,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1217,Z2183,Z2843⟩,⟨⟨(R u7 Z719 7),(R (R Z4150 u60 60) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1552 u90 90),Z2353,Z3226⟩⟩,⟨⟨⟨Z152,Z3452,Z152,Z152⟩,(R u84 Z894 84),(R Z1760 u97 97),Z2554⟩,⟨⟨(R u1 Z405 1),Z3656,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1109,(R u101 Z1938 101),Z2760⟩,⟨⟨Z599,Z3827,Z599,Z599⟩,(R u57 Z1248 57),(R (R Z2222 u105 105) u123 123),Z2882⟩,⟨Z754,Z1571,Z2376,Z3292⟩⟩,⟨⟨⟨Z247,Z3519,Z247,Z247⟩,(R u84 Z948 84),Z1824,Z2613⟩,⟨⟨(R Z492 u90 90),Z3708,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u7 Z1141 7),(R Z2035 u39 39),Z2788⟩,⟨⟨Z644,Z3875,Z644,Z644⟩,(R (R Z1388 u89 89) u92 92),Z2276,(R u57 Z2925 57)⟩,⟨Z777,Z1592,(R Z2408 u39 39),Z3319⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3570,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R u84 Z1021 84) u92 92),Z1856,Z2648⟩,⟨⟨Z525,Z3754,Z525,Z525⟩,Z1177,(R u57 Z2074 57),Z2806⟩,⟨⟨Z693,Z4002,Z693,Z693⟩,(R (R Z1498 u89 89) u125 125),Z2332,(R u57 Z3123 57)⟩,⟨Z800,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2444,Z3351⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3430,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u65 Z849 65),Z1732,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z362 71),Z3619,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1073 u69 69),(R u37 Z1910 37),(R u37 Z2716 37)⟩,⟨⟨Z576,Z3791,Z576,Z576⟩,Z1222,(R (R Z2194 u44 44) u59 59),(R Z2856 u103 103)⟩,⟨⟨(R u7 Z725 7),(R (R Z4162 u60 60) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1556,Z2361,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3467,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u84 Z906 84),Z1765,(R Z2563 u58 58)⟩,⟨⟨(R u65 Z424 65),Z3665,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1120,Z1957,Z2766⟩,⟨⟨Z611,Z3832,Z611,Z611⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2254,Z2888⟩,⟨Z762,Z1579,Z2381,Z3299⟩⟩,⟨⟨⟨Z267,Z3527,Z267,Z267⟩,Z961,Z1831,(R Z2619 u59 59)⟩,⟨⟨Z499,Z3715,Z499,Z499⟩,(R u7 Z1148 7),Z2052,Z2793⟩,⟨⟨Z654,Z3879,Z654,Z654⟩,(R (R Z1392 u92 92) u123 123),(R u37 Z2285 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z783,Z1598,Z2414,Z3324⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3577,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1028,Z1866,Z2674⟩,⟨⟨Z532,Z3758,Z532,Z532⟩,Z1191,Z2117,Z2813⟩,⟨⟨Z699,Z4058,Z699,Z699⟩,Z1530,Z2339,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z804,Z1641,(R Z2459 u64 64),Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3384,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z810,(R Z1655 u92 92),Z2467⟩,⟨⟨Z334,Z3593,Z334,Z334⟩,(R Z1046 u5 5),(R u37 Z1876 37),(R u84 Z2683 84)⟩,⟨⟨(R Z545 u67 67),Z3764,(R Z545 u67 67),(R Z545 u67 67)⟩,(R Z1203 u20 20),(R (R Z2142 u10 10) u58 58),(R Z2830 u39 39)⟩,⟨⟨Z704,Z4110,Z704,Z704⟩,Z1541,Z2344,(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3437,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u26 Z873 26),Z1752,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z367 71),Z3644,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1097 u30 30),Z1931,(R u101 Z2742 101)⟩,⟨⟨Z587,Z3809,Z587,Z587⟩,(R u84 Z1227 84),Z2205,Z2865⟩,⟨(R u71 Z740 71),Z1562,Z2368,Z3247⟩⟩,⟨⟨⟨Z182,Z3491,Z182,Z182⟩,Z932,Z1799,(R u122 Z2587 122)⟩,⟨⟨Z477,Z3677,Z477,Z477⟩,Z1127,Z2026,Z2772⟩,⟨⟨Z628,Z3841,Z628,Z628⟩,Z1341,Z2264,Z2907⟩,⟨Z770,Z1584,Z2389,Z3310⟩⟩,⟨⟨⟨Z287,Z3545,Z287,Z287⟩,(R u84 Z1002 84),(R Z1843 u44 44),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z512,Z3722,Z512,Z512⟩,(R u71 Z1165 71),Z2057,Z2799⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z3884,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,(R Z1470 u30 30),Z2299,(R u57 Z3106 57)⟩,⟨Z791,Z1606,Z2427,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3390,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u1 Z821 1),Z1712,Z2479⟩,⟨⟨(R u7 Z339 7),Z3611,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1054,(R u101 Z1901 101),(R u84 Z2692 84)⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z3780,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,Z1212,(R Z2165 u105 105),Z2837⟩,⟨⟨(R u7 Z713 7),Z4143,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1548 u90 90),Z2348,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3445,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u26 Z884 26),Z1757,Z2548⟩,⟨⟨Z386,Z3652,Z386,Z386⟩,(R Z1102 u30 30),(R u101 Z1935 101),Z2755⟩,⟨⟨(R Z596 u92 92),Z3824,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u57 (R u26 Z1242 26) 57),(R (R Z2219 u105 105) u123 123),Z2878⟩,⟨(R u71 Z748 71),Z1566,Z2372,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3503,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z944 84),Z1818,Z2604⟩,⟨⟨(R Z489 u90 90),Z3703,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u7 Z1135 7),Z2031,Z2781⟩,⟨⟨Z635,Z3868,Z635,Z635⟩,(R (R Z1365 u28 28) u59 59),(R Z2273 u124 124),Z2911⟩,⟨Z774,Z1589,(R Z2404 u39 39),(R Z3316 u124 124)⟩⟩,⟨⟨⟨Z293,Z3566,Z293,Z293⟩,(R (R u84 Z1018 84) u92 92),Z1850,(R Z2645 u123 123)⟩,⟨⟨Z520,Z3743,Z520,Z520⟩,(R u71 Z1172 71),(R Z2061 u103 103),Z2803⟩,⟨⟨Z685,(R (R Z3957 u60 60) u124 124),Z685,Z685⟩,(R (R Z1495 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),(R u57 Z3116 57)⟩,⟨Z797,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2435,Z3338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3424,(R u1 Z41 1),(R u1 Z41 1)⟩,Z833,Z1727,Z2485⟩,⟨⟨(R u7 Z343 7),Z3616,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1064,(R u37 Z1907 37),(R u37 Z2706 37)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z3786,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,(R u84 Z1219 84),Z2188,Z2847⟩,⟨⟨(R u7 Z720 7),Z4154,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1553,Z2356,Z3231⟩⟩,⟨⟨⟨Z156,Z3454,Z156,Z156⟩,Z897,(R Z1761 u97 97),Z2557⟩,⟨⟨(R Z410 u10 10),Z3658,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1111,(R u101 Z1939 101),Z2762⟩,⟨⟨Z602,Z3828,Z602,Z602⟩,(R u57 Z1251 57),Z2250,(R Z2883 u64 64)⟩,⟨Z758,Z1572,Z2377,Z3293⟩⟩,⟨⟨⟨Z259,Z3521,Z259,Z259⟩,(R u84 Z950 84),Z1825,(R Z2615 u59 59)⟩,⟨⟨Z493,Z3710,Z493,Z493⟩,(R u7 Z1143 7),Z2048,Z2790⟩,⟨⟨(R Z647 u69 69),Z3876,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u37 Z2278 37),(R u57 Z2926 57)⟩,⟨Z778,Z1594,Z2409,Z3321⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3572,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R u84 Z1022 84) u92 92),Z1858,Z2650⟩,⟨⟨Z526,Z3755,Z526,Z526⟩,Z1182,(R u57 Z2076 57),Z2807⟩,⟨⟨Z695,Z4013,Z695,Z695⟩,(R (R Z1499 u89 89) u125 125),Z2333,(R u57 Z3124 57)⟩,⟨Z801,Z1634,(R (R Z2456 u44 44) u64 64),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3432,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z859 u89 89) u113 113),(R Z1734 u33 33),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z363 71),Z3620,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1075 u69 69),(R u37 Z1911 37),(R u37 Z2719 37)⟩,⟨⟨Z577,Z3792,Z577,Z577⟩,Z1223,(R (R Z2195 u44 44) u59 59),(R Z2858 u103 103)⟩,⟨⟨Z728,Z4163,Z728,Z728⟩,Z1557,Z2362,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z178,Z3469,Z178,Z178⟩,Z909,Z1773,(R Z2565 u58 58)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3666,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1123,Z2011,Z2767⟩,⟨⟨(R Z621 u5 5),Z3833,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),Z2256,Z2890⟩,⟨Z764,Z1580,Z2382,Z3300⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3528,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z969 u67 67),Z1837,(R Z2620 u59 59)⟩,⟨⟨Z500,Z3716,Z500,Z500⟩,(R u7 Z1149 7),Z2053,Z2794⟩,⟨⟨Z656,Z3880,Z656,Z656⟩,(R (R Z1393 u89 89) u123 123),(R u37 Z2290 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨Z785,Z1600,Z2415,Z3325⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3578,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1030,Z1867,Z2676⟩,⟨⟨Z535,Z3759,Z535,Z535⟩,Z1196,Z2122,Z2815⟩,⟨⟨Z700,Z4061,Z700,Z700⟩,Z1534,Z2340,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z805,Z1642,(R (R Z2460 u44 44) u64 64),Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486090 ok2486090)
