import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2482383 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12482895930) (lf 155653) (lf 155653)) (lf 127005875298467) (lf 13758931085) (lf 679987)) (node (node (lf 385055) (lf 139652204838996) (lf 385055) (lf 385055)) (lf 3959840787) (lf 123709622509769) (lf 1148553160883421374)) (node (lf 6715326495144419672198) (lf 34638576148527) (lf 123710025212065) (lf 3293515)) (node (lf 35736342749209) (lf 97926681079912863791333380) (lf 128108407095464) (lf 100065759117336))) (node (node (node (lf 4630585349) (lf 15033958464) (lf 4630585349) (lf 4630585349)) (lf 128105521160329) (lf 5436416017) (lf 7986667575)) (node (lf 5435957257) (lf 1107989974287310998) (lf 14967070931) (lf 3350935)) (node (lf 7969822190145161576584) (lf 140200686117039) (lf 7181475939) (lf 3228003)) (node (lf 123705863905425) (lf 7896134315035445444742) (lf 1941613) (lf 100066027552796))) (node (node (node (lf 1237127) (lf 15302418532) (lf 1237127) (lf 1237127)) (lf 7315218469) (lf 14430134419) (lf 8255135803)) (node (lf 1237139) (lf 67624193450011) (lf 123709890977949) (lf 3227927)) (node (lf 51129505521691) (lf 35738289143840) (lf 59930162274341) (lf 11274616839)) (node (lf 1017906985415508131) (lf 8560226109437932765320) (lf 138554371817676) (lf 102265856147496))) (node (node (node (lf 110511187435657) (lf 14228774996) (lf 110511187435657) (lf 110511187435657)) (lf 16040468655) (lf 531476438915366982) (lf 69827243663455)) (node (lf 1237015) (lf 68723570860061) (lf 69825364451415) (lf 3244349)) (node (lf 4228112407) (lf 680003) (lf 531485236082262054) (lf 14227767303)) (node (lf 1026913085091496068) (lf 1053962173398220994) (lf 1144045712696787118) (lf 12214362166)))) (node (node (node (node (lf 1204357) (lf 15033909306) (lf 1204357) (lf 1204357)) (lf 8486322024707362447494) (lf 8707854109071898083468) (lf 1859795)) (node (node (lf 1433745) (lf 138552827412566) (lf 1433745) (lf 1433745)) (lf 34638307680279) (lf 123709622395033) (lf 141304224555201)) (node (lf 1253401) (lf 69823216705567) (lf 141302345474265) (lf 3244369)) (node (lf 35736342700049) (lf 125907571875973) (lf 7449960547) (lf 13087473688))) (node (node (node (lf 1122437) (lf 139650862661696) (lf 1122437) (lf 1122437)) (lf 8560118009301034123400) (lf 123709085524113) (lf 16577781975)) (node (lf 14026940557) (lf 12953526455) (lf 1810525) (lf 3326217)) (node (lf 50031738724379) (lf 140200551866551) (lf 7181459491) (lf 3211631)) (node (lf 8264866511433774596240) (lf 44535120453701) (lf 68726792478821) (lf 13087506460))) (node (node (node (lf 22541129293829) (lf 16913031292) (lf 22541129293829) (lf 22541129293829)) (lf 59376446767116) (lf 51132995625029) (lf 68727664902236)) (node (lf 14161240211) (lf 4501284809600976371738) (lf 123709890928845) (lf 3326235)) (node (lf 414364153013288972) (lf 106115691389089) (lf 59380406452260) (lf 12482723847)) (node (lf 6778298403) (lf 876621) (lf 8523735147) (lf 109962437656616))) (node (node (node (lf 7379382255801213173892) (lf 15302516836) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226791) (lf 119311441748167) (lf 572024230805094462)) (node (lf 30238650343447) (lf 8389107741) (lf 12913288357382577569822) (lf 3326271)) (node (lf 10805829787) (lf 1728707) (lf 9076870068535266394278) (lf 1835015)) (node (lf 56627600613411) (lf 7315529805) (lf 7382859856) (lf 13893025846)))) (node (node (node (node (lf 1335431) (lf 139650460008506) (lf 1335431) (lf 1335431)) (lf 2751774756) (lf 778319) (lf 974951)) (node (node (lf 1433759) (lf 16913268860) (lf 1433759) (lf 1433759)) (lf 531458844581576742) (lf 6241869851) (lf 3162371)) (node (lf 17593863946248) (lf 96114251522628260181950494) (lf 9445746397716005191888) (lf 3277149)) (node (lf 123705863954589) (lf 8412670170696942895236) (lf 4501501009324950700074) (lf 116558433779736))) (node (node (node (lf 1613957) (lf 1695939) (lf 1613957) (lf 1613957)) (lf 3959775267) (lf 6107603027) (lf 8523849851)) (node (lf 11879587985) (lf 106115288719513) (lf 68725718556749) (lf 3326221)) (node (lf 102815008792731) (lf 140200551833759) (lf 15369789603) (lf 3342703)) (node (lf 2886000675) (lf 40136872591368) (lf 1024109) (lf 116558702215196))) (node (node (node (lf 22541666230281) (lf 116561655005256) (lf 22541666230281) (lf 22541666230281)) (lf 4228243499) (lf 6174711876) (lf 68726725247036)) (node (lf 1286297) (lf 12752216218) (lf 139103322218653) (lf 3326241)) (node (lf 14832345243) (lf 1153027620231119024) (lf 1044961022799544484) (lf 1597447)) (node (lf 6778298373) (lf 1679555) (lf 8523735087) (lf 117659019165736))) (node (node (node (lf 1946263557) (lf 16913129596) (lf 1946263557) (lf 1946263557)) (lf 106114751733905) (lf 9076798002144061571270) (lf 141304358953151)) (node (lf 47832447049751) (lf 35738356244527) (lf 140202833862871) (lf 3227973)) (node (lf 12819095707) (lf 55530505183301) (lf 9076870067985174806694) (lf 15435874311)) (node (lf 56628540203047) (lf 6241755149) (lf 974947) (lf 125356540198966)))) (node (node (node (node (lf 873787397950718084) (lf 12885549120) (lf 873787397950718084) (lf 873787397950718084)) (lf 2751758344) (lf 1827023) (lf 8523800663)) (node (node (lf 1187857) (lf 139653278580836) (lf 1187857) (lf 1187857)) (lf 135802505339063) (lf 4501428942933745877018) (lf 3252619)) (node (lf 10805780617) (lf 140200686117051) (lf 9445746397715736690848) (lf 3293535)) (node (lf 106113677893777) (lf 98530627489893313900199942) (lf 16040943843) (lf 126454038577176))) (node (node (node (lf 188423) (lf 14362894422) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 14430150867) (lf 8523833451)) (node (lf 1204243) (lf 12416524441) (lf 12839352759550854397980) (lf 3260687)) (node (lf 981871590655615122) (lf 1581121) (lf 8634112179769926238370) (lf 10200743943)) (node (lf 15235063971) (lf 119310502109321) (lf 139104127639781) (lf 126454307012636))) (node (node (node (lf 79791760533807327459983364) (lf 126457259802696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449600047) (lf 14832804037) (lf 17181941980)) (node (lf 1286277) (lf 35738222026781) (lf 139103053652125) (lf 3326247)) (node (lf 4228128799) (lf 1153027619828400288) (lf 61029808365607) (lf 13422878792)) (node (lf 11342749829) (lf 1925327) (lf 140203773485287) (lf 138549740404776))) (node (node (node (lf 112159850864772) (lf 15034122324) (lf 112159850864772) (lf 112159850864772)) (lf 3959873587) (lf 9076798002144061472918) (lf 1153061708850118878)) (node (lf 118208171548823) (lf 35738356211743) (lf 9371954918371161129118) (lf 3162443)) (node (lf 14966841503) (lf 55531042086981) (lf 128108474212521) (lf 17046683655)) (node (lf 100616656707747) (lf 15906513101) (lf 1007699) (lf 105565599039546))))) (node (node (node (node (node (lf 286739) (lf 13893058618) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 15906611405) (lf 549504032302579762)) (node (node (lf 9961593105864873607174) (lf 15034138710) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1507492) (lf 123709622509721) (lf 141304359002337)) (node (lf 7895918115861830975622) (lf 34638576148511) (lf 141302345490641) (lf 3342667)) (node (lf 18143888220177) (lf 117111747322053) (lf 1925227) (lf 102264782405656))) (node (node (node (lf 2483134469) (lf 125357211287616) (lf 2483134469) (lf 2483134469)) (lf 6789194545579406164104) (lf 12396576851988690042896) (lf 17114783975)) (node (lf 5436088337) (lf 1107986675685179542) (lf 14967070875) (lf 3178761)) (node (lf 1269787) (lf 140200686117023) (lf 6778806307) (lf 3309923)) (node (lf 123708011454617) (lf 8486430125394151096454) (lf 7315742821) (lf 102265050841116))) (node (node (node (lf 1368199) (lf 15435874371) (lf 1368199) (lf 1368199)) (lf 7315365925) (lf 14698569875) (lf 2072701)) (node (lf 1269907) (lf 4501284810151336230954) (lf 139103053766869) (lf 3277079)) (node (lf 51129237069837) (lf 4362584096) (lf 59380406698052) (lf 11275395112)) (node (lf 1351717) (lf 8560262138234951729288) (lf 138554371768524) (lf 105564391079976))) (node (node (node (lf 110512261177481) (lf 14362992726) (lf 110512261177481) (lf 110512261177481)) (lf 11745452199) (lf 531476438915366934) (lf 69827243532351)) (node (lf 17044108140563) (lf 4362575901) (lf 69825364451359) (lf 3211583)) (node (lf 6375596055) (lf 811075) (lf 531481387455791142) (lf 14228185172)) (node (lf 1368103) (lf 1679437) (lf 7382859856) (lf 13087719478)))) (node (node (node (node (lf 1335429) (lf 125356808634426) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 1695823) (lf 16510632146)) (node (node (lf 1695889) (lf 139652339056726) (lf 1695889) (lf 1695889)) (lf 30239992635415) (lf 977398781112287384) (lf 141304291885248)) (node (lf 18143619768329) (lf 69823216672815) (lf 123709890961569) (lf 3342673)) (node (lf 10625473221738958618640) (lf 125908377247941) (lf 8255299691) (lf 109961363914776))) (node (node (node (lf 13221568645) (lf 13422362691) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034107016) (lf 941365585509941392) (lf 16577781943)) (node (lf 10805715081) (lf 12416639145) (lf 68725718605909) (lf 3178765)) (node (lf 50031738707987) (lf 140200551866543) (lf 106993846205060452603936802) (lf 3244399)) (node (lf 1335331) (lf 40136939708425) (lf 8389501029) (lf 109961632350236))) (node (node (node (lf 22541666164741) (lf 17046683715) (lf 22541666164741) (lf 22541666164741)) (lf 59377654775820) (lf 50583239802948) (lf 68727664902204)) (node (lf 1253523) (lf 105015911211163) (lf 139103322218709) (lf 3178785)) (node (lf 414364153214640140) (lf 141300197744825) (lf 130307766132901) (lf 12483354682)) (node (lf 2751766533) (lf 876635) (lf 7449960495) (lf 11274936360))) (node (node (node (lf 7379454317793297612932) (lf 15435874383) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16040452263) (lf 122610110881943) (lf 572024230804963390)) (node (lf 47830836387863) (lf 11658900736126696767516) (lf 123710025195735) (lf 3350935)) (node (lf 10805829783) (lf 1859779) (lf 8781695141208057757862) (lf 1835143)) (node (lf 30239724216359) (lf 5436448781) (lf 901200) (lf 116560447045686)))) (node (node (node (node (lf 1335443) (lf 12885450816) (lf 1335443) (lf 1335443)) (lf 22542538801160) (lf 909391) (lf 974935)) (node (node (lf 1695903) (lf 17047486590) (lf 1695903) (lf 1695903)) (lf 531458844581576726) (lf 6376087635) (lf 3187075)) (node (lf 2147688456) (lf 106115691405495) (lf 8302034753247350751392) (lf 3211615)) (node (lf 123705863954585) (lf 8412670172895966150788) (lf 16040960235) (lf 117657945423896))) (node (node (node (lf 13221798021) (lf 14227767363) (lf 13221798021) (lf 13221798021)) (lf 7181000739) (lf 5704933395) (lf 8389615723)) (node (lf 14027071633) (lf 101717107875993) (lf 51132995575837) (lf 3162383)) (node (lf 102814874558611) (lf 9371810785588751483038) (lf 15772475619) (lf 3252619)) (node (lf 3615787041520735256611) (lf 43985364631560) (lf 893005) (lf 117658213859356))) (node (node (node (lf 40133852274697) (lf 117661166649416) (lf 40133852274697) (lf 40133852274697)) (lf 7449468971) (lf 14832804051) (lf 141304224653533)) (node (lf 1253509) (lf 12550750362) (lf 139103053717709) (lf 3211559)) (node (lf 990879889489084556) (lf 1153027620231119008) (lf 1062975421309026468) (lf 1105987)) (node (lf 11342749859) (lf 1794253) (lf 69826438324327) (lf 15033761832))) (node (node (node (lf 5167620109) (lf 17046683727) (lf 5167620109) (lf 5167620109)) (lf 105564995961000) (lf 8191327264458147414166) (lf 141304358887615)) (node (lf 84023517546408279781031942) (lf 35738356244511) (lf 140202833862815) (lf 3211591)) (node (lf 14966579355) (lf 42336097181701) (lf 128108608659657) (lf 15436144742)) (node (lf 88859811084653856798556166) (lf 7315496973) (lf 974931) (lf 126456051843126)))) (node (node (node (node (lf 1089541) (lf 13893107776) (lf 1089541) (lf 1089541)) (lf 101716705222823) (lf 1958095) (lf 8523800631)) (node (node (lf 1140957193) (lf 138553901154406) (lf 1140957193) (lf 1140957193)) (lf 105015642742935) (lf 14967087323) (lf 3260675)) (node (lf 12416458905) (lf 106115691372719) (lf 9445746396616225063072) (lf 3318163)) (node (lf 123705863938193) (lf 98531217785703672605851654) (lf 16040943787) (lf 138548666662936))) (node (node (node (lf 319495) (lf 1835075) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 14698586323) (lf 8523833435)) (node (lf 1812127763) (lf 106115288604825) (lf 12839492372788972978204) (lf 3293455)) (node (lf 981886983952621714) (lf 35738356260897) (lf 1876069) (lf 10201653272)) (node (lf 11476983971) (lf 128107668971721) (lf 139104127590605) (lf 138548935098396))) (node (node (node (lf 79791760605864921497911300) (lf 138551887888456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879702699) (lf 990910679573217476) (lf 16980476124)) (node (lf 1745053) (lf 68723839311931) (lf 8265136760400524181660) (lf 3195179)) (node (lf 6375612447) (lf 1597507) (lf 56631493189671) (lf 1695751)) (node (lf 15369314469) (lf 1794243) (lf 140203773485231) (lf 139649252048936))) (node (node (node (lf 112160656171140) (lf 125358553464916) (lf 112160656171140) (lf 112160656171140)) (lf 3691405347) (lf 9076798001593970114710) (lf 1153061708850118846)) (node (lf 118209782161559) (lf 69823350956087) (lf 9371950412022486253726) (lf 3195211)) (node (lf 1318945) (lf 46734412128261) (lf 128108541542600) (lf 17046757502)) (node (lf 127004935774371) (lf 14027432077) (lf 1007667) (lf 12482797626))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116560715481146) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 14832738445) (lf 2023651)) (node (node (lf 1187975) (lf 125358687682646) (lf 1187975) (lf 1187975)) (lf 1499191) (lf 123709622493385) (lf 141304359002305)) (node (lf 7896026202252887867526) (lf 69823216705591) (lf 123710025113761) (lf 3178833)) (node (lf 35736342732825) (lf 125907840344261) (lf 7449976939) (lf 105563317338136))) (node (node (node (lf 4630814725) (lf 126456722931776) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034123428) (lf 123709085556937) (lf 17114783959)) (node (lf 10805715085) (lf 9076653869361651826838) (lf 14698569883) (lf 3211529)) (node (lf 32437673631771) (lf 105015911309487) (lf 7181492323) (lf 3342691)) (node (lf 123708011454609) (lf 8486466157489704943750) (lf 8389501035) (lf 105563585773596))) (node (node (node (lf 1630343) (lf 15436636262) (lf 1630343) (lf 1630343)) (lf 32988167700492) (lf 8043744303020015894674) (lf 68727731888189)) (node (lf 1728659) (lf 4501284810151336230938) (lf 121510733455517) (lf 3195163)) (node (lf 51131384602653) (lf 4362567712) (lf 59380406698020) (lf 12214255623)) (node (lf 2751766563) (lf 8560262142083443769480) (lf 1957999) (lf 11274838056))) (node (node (node (lf 110512261243017) (lf 1835087) (lf 110512261243017) (lf 110512261243017)) (lf 12819226795) (lf 531472590289027094) (lf 69826438225983)) (node (lf 30238247673875) (lf 8389140541) (lf 69825364418591) (lf 3244351)) (node (lf 6375858207) (lf 1614019) (lf 531485236082032678) (lf 14362001415)) (node (lf 25841275035683) (lf 5436448837) (lf 901228) (lf 109963377180726)))) (node (node (node (node (lf 1597573) (lf 126456320278586) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 663631) (lf 2023543)) (node (node (lf 1302663) (lf 15302656100) (lf 1302663) (lf 1302663)) (lf 34638307581975) (lf 1794139) (lf 141304291655872)) (node (lf 2147688470) (lf 69823216672799) (lf 141302345441441) (lf 3178845)) (node (lf 10625612834976808796176) (lf 125908377182341) (lf 7449960491) (lf 10201194520))) (node (node (node (lf 13221601413) (lf 13423370312) (lf 13221601413) (lf 13221601413)) (lf 1400875) (lf 1728595) (lf 16577650871)) (node (lf 11879456905) (lf 12416639129) (lf 51133398294557) (lf 3195149)) (node (lf 10404368998033204142098) (lf 140200551866527) (lf 15504023779) (lf 3285391)) (node (lf 2617548835) (lf 44535120453641) (lf 893029) (lf 10469629980))) (node (node (node (lf 40133852209157) (lf 17047249022) (lf 40133852209157) (lf 40133852209157)) (lf 59377654726668) (lf 6174711890) (lf 68727664771132)) (node (lf 1286291) (lf 104466155389082) (lf 139103322218701) (lf 3211553)) (node (lf 10805813403) (lf 141300197695649) (lf 1062977070778040516) (lf 12885426183)) (node (lf 6778331173) (lf 12175328519692063703106) (lf 8523735143) (lf 13892911144))) (node (node (node (lf 1155085) (lf 15436734566) (lf 1155085) (lf 1155085)) (lf 16040583343) (lf 122609976631447) (lf 572024230268092478)) (node (lf 47832447000599) (lf 1564735) (lf 140202833862875) (lf 3178821)) (node (lf 12819112095) (lf 1613893) (lf 9076843046387410583718) (lf 15301640199)) (node (lf 56628003282983) (lf 6241755205) (lf 884816) (lf 117659958689846)))) (node (node (node (node (lf 1597587) (lf 13087801408) (lf 1597587) (lf 1597587)) (lf 22542538801160) (lf 1712335) (lf 974903)) (node (node (lf 1695919) (lf 126459138850916) (lf 1695919) (lf 1695919)) (lf 531454995955236886) (lf 8255168603) (lf 3195139)) (node (lf 12416393367) (lf 106115691405487) (lf 9445746397716005191840) (lf 3244383)) (node (lf 123708011454623) (lf 1630279) (lf 15906726115) (lf 15033630744))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (lf 7181131819) (lf 6107619411) (lf 8389615707)) (node (lf 14027202705) (lf 12953526441) (lf 68725718556701) (lf 3211535)) (node (lf 120409073885339) (lf 9371810785588483047582) (lf 15504007331) (lf 3187075)) (node (lf 11208532131) (lf 43985364615176) (lf 68726792429645) (lf 15033663516))) (node (node (node (lf 40134926016521) (lf 15034024008) (lf 40134926016521) (lf 40134926016521)) (lf 4228243495) (lf 14295916741) (lf 140754468831452)) (node (lf 14295441541) (lf 104466155389082) (lf 121510330736797) (lf 3227943)) (node (lf 1302559) (lf 1153027620231053472) (lf 1892455) (lf 1597575)) (node (lf 125905424130211) (lf 1925325) (lf 69826438324271) (lf 125355600674856))) (node (node (node (lf 9887797112474236461060) (lf 17047347326) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 97318457376912) (lf 9076798002144061571222) (lf 141304358756543)) (node (lf 100615582834835) (lf 69823350956091) (lf 140202699612375) (lf 3227975)) (node (lf 12819095703) (lf 55531042054213) (lf 128108608659625) (lf 16912449543)) (node (lf 88859811120685952352403462) (lf 14027432133) (lf 974899) (lf 138550679928886)))) (node (node (node (node (lf 872488965) (lf 116561118134336) (lf 872488965) (lf 872488965)) (lf 101716168335497) (lf 1712209) (lf 7986798679)) (node (node (lf 2214731789) (lf 139653412798566) (lf 2214731789) (lf 2214731789)) (lf 855785096552431766) (lf 14832853203) (lf 3285391)) (node (lf 12416393353) (lf 106115691372703) (lf 1859683) (lf 3342687)) (node (lf 123708011454621) (lf 98531217821735768159698950) (lf 15772442795) (lf 139648178307096))) (node (node (node (lf 581639) (lf 1835203) (lf 581639) (lf 581639)) (lf 128654538793122) (lf 14295916691) (lf 8523833403)) (node (lf 5570224147) (lf 864792845495894168) (lf 123709890978005) (lf 3326223)) (node (lf 1286173) (lf 4362584124) (lf 59930162520133) (lf 10469212167)) (node (lf 15235080355) (lf 8560262142083443769540) (lf 138554371817700) (lf 139648446742556))) (node (node (node (lf 110512261111941) (lf 139651399532616) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 1761367) (lf 140754468831452)) (node (lf 1745029) (lf 4094124061) (lf 9298154428528259072156) (lf 3244331)) (node (lf 2080595991) (lf 565315) (lf 61029808136231) (lf 1105999)) (node (lf 125905424130181) (lf 1925315) (lf 140203773452463) (lf 102266795671606))) (node (node (node (lf 253969) (lf 126458065109076) (lf 253969) (lf 253969)) (lf 3691405331) (lf 123709622509781) (lf 1153061708849987774)) (node (lf 118209782145171) (lf 69823350956079) (lf 123710025212113) (lf 3244363)) (node (lf 18144022470681) (lf 55531042021381) (lf 128108541542568) (lf 85772107743256)) (node (lf 100617059377319) (lf 14832738501) (lf 811091) (lf 13087752250))))) (node (node (node (node (node (lf 1106053) (lf 117660227125306) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 15906480269) (lf 2023635)) (node (node (lf 1302673) (lf 126458199326806) (lf 1302673) (lf 1302673)) (lf 34638307680295) (lf 123709622493337) (lf 141304358772929)) (node (lf 7896026205551422750854) (lf 69823216705583) (lf 141302345490593) (lf 3211601)) (node (lf 35736342732817) (lf 125908377215173) (lf 7315742763) (lf 10201096216))) (node (node (node (lf 306264566675865605) (lf 138551351017536) (lf 306264566675865605) (lf 306264566675865605)) (lf 8560118005452542083208) (lf 123709085556881) (lf 17114783927)) (node (lf 11879456909) (lf 1107989974220062870) (lf 999920078253867162) (lf 3227913)) (node (lf 32437539397651) (lf 105015911309471) (lf 6913024035) (lf 3162479)) (node (lf 7084274890716363292816) (lf 1646665) (lf 893035) (lf 10469531676))) (node (node (node (lf 1122313) (lf 16912449603) (lf 1122313) (lf 1122313)) (lf 59377654775844) (lf 1744981) (lf 68726792364093)) (node (lf 10403111059) (lf 4501275802401721630746) (lf 139103053766813) (lf 3277083)) (node (lf 414364153214640154) (lf 106115691389105) (lf 55531914428452) (lf 12214919222)) (node (lf 55528088969251) (lf 745549) (lf 7449960551) (lf 13087604776))) (node (node (node (lf 6198790635083801870468) (lf 1835215) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452267) (lf 531476438915268630) (lf 572024230805094494)) (node (lf 47830433718291) (lf 68723839311901) (lf 12913148743045081579550) (lf 3277119)) (node (lf 3468267126628559306774) (lf 1630403) (lf 9076870068535266394310) (lf 14362402902)) (node (lf 30239321546787) (lf 6241787981) (lf 7382859856) (lf 12214460470)))) (node (node (node (node (lf 1204359) (lf 138550948364346) (lf 1204359) (lf 1204359)) (lf 22542605918217) (lf 647239) (lf 1040503)) (node (node (lf 1433735) (lf 15436873830) (lf 1433735) (lf 1433735)) (lf 279253416822489110) (lf 6376104027) (lf 141304157438144)) (node (lf 1677901832) (lf 96114251527134608856825886) (lf 141302345375905) (lf 3244381)) (node (lf 106113677910173) (lf 7822338331541218279556) (lf 7181459499) (lf 13892780056))) (node (node (node (lf 1351813) (lf 1695811) (lf 1351813) (lf 1351813)) (lf 3959808043) (lf 5839167571) (lf 1144050110474928310)) (node (lf 14026940553) (lf 106115288719529) (lf 68725718605853) (lf 3244301)) (node (lf 10404369013426501156891) (lf 140200551833775) (lf 15772459235) (lf 3309935)) (node (lf 2885984291) (lf 44535120437257) (lf 8389501005) (lf 13892812828))) (node (node (node (lf 40134925950981) (lf 13893173320) (lf 40134925950981) (lf 40134925950981)) (lf 1433647) (lf 5704925252) (lf 563017030879117372)) (node (lf 1745043) (lf 12752216234) (lf 123709890863261) (lf 3277089)) (node (lf 10537361549) (lf 869299194036617376) (lf 1062977070778040484) (lf 12886007872)) (node (lf 55528088969221) (lf 1695949) (lf 7449927727) (lf 116559507521576))) (node (node (node (lf 1946296333) (lf 16912449615) (lf 1946296333) (lf 1946296333)) (lf 106114751783081) (lf 122609976533143) (lf 572022031244836926)) (node (lf 47832446984211) (lf 35738356244535) (lf 123710025195679) (lf 3195205)) (node (lf 10671579287) (lf 46734412161093) (lf 9076870068535266164902) (lf 15301927012)) (node (lf 56628540153895) (lf 7315628109) (lf 1007735) (lf 15033876534)))) (node (node (node (node (lf 1597603) (lf 109964048269376) (lf 1597603) (lf 1597603)) (lf 2751774728) (lf 1695943) (lf 8523800679)) (node (node (lf 927837191354318982) (lf 138553766936676) (lf 927837191354318982) (lf 927837191354318982)) (lf 531458844581478422) (lf 6376087579) (lf 3227907)) (node (lf 14563877015) (lf 106115691405471) (lf 9445746397716005126304) (lf 3277151)) (node (lf 123705863938201) (lf 56630687899719) (lf 15906726059) (lf 125354526933016))) (node (node (node (lf 73735) (lf 14362001475) (lf 73735) (lf 73735)) (lf 10994736881380318601250) (lf 5839151123) (lf 8389615675)) (node (lf 7674638256168252833928) (lf 12953526425) (lf 68725718491165) (lf 3244303)) (node (lf 120409073868947) (lf 9371806279240076607646) (lf 15772442787) (lf 3219847)) (node (lf 11476967587) (lf 128107668906183) (lf 8389501029) (lf 125354795368476))) (node (node (node (lf 40134926082057) (lf 125357748158536) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 14564368581) (lf 17181941996)) (node (lf 1745049) (lf 4362575931) (lf 139103053717661) (lf 3309863)) (node (lf 2214846487) (lf 9445602264933327044768) (lf 61029808365639) (lf 13422362631)) (node (lf 15369281699) (lf 1794255) (lf 110621361574202983892762670) (lf 126455112319016))) (node (node (node (lf 112710479126669) (lf 117661971955796) (lf 112710479126669) (lf 112710479126669)) (lf 105564995911824) (lf 9076770979996205891734) (lf 140203773386943)) (node (lf 100615985504407) (lf 35738356211759) (lf 8265145767599913156766) (lf 3342663)) (node (lf 14966579351) (lf 46734143692805) (lf 128108608430249) (lf 16912539772)) (node (lf 96218610196643) (lf 14832771277) (lf 1007715) (lf 139650191573046)))) (node (node (node (node (lf 2483101701) (lf 117660629778496) (lf 2483101701) (lf 2483101701)) (lf 128105521160359) (lf 5436448841) (lf 7986798647)) (node (node (lf 2214731785) (lf 139654889193596) (lf 2214731785) (lf 2214731785)) (lf 1107989974287311014) (lf 14832853147) (lf 3326211)) (node (lf 14564139161) (lf 140200686117047) (lf 6913040483) (lf 3195235)) (node (lf 106113677861009) (lf 127008023060679) (lf 1071986469458690218) (lf 92369446043676))) (node (node (node (lf 1122439) (lf 15301640259) (lf 1122439) (lf 1122439)) (lf 128655344124075) (lf 14698602707) (lf 8255266875)) (node (lf 369322658980085779) (lf 1531963) (lf 139103322218715) (lf 3211543)) (node (lf 18143888236557) (lf 35738289143840) (lf 55531981545509) (lf 10470088732)) (node (lf 15235113123) (lf 7969930299079227113608) (lf 130307833233612) (lf 100066832859176))) (node (node (node (lf 92919001391241) (lf 14227767375) (lf 92919001391241) (lf 92919001391241)) (lf 12819243183) (lf 52232641372183) (lf 2089087)) (node (lf 954848893111255172) (lf 8389107771) (lf 1826911) (lf 3309867)) (node (lf 6375596059) (lf 581699) (lf 531485236082262086) (lf 1695879)) (node (lf 15369281669) (lf 1925339) (lf 1076488969238724782) (lf 105565330604086))) (node (node (node (lf 385041) (lf 138552693194836) (lf 385041) (lf 385041)) (lf 3959840803) (lf 119311441764553) (lf 1153061708313116862)) (node (lf 118209782210711) (lf 69823350956063) (lf 141302345490653) (lf 3260747)) (node (lf 35736342749213) (lf 97926090784102505085681668) (lf 128108541313192) (lf 92369177608216)) (node (lf 127005875314855) (lf 15906480325) (lf 811059) (lf 109963645616186))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x32c06981d30031 0xe1c22d48a18506 0x118c30082929147 0x7c42e78560914b) (w 0x22a60768464914f 0x17fc14848ab8c42 0x22be0f788ad8ac2 0x8f41eec3dd0031)) (q (w 0x64404b48b1836e 0x18dc32548b38336 0x1a5c39986fc916b 0x11ea45bc005079a) (w 0x1a6434b48b9887e 0x1cdc35a4697800a 0x1a6600280830d2a 0x51c0388127024a))) (q (q (w 0x4c0f041478296 0x110c30548bb8012 0x22f61b6844e8887 0x22fe0ca81a5012d) (w 0x1a8604186a10d79 0x187c2b085ff0529 0x230609882d08d7b 0x16c35987350d45)) (q (w 0x68404b46a38106 0x231625a864c9187 0x1582463c43908e1 0x5c425348c983de) (w 0x233626b865a9197 0x199a467c43908e9 0x6141a248d189be 0x23562e685e491a7)))) (q (q (q (w 0x235e0b780c70201 0x236629685750ad1 0x40a46dc4d70cb1 0x237614f82a302ea) (w 0x1ad446fc7370df5 0x19aa470c083079a 0x5cc09c48e3860a 0xae40ed822682e7)) (q (w 0xae43e148e58af2 0x1a0c41048e7856e 0x1ff43a5801891d3 0x1d8c43080968ffb) (w 0x23b641a801891d7 0x152236dc7370db5 0x1cdc36248ef8b5a 0x23c6217844e8d8b))) (q (q (w 0xf141e183f50725 0xfd60ed8282878b 0xb7440748f38572 0xc6416848f585d2) (w 0x23e60e9828291ef 0x25a450c2b91141 0x1d6445048fb84de 0x16c42f648fd905a)) (q (w 0x240618d829c91ff 0x97c481c16d012d 0x24060fe8900920b 0xf0a483c317012d) (w 0x19ea484c36506ce 0xa8a485c31f0c4e 0xe1c2a8490d83f2 0x244615a8282921f))))) (q (q (q (q (w 0x18c4489c5b70c95 0xe7c3148476922b 0x24660ff8226922f 0x246e1ff83fd0ca9) (w 0x247631383310541 0x247e2d084a90ca9 0x1532490c2e30689 0x75411349238a5a)) (q (w 0x249e1328096924b 0xa82494c1fd012d 0xc8c04b492b8626 0x1d8c450492d8642) (w 0xbb41a04835906a 0x9342c382368683 0x16dc328492f848a 0x24ce19482a09263))) (q (q (w 0xb44169816d124d 0x241a493c16902db 0xc144144907862a 0x13c4312867c926b) (w 0x25a49cc683126f 0x224249dc32b065a 0xb5c407493d85ca 0x20543a788a0927f)) (q (w 0x1bee37d83cc9143 0x1e6a4a0c5310a9d 0xe7c23d494385ca 0x251e3428656928b) (w 0x15324a4c62d0541 0xc9c168494b870e 0x10b423a494d8262 0x186c1828292929f)))) (q (q (q (w 0x17d42fd866a92a3 0x255631e82c292a7 0x19b633785ef0cd9 0xd0a337c42f08c5) (w 0x17344574957813e 0xb3a457c61b05f6 0x1784136895984ce 0x18c4325495b8b26)) (q (w 0xe942bb83a092bb 0x258639b869492bf 0xf324b1c51f0a89 0x25a37cc6930df2) (w 0x19624b2c0b104c2 0x7542a749678996 0x25ae17d833c92d3 0x15424b6c0f7012d))) (q (q (w 0x15424b7c1dd071a 0x25c629683870ae6 0x89a4b9c0b1012d 0x1cb4373497583ba) (w 0x20c18886e78d72 0x62c02b842292ef 0x1acc34986cb0e0a 0x84410c82550106)) (q (w 0xadc14146938146 0x25ee24f813892f3 0x165c1f0497d8186 0xc4c168497f8806) (w 0x260e0f782109303 0x26162a285f70c95 0xa524c3c455071d 0x22d24c4c0390076)))))) (q (q (q (q (q (w 0x7bc148498b8b62 0x15cc2b6498d8c3e 0x263e2968629073e 0x230a4c8c0fb0545) (w 0xac1c748c38326 0x89c2a7855107fe 0x25a2015c96f03ba 0x15124b4c52d0aea)) (q (w 0x265632789938bee 0x43a4cbc3890aa1 0x614086499980ae 0x7ac18082909337) (w 0xf3434e86fe933b 0xcf237fc7110d3b 0x72c10c499f85ae 0x268e0fc829e9343))) (q (q (w 0xa824d2c5750a9d 0x22724d3c0fb0566 0x15c08949a98c22 0x26b61b684509357) (w 0x23c24d7c0fb0541 0x17f422749b186ea 0x16b42a249b38a8e 0x78c10849b58a3e)) (q (w 0x26e61ba8548936f 0xcfa4ddc51f0a85 0x1bf41e649bd830a 0x26fe30a87f68dfb) (w 0xa8a4dec2d91379 0xbbc4c649c181fa 0x6144d549c384f2 0x271e02b8218938b)))) (q (q (q (w 0x267a4e4c4010aa5 0x76c48849cb85de 0x273e217844c939b 0x8fa4e8c1ff053d) (w 0xaac14149d384b6 0x1c1439a86b293ab 0x36c3de49d78106 0x276e06b888093b3)) (q (w 0x20a4eec51f0abd 0x3b408646b58d6a 0xc5c09882cc93bf 0x3b4310829293c3) (w 0x27960fc88dc93c7 0x1a624ddc3751375 0x11324f3c0e901ca 0x149c45b49e98bf2))) (q (q (w 0x18242b849eb8a4a 0x22d616d88b493db 0xa8c15082691205 0x27be303845a9207) (w 0xf324f8c5a10cb5 0xb8c3de47038e06 0xa408c806693e7 0x10fc27c41198156)) (q (w 0x240227cc47708f2 0x12744bf4901855e 0x25fe1b486590cae 0x27d631185350c15) (w 0x43a353c7330d4d 0x15cc2b349f781ca 0x27ee076810e93f3 0x12378c7330de1))))) (q (q (q (q (w 0x19aa348c7350d22 0x18c11449fd8c62 0x28062cd823c93ff 0x25a501c62d0c15) (w 0x18c4326474b8e96 0x25d602e8974940b 0x112a503c42f08c9 0x282e3268a098bf2)) (q (w 0x1462506c05f016d 0xcc404b4a0f8852 0x9c447d4a11865e 0x19fc176898c9427) (w 0x10643f487cd10da 0xdb41de4a158836 0xc7418d8096942f 0x286e11d82d29433))) (q (q (w 0xd4c1ac817511f5 0x23462e288d091f7 0x11c24d4c60f1351 0x24a224ec49d0936) (w 0x24a6150829f01ee 0x137250ec42f0895 0xd941c94a1f827a 0x1dec48388108727)) (q (w 0x1fb2510c2ed13fa 0xb42511c6130c2a 0x183c4df4a25893e 0x1ae639686b8937f) (w 0x1b9e18786e70105 0x289e314839f08f1 0x11ce239860708f1 0x11e620c84150a31)))) (q (q (q (w 0x28a620e85c50bd5 0xefa515c5d90cf5 0x21c19b42218442 0x1cd43654a2d8112) (w 0x18a42b84a2f8d66 0x28bc0414a318a5a 0x139427088e0945f 0x28d618c867e9467)) (q (w 0xb3a51bc13905a1 0x18c43244a398b2e 0x1d2e401874a9477 0xa9a51ec0fb08e5) (w 0x104021877b0c4e 0x290624d867c947f 0x290e31680ff0541 0x112a522c4290a25))) (q (q (w 0x1bac3924a4786da 0x1c96002852b0d3e 0xa82524c12d058d 0x14c40e04a4b81fa) (w 0x24160588904949b 0x1c4a34ac6950009 0x237e27383cd11be 0x1a02527c0ed0529)) (q (w 0x258435f4a518c4e 0x1ae404146bf800a 0x258607684628d73 0xe7c2b34a53885e) (w 0x147c2b04a558c52 0x19fc514851694af 0x28a6496868709e6 0x25f246bc04111ad))))))) (q (q (q (q (q (q (w 0xfc08c497d82a2 0x28061338a008233 0x412035c03f00d5 0xd9c1d141058082) (w 0xe861b383a08747 0x13da1d2c3670749 0x106427d44f78832 0x14e61b5853889f7)) (q (w 0xe422f0c41b0bc1 0xda4222439186ca 0x82e021820a888b 0x177a102c0430409) (w 0x10c10345df8836 0x8260218208840f 0x41a080c0410201 0x10408141078082))) (q (q (w 0x10ae20a842a8207 0x19a034c03f00d1 0xd941c74067807e 0x259620d8964871f) (w 0x3ca52cc32914a1 0x103421140f38072 0xe6601e83988847 0xe721cdc03d0735)) (q (w 0xdc02c439d807a 0x16e01b805a80b3 0x13a21bfc35d06fd 0x104427344e98822) (w 0x175e20985d689cf 0x14aa1c0c35d0701 0xec0f9452b86c6 0x7d601d81f483e7)))) (q (q (q (w 0x2542472c06511c9 0xd9c4af495184f2 0x261e1b2898692bf 0x1a8a453c61f114d) (w 0x24241e246a3806e 0x24260498926878b 0x256a493c2e51315 0xd8c4f5495b8836)) (q (w 0xae006802a93d7 0x24a24f3c03913cd 0x10447d49298566 0x51e16e814691f7) (w 0x1782349c40d0d25 0x1252dc6730b26 0x1a6c002469f8d3e 0x1a6e35b8082800b))) (q (q (w 0x20a359c6b30105 0x1c041e640838d76 0x1ade38f852a879b 0x14aa35dc7210a55) (w 0x1cd4393452b8e46 0x1ace39a86b28e03 0x1bba356c7370d59 0x1cdc34a46ef8e6e)) (q (w 0x1bee39b86fa8d2b 0x1bd235bc7370d6d 0x1ccc36046f58e66 0x1b5639986d48d83) (w 0x1235dc7330d75 0x1c6c38c40058e5a 0x20e38d80828e33 0x1aa21e6c71b0799))))) (q (q (q (q (w 0x1bac35846a98dd6 0x1b2637586c88d63 0x1b62368c6eb0da1 0x1bac37446d98dd6) (w 0x1a7e375869e8dd3 0x621b5c36b0031 0xf4400c436586ca 0xda61b4801887a3)) (q (w 0x621adc35b0031 0xf6c00c436786ce 0x1bae3a8801887b7 0x6238dc8310031) (w 0x1f1c00c471f905a 0x1c8e42680188e43 0x62393c8410031 0x211400c472d8f52))) (q (q (w 0x1cd641c80188e67 0x6239bc8150031 0x1e2400c47518fc6 0x1ea642480188f13) (w 0xf8200cc83d0031 0x341f04015802a 0x5e00b83e0801b 0xe621f0c75507c1)) (q (w 0xd7c1cd439986be 0xe761af839c8737 0xe6a1ccc40f0731 0x103c1ce439b881e) (w 0x1c6e3af871a873b 0xe821d1c4170745 0x105c1d243a1882e 0x1d561368a5a874b)))) (q (q (q (w 0xd9a1adc75306b5 0xd43754367808a 0xf863af83e08dd7 0x261a3afc41712bd) (w 0x1d6438f47c78062 0x1c863a187208e3f 0x1c9a391c77b0e45 0x1cfc39647278ede)) (q (w 0x1cce3b987328e5b 0x23b239ac7670e69 0x1d3c39b473f8ec6 0x1d463a387508e6f) (w 0x1ea23b1c73b0f11 0x1dac00c47898eee 0x1ea63108a528033 0x1a4a3f1c08d1211))) (q (q (w 0x5439f469382b2 0x20b609b83da902b 0x15ae2b586050add 0x1bf2418c49f05a5) (w 0x192c25784b70c66 0x148c30148398ca2 0x20b641682d0907b 0x183c4d482010e45)) (q (w 0x2116297860a9083 0x11cc23a86290745 0x146c33a85129093 0x21943b48698909b) (w 0x186c14848ed9076 0x257e04382749213 0xe3a4c3c5ad0bd9 0x296e2a8854f07fe)))))) (q (q (q (q (q (w 0x297617182d70f45 0x297e0f381c50429 0x279c530c1eb042d 0x29961bb845094c7) (w 0x1a62533c1e713cd 0x1c5c2734a69845e 0x299e0f58a6694d7 0xddc02781cb004d)) (q (w 0x5c40a402780e2 0x5c00a872c902b 0x5c00a87fc94db 0x29c6533829094df) (w 0xc1430d827912a2 0x29d6304847094e7 0xa0a53bc39f0ace 0x33409d4a798386))) (q (q (w 0xe542394a7b82a6 0x16b44dc4a7d89be 0x2a063d4880694ff 0x1cda541c1eb0521) (w 0x2a1600b8015001a 0x932543c4330899 0x39405f4a8980de 0x149c0d94a8b8866)) (q (w 0x1444f341b38462 0x11ea546c113021a 0x345374a8f93da 0x2a4637a839a94df) (w 0x17343344a938d36 0x107428b4a958c2e 0x17142f24a9789be 0x2a6e13085de9533)))) (q (q (q (w 0x8142c981b50a9d 0x263c2b3826b0bc2 0x2a5254ec39f0a5a 0x543a84a9f8c7a) (w 0x2a863f48017001a 0x40a551c1850f69 0xa8c0ba8aa58182 0x164c2ef4aa7853e)) (q (w 0xa8c070810e9553 0x1512555c21703c6 0xbfc34d4aad839a 0x17142b34aaf85fa) (w 0xdc0874ab1872a 0x345364ab38072 0x2a1640d8a8494db 0x2ad60f180e1054d))) (q (q (w 0x26f255bc4ad0899 0x3440a4ab985ea 0x2aee2dc865a902b 0x2af61c285730a99) (w 0x179255fc3090cd5 0x1512560c5c90b46 0x199a2d1c5a30a42 0x7d2561c5cd0c2e)) (q (w 0xbb41a74ac58daa 0x2b2617a8a9e958f 0x3400b80150e41 0x2b362e285689597) (w 0x1bea565c7cd1595 0x168c2a48acf86f2 0x180c29f844e95a3 0x71c0e786950866))))) (q (q (q (q (w 0x168c56789b28a7f 0x1a5229fc53f159f 0xa04569c44f06fa 0x14fe29f860104fe) (w 0xc1c56ac5d10cd1 0x71410c4ad78c7a 0xd841b1860295b3 0x104c208866695b7)) (q (w 0x2b7e517818c95bb 0x2b860ac815b0cd5 0x113c571c3ed0701 0x1bb434a8433089a) (w 0x2afa572c6b30d6a 0x3ca55fc63d02c6 0x1afe21784330d7e 0x2b9e218848f0899))) (q (q (w 0x139c4e783ed11e1 0x432574c6fb0e2e 0xd0a575c18102c6 0x2afc0864aed8312) (w 0x1fba577c63d15c2 0xcf2578c7df0d12 0x3cc0874af385e2 0x1b0c1c080010096)) (q (w 0x2acc35986b90dda 0x18a42b98a9c8003 0xd841ae844e953b 0x148c218860295eb) (w 0x91257bcaf50a7e 0x70c11882c7027e 0xa741768a94827f 0x12c10a81e303ea)))) (q (q (q (w 0x2e4060813f0d2a 0xa0c0e1802f01be 0x2bd431e82850552 0x139a09fc13d15ae) (w 0x278c3358af995ce 0x4fa57dc63d060a 0x4fe57d8af105ba 0x2bf6012804b0431)) (q (w 0x9fc140844f0d2a 0x4fe57a813f0c02 0x12b4259858f0df5 0x49c2268603058e) (w 0x1bea57fcaf50866 0x113430184b30a52 0xe7c4fc452995ea 0x17142e688250a5a))) (q (q (w 0x18b44cc8667102e 0x10bc40f80f309ce 0x1f7c3078add0a52 0x12b457384989603) (w 0x1132581c4310252 0x10cc57f8b05828a 0x1bec2c782c695ff 0x180c2598141028a)) (q (w 0x43c079842f139e 0x2bfc58086950096 0x14fc4118aef15f6 0x2acc57a8add1606) (w 0x157a2c7c60f0c7a 0x17240fa866708be 0x1bec0008215021e 0x12cc01283770096)))))))) (q (q (q (q (q (q (q (w 0xa04226844f0d2a 0x17fc300827904fe 0x4fc581853f0b1e 0x1b2c35a8af5031a) (w 0x1c5c04186d70d66 0x2acc56b86b90d86 0x183c577863d15ba 0x39c31688828003)) (q (w 0x6ac0da86950546 0x2c0c294413f81c2 0x3cc34a87b5085e 0x4fc00c80b9019a) (w 0x1a241548283005e 0x140c239413f95ea 0x1204412839f077e 0x180c40f836d0a3e))) (q (q (w 0x10cc0738ae5089e 0x205c0708af50006 0x23c457b8ae28007 0xc0798695139e) (w 0x1ad457a813f0d1a 0x1ae436186b30dda 0xa0434a400395e2 0x12c539800304fe)) (q (w 0x4344d58113008e 0x197c56b86b50002 0x2bbc559863d15ba 0x1b4a000c60f15ea) (w 0x180c0fa85410d6e 0x6b421980e5089e 0x1c4c57d81f48007 0x72c34a413f8da6)))) (q (q (q (w 0x2bd431e8003027e 0x1a543694003835a 0x113c0fa8025027f 0xc30082790502) (w 0x8642c285cd035a 0x2acc2f682170bd6 0x43c03f8af515de 0x183c02881130146)) (q (w 0x2ba2000c0010007 0x2b5c2e486b50d72 0x856307863d15ba 0x23c422683ed0975) (w 0x1c3438b84e7085e 0x14a657386b30d72 0x14fe34e87110975 0x150622683ed089d))) (q (q (w 0x19a45768ae70429 0x2bd400082f50cd6 0x183c31e8ab315de 0x85614682168003) (w 0x17922c7c5410df5 0x7341084a738b4e 0x2ba62d685e495c7 0x10cc07982ef14e1)) (q (w 0x168a538c601085e 0xdac3054af7839a 0x108c2f64afb86d2 0x1acc32d87050b42) (w 0x2acc4d5834305e2 0x17ac120869295ff 0x12442eb82c70bca 0x1c3439784bb0796))))) (q (q (q (q (w 0xbc419d86b30106 0x1ae42e5869c8e1b 0x175a388c4bb0e22 0xb2412980830e5e) (w 0x179438883cb0922 0x614386865b0b42 0x1844226854115fe 0x2bd42fa85ef0be6)) (q (w 0x27c42f2470d9566 0x261a388c7111603 0x1c1437683810846 0x156412085e4960f) (w 0x7d41408603058e 0x271c10b81ad0d2a 0x1ad436b8b0700ae 0xbc419d86b30106))) (q (q (w 0x12444cf8afd05de 0x113422787110c82 0x2662163c18515ea 0x1ae458386c314e2) (w 0x124657e8ab30d66 0x1c0c16486c90259 0x16842f285cb04a6 0x114424882f10cb6)) (q (w 0x17e421884330e22 0x2bfc0c282c70c02 0xb1e3868ab315ea 0x12461f383e508a1) (w 0x196c2d0870d8bda 0x6041a142c7858e 0x104c2f5471185e6 0x1c441638a71881a)))) (q (q (q (w 0x23a64748828858f 0x2bfe34286891125 0xb1e57f82c711d1 0x23a4583c1890225) (w 0x4163805115fe 0x2b6c13c87e08003 0x2b6e17a899e858f 0x1a5c35a85cb0df9)) (q (w 0x3643b14b098d2a 0x7c10b4b0b819a 0x1a0c3ca401f8422 0x150429f4b0d8f3a) (w 0x2c3e573844d0a7f 0x842586cadb1619 0x2c4e0f18b118386 0x2c343c286890f29))) (q (q (w 0x1a0c40440018002 0x6b40fa4b0d9022 0x108c02b89c7042e 0x2abc35086d50e16) (w 0x2c1a0d6c2ff05f6 0x17340d64b0780a2 0xbf42f685e50922 0x2c560e189c6835b)) (q (w 0x6b258bc1851241 0x2c1c400874913e2 0x1bec31d866a835b 0x17242e886b50a52) (w 0x183c2f685e50922 0xd0c0c0818513e2 0x20043fd8749035a 0x6b63c18b0d160e)))))) (q (q (q (q (q (w 0x1ff2586c1610219 0xa0a58cc0cd01b2 0x71c2a24b1b8552 0x1fe43448808963b) (w 0xc2c35a41ad835a 0x40d64b1f861a 0x6b627685168003 0x26ac37d8b0315bd)) (q (w 0x179424884230b92 0x1ad457a863d0bda 0x2c8655986a10e16 0x139c2e4842f0b1d) (w 0x2b74335866915ce 0x2a5c335458f95ea 0x184c3374a978bda 0x2c9612b82109647))) (q (q (w 0x2c9e02881830225 0x21e2000c0010cb1 0x218440a4b298d06 0x20743448878902b) (w 0x2014594888115b6 0x234a000c0010cb2 0x543c44b2985b2 0x2cae4388017001a)) (q (w 0x95c4ebc9d70845 0x1a5a596c5e50bda 0x15640f486030502 0x1a6c39785d70c22) (w 0x2fa2acc2570106 0x1a5c08582810256 0x1acc17881e50686 0x17ac21187090e0a)))) (q (q (q (w 0x86402580510ab2 0xf2c1e389c70422 0xc7c150412b8c82 0xc7c14f41e58552) (w 0x38c08645598552 0x1fd431281e4965f 0x38407580e91112 0x2cc6181829283cb)) (q (w 0x2bba599c6871121 0x2ccc44f8aef8c1e 0x258c2d185d6966b 0x2cde2d681cd0bca) (w 0x91c12581cb00e9 0x2ce61e485a7046a 0x85a386c5b30e19 0x15c4cc8ab5956a))) (q (q (w 0x4ac22781cb0702 0xbb438687030862 0x2cdc37686a1133e 0x2ce456d80830e5e) (w 0x2bcc38886b30d56 0xb5c59483450312 0x4ae17787f50c4e 0x1dd419c899f0d16)) (q (w 0x2cde3cd886f108e 0x152402883791659 0x7344e382110432 0x172c2f24b398b5a) (w 0x2cce59988269677 0x2b7c57e89ab0701 0x1c0c2188b03089e 0x1a8459086ed0b4e))))) (q (q (q (q (w 0x18f456b80030d66 0x1c34599889f0c1e 0x1dd4423886f1672 0x203c59b8827166a) (w 0x2c86000879b10fe 0x19aa59ac1f5042d 0x29544444b378a52 0x15043814b3d8b8a)) (q (w 0x2cfe2fc863f0c82 0x211c3ba812b133d 0x1e6c407889f10de 0x2b5c17a8b368257) (w 0x2c1c095860f0c7a 0x2ca4388886f0eea 0x1d2095c79b101e 0x14c42a943f387e6))) (q (q (w 0x2cde27885168e23 0x1a6a5a0cab50221 0x4ac43f4b438312 0xaa41a9412b8002) (w 0x18545a3c7f5168b 0x2d2630a87f5063e 0x2ce643787751671 0x169c22784310df5)) (q (w 0x108c02585ed0702 0x2d2e38689ab0226 0x146c1d384f10915 0x17b420e84230a2e) (w 0x2b7c58186fb0b4e 0x1bc43828b3f1696 0x1a6c35a86b30d42 0xc045a3470d8e1a)))) (q (q (q (w 0xc7c5a2430185da 0x2224278867e967f 0x25c1aa80ed04c2 0x144514892d021e) (w 0x28a63bb88710132 0x28a438683011505 0x21fc59f87f504f2 0x1e6c43788470eea)) (q (w 0x21fc59c8891104e 0x209c44f8b490f36 0x56413c82928603 0x79459f810d0fea) (w 0x209c44f8b490602 0xc145a341e58f36 0x18f4413858f05da 0xc35c87170d6a))) (q (q (w 0x21bc3ba860f15ae 0x2224240885a8007 0x137c27280570a2a 0x2b8433588910222) (w 0x18f40018309157e 0x1e6c43f81e50c1e 0xa4453382928007 0x7140f3821083cb)) (q (w 0x163e02589a08603 0xa386c3010d2e 0x2c84000880f0256 0xe2e3855e8003) (w 0x4ae3ed86830fa5 0x2ae43358aed0a51 0x18f456b82f515de 0x1d043e5812b0c1e))))))) (q (q (q (q (q (q (w 0x2512095c77f0fb2 0x14c08949458c52 0x1f0c34487d29343 0x4ae3e787d90256) (w 0x4ae09586590fb1 0x1452514c43f0c15 0x4ac3e04a838902 0x2bd4470412b8002)) (q (w 0x16c43254ab99566 0x2c862b9854e95df 0x148c58e4b398a5a 0x2d163828422963b) (w 0xe024c4c9890e89 0x271c211438195fa 0x28c2f64afd8bda 0x2d2602b8422968f))) (q (q (w 0x2d2e25885af0c91 0x1ed406680d90031 0x2d3e0ae82c4969b 0x18dc5a8c2df15dd) (w 0x12e637f84b896a7 0xec237fc5c90cd1 0x2d4c0954b5580ae 0x2d660c4834496af)) (q (w 0x2d6e3b4883b11c1 0x2d763bc884b11c1 0x19a25afc5370b3d 0x73c4d94b61860a) (w 0xb943fc4b6386fa 0x60412c88e096cb 0xcf431986350962 0x2d643258651068a)))) (q (q (q (w 0x1d242f28b6516cf 0x1fe43c188010ff6 0x14d4100856896cb 0x2d940954b698c56) (w 0x4aa5b2cb57100a 0xcf25b5c7f905ca 0x16c40954b6d85fa 0x14457e4b6596ca)) (q (w 0x2b4410c870715fb 0x1fec25584b1039a 0x27a43244ad19002 0xa0a568cad116df) (w 0xa1415481f51622 0x10cc13e86029623 0x2c443ee870d16e3 0x1aee3fd87490d76))) (q (q (w 0x1aec0e28afd15b1 0x1bf437d86d90e0e 0x17242e685d10e06 0x1a1c408860f0bca) (w 0x191425584b11012 0x2dbc56888010ff6 0x204434388088d77 0x1aee2d886bb12ba)) (q (w 0x2b84568c0e90219 0x2c7c56a88e095fb 0x1aec5b24ad58df6 0x2d5c3c188050256) (w 0x2a0e2788a828d77 0x2c4631b82df0c95 0x292630084331491 0x2dce39e87a711c1))))) (q (q (q (q (w 0x2dd637e85230d2d 0x2dde10881e3053d 0x2cc25bcc5fd0ac5 0x2672598c27901d2) (w 0x14842a1499d84f2 0x2df60ab810e96f7 0x231631b82e11189 0xa0614084330c05)) (q (w 0x1cfa41ec27f1079 0x44a5bfc0d9019a 0x2daa5c0c051168e 0x2a043ee4b6b96ae) (w 0x2a0626f8b3f09e2 0xaa43ee8b81163d 0x27f437d82ed06a6 0x2a04408860f0b92))) (q (q (w 0x1074404851709be 0x19242f685e50956 0x1fec3a48b4b0b62 0x2e063c188051002) (w 0x2e042fc86450899 0x201435d812b16d6 0x2d9c2f2464596ae 0x2dae128824a96cf)) (q (w 0x2a0428b841d0bd9 0x16c44ae88111012 0x4ac3228b65100a 0x19165ab87830d76) (w 0x1aee3dc80cd0e65 0x2812540c86516b5 0xeec28a4b57896a 0xc144c64b5b8a2e)))) (q (q (q (w 0xbb454b4b6584f2 0x1a1c59b4a9786a6 0x16262c48602966f 0x2e0607e8441122d) (w 0x2e0e3d080d90ea1 0x1aee3dc80d90d75 0x161c09686c90e05 0xb1405d82c3058a)) (q (w 0x161e2fe844a8177 0x9ac10246c98a86 0x2e1e2db8aac970b 0x18642308ab10ccd) (w 0x2e262e2855e9563 0xa5a2edc5db0cf5 0x9f434a4b8b81da 0x7344c14b8d84f6))) (q (q (w 0x3ac0738698971f 0x2e4e11d81c09723 0x2e5621a8437116d 0x25b25cbc2ad0545) (w 0x286414f82a10406 0x17ec334496d8562 0x2e6e02581129733 0x37a5cec36d077d)) (q (w 0x6ec11e4b9f805e 0x2e8e09982d09743 0xe625d0c2631741 0x158c5d2c6950de6) (w 0x2e9e2f9842f0866 0x2ea6134826b0cf5 0x2eae3ee86370fe9 0x2eb607084df1091)))))) (q (q (q (q (q (w 0x19e25d7c52d0ad9 0xaac4f24b899712 0x2ece13685de9763 0x6645dac27106b1) (w 0x18042f981e4976f 0x2eee299860a9773 0x2e725dec5fd0abd 0x23825cec547008e)) (q (w 0x10e422d4bbf8c76 0x85c02381209783 0x2f1617e83429787 0x2efa5e3c42f08c1) (w 0x1aac03a4bbf8c72 0x5e452146ab8d66 0x157a27cc47309f2 0x4025e4ca950bee))) (q (q (w 0x11dc23881770182 0x18ac10082a69797 0x2f3e172833c979b 0x150a1a0c17b0681) (w 0x17dc3244bd186da 0x85c56c8ac497a7 0x185c2e689dc958b 0x2f5617e8a9493bb)) (q (w 0x89a5ebc1e30ac9 0x23825ecc029005e 0x192a5edc5d10b92 0x23825eec5a50c66) (w 0x199a5efc2fd05fe 0x186627086190b9a 0xcf412a818112ed 0x2f8610b8b59068a)))) (q (q (q (w 0x150a5f1c16b0541 0x137c5c44be58bee 0x2f9e31a864c9713 0x23825f4cb8d0529) (w 0x8540884beb8842 0x3b41cb8a06842b 0x18042324bed8c3e 0x2fc65c686b497df)) (q (w 0xa52225c42d0895 0x3b41cb84650c02 0x83c087461f8c3e 0x7ac0f3869897e7) (w 0x2fd638984e88d33 0x2c625fbc39708cd 0x192a58cc28303a6 0x2f8c4b24be597ca))) (q (q (w 0xc7c313835306a2 0x2fe605085ec97c7 0x14b44c78b8514a9 0x63e0c7809697f7) (w 0x63a5fec98f100d 0x1b5434d418f8332 0x246615989188333 0x2ffe2ee83210cf5)) (q (w 0x300634886ed06fd 0x2f9a4b6c62b12d9 0x188c5ff4be7895e 0x25c07b82a497ff) (w 0xaec138826f1432 0x300e2e68560854b 0x15125bac52116e9 0x17f42a14c058bfe))))) (q (q (q (q (w 0x16a43254c07889e 0x2fcc14a4c098c66 0x11c4241810097e7 0x1cd4278862508f6) (w 0x5400b836906ce 0x189445c4c0b87c2 0xf6c39a83670082 0x30360eb82829173)) (q (w 0x19e24e4c4071391 0x303e20c841b0c4a 0xcda608c6251451 0x702609c093012a) (w 0x15ba60ac26504d2 0x15be3148577073e 0x19aa0b4c16912e5 0x29b24b9c60f05f6))) (q (q (w 0xd9c2b64a6d8f5e 0x305e29681dd03aa 0x306611280ad044d 0x48260dc4b5139d) (w 0x80415140298052 0x307e276867c983b 0x30862b483b70ae1 0x8aa081c16f0205)) (q (w 0x106433c416f80c6 0x16ac4b14c238836 0x309e1898350984b 0xd92614c2650479) (w 0x1a8a615c45b019e 0xb9448a4c2d8142 0xa0c0e98b82985f 0x1eda618c7a1019a)))) (q (q (q (w 0x30b2619c727019a 0xf7c26d4c2d8042 0x74c0ec8722986b 0x29544688470986f) (w 0x31c08148d1873e 0x40e2d8895c818f 0xf0261cc1ff0545 0x11921e0c05d0712)) (q (w 0xcbc14f4b7996f2 0x10c1514c3b83fa 0x7641b44c3d8082 0x11143054c3f83a6) (w 0x30d61ea8c349883 0x310e2e382350b21 0x30ce3db80d91865 0xe3a622c0e1140d))) (q (q (w 0x3f423d4c478062 0x4c4f24c498882 0x14d40fd856893cb 0xd4c137818e9897) (w 0xc9414f418f86a2 0x1a41134c4d83fa 0x1141d040699832 0x237661e88dc8743)) (q (w 0x14742fe88bd0aa1 0x313e2d586489833 0x16e432b4c518c62 0x2ebe2ba8bae98a7) (w 0x11d24bac57912e9 0x31a1dbc47b076e 0xc4c14f44758c5a 0x5be138816e98ab))))))))) (q (q (q (q (q (q (q (q (w 0x315e0ff862b175d 0x17a25decbbd08c9 0xe5c5de4c598146 0x20b461482d2977b) (w 0x4dc009800907be 0x4de0db823c8013 0xefa416c31505a6 0x1c8a235c46f08d6)) (q (w 0x11be43a8017002a 0x187a614c1070241 0x2bc033461f83de 0x13ee24d84fa815f) (w 0x2fc6028804b17e1 0x1bdc38183990005 0x316e0dd82068007 0x10c4219869f0005))) (q (q (w 0x21d4006846e8007 0xe8e02283a288df 0x1d7a1d2c0450749 0x200c537475f808a) (w 0x23a657f88e894df 0x2dfa585c0d11615 0x18b46244b7f81b6 0x270631689c09893)) (q (w 0x26fa3f1c0870fc5 0x14b455e48419082 0x30ee3138c3a957b 0x2a2a1e0c5790781) (w 0x9fc0d94a8b84fa 0x2fee2b98bfa8367 0x305a4f2c01113c9 0x25d40154c178aea)))) (q (q (q (w 0x240e61e89028057 0x2d723d6c7ad16e5 0xe435f497590e6 0x2d761b08b948d7f) (w 0x18625b9c0131761 0xd7460046198c76 0x2c0e3208b02972b 0x2e42519c4111465)) (q (w 0x18845c54b918072 0x2ec61b08bb89717 0x229234cc03b0d31 0x104c5ed48a58c42) (w 0x2f6e01b8bf09773 0x2c22524c5f91491 0x17f45d34b098826 0x2c3e2088b0e974f))) (q (q (w 0x14a2468c62911a1 0x29c459645298822 0x2b5656e8ad4965b 0x9da56ecaf515c9) (w 0x170a139c2730112 0x15aa13bc5bd07aa 0x15aa2dec4170836 0x2e4a2e1c043008a)) (q (w 0x3c0044ae58a6e 0x1afe1b086be8013 0x23ba5b9c01116e5 0x10c452448ef839a) (w 0x2e4e1b08ba69493 0x2cb2587caf5161d 0x186c56a4b2d8076 0x2e9e09a84a695ab))))) (q (q (q (q (w 0xa9a566c1e31599 0x137c52c4bf19752 0x28be517818a9803 0x44262ec2b10541) (w 0xbec3f84c5f80ae 0x1b0c0794c619132 0x4d416846c38d72 0x319609a815298c7)) (q (w 0x702633c375180d 0x87629881d5043a 0x244a634c37511dd 0x2bc43fa8bab05be) (w 0x26ca635c7dd0672 0x10b42264c6d86fa 0x31c6268865898df 0x193a0d6c1ad14f5))) (q (q (w 0x2eac16f81ad0952 0x28b43f78c710fea 0x9d404380b5014e 0x16b41ac835304be) (w 0x30343f88c6b0fba 0x4f40668c311706 0x29c0ce87ee814f 0x17144df8668814f)) (q (w 0x2a543f9839f0ae2 0x17dc55641ad8fee 0x182c0d684448c9f 0x29ee18c82ce835b) (w 0x26cc1bc8a330cd5 0x17242e886290fda 0x1f8454a86690fe6 0x19625d5c60d0e8a)))) (q (q (q (w 0x29fc3f24af195e2 0x1fdc2238bab035a 0x26457887f50c62 0xbb4483897d026a) (w 0x1d1c3f482cf05a6 0x29ec3fb89e10672 0x6e40da87f1014e 0x70c5c181b7181a)) (q (w 0x29e09e80cd0506 0x29e05380db0fd5 0x2a820d6c34d0c89 0xd3655d865b0b76) (w 0x154c2a78579071d 0x24224f0c6090876 0x100c32c4909860a 0x16ac2a44af18cae))) (q (q (w 0x317e0768c5e9757 0x108a5a2c6f91689 0x17c41484c6b8e0e 0x10bc4544c738bfe) (w 0x31d60f585d69153 0x8045e68115053d 0x17d414741158c56 0xdf45d5428f852e)) (q (w 0x42c10b4297839e 0x1f6c46a87d69757 0x2edc483818e98ef 0x31e615a88f8831f) (w 0x206a63dc6851845 0x1a1433f4c7d98f2 0x145a640c31918ff 0x320e344819d09a2)))))) (q (q (q (q (q (w 0x321626c84c7002d 0x308a547c629151d 0x39414a4c878c46 0x106c51a4c8984fa) (w 0x37438d4a358832 0x32360ce85169917 0x29643f44c8f94da 0x324e32f83349923)) (q (w 0x1a0264ac6271845 0xc7c33f4c9785da 0x29bc52c88749933 0xf3c20d86370c62) (w 0x326e1eb83d90832 0x11e264ec02f0e35 0x106c64c44798346 0x9e44014c998832))) (q (q (w 0x28563f48a35142a 0xf3c25a8c8f10cd 0xf5c1ec84150832 0x317c3c74c8f8952) (w 0x11f4243817b10c6 0x105420c85110a2e 0x32543f44c5f8996 0x327e307861510ea)) (q (w 0x2a3a5cfcb9f1635 0xa4c43681e301c2 0x106420d898d0522 0x2f6c0874ca1882e) (w 0x242613c89089947 0xad406788f91915 0x32960f7828e9917 0x15c2653c2ed0679)))) (q (q (q (w 0x7bc436862914ea 0x11cc070828f03c6 0x105c20c841b0906 0x32a6624886294eb) (w 0xb3a655c04f0431 0x25f41684cad847a 0x18b44d74caf8126 0x32c60688a6c935f)) (q (w 0xf5c1ec83cf05c6 0x106c64b4cb39036 0xba45024c978832 0x32844f18862996b) (w 0x8160dd8204996f 0x7d265cc6a700b1 0x17e45614cbb963a 0x132c4e78860997b))) (q (q (w 0x189443186590952 0x21c443386831846 0x1e3c53a88629847 0x13445368185139e) (w 0xf5c1ec83cf0952 0x32fe58a828294eb 0x2e8c01781b70e35 0x61453682cf0506)) (q (w 0xf3c3c782bd0c8a 0xce410683d707b2 0x152c2c04cc182f6 0x8440f185bd0cb6) (w 0xa0a2a5c20d0386 0x3304244854b023e 0x10642238a750a26 0x22bc4368285082a))))) (q (q (q (q (w 0x29d617d834302f6 0x121415e854b0505 0x21842658513090e 0xd0c436817b14ea) (w 0x83420a8419115e 0x219c17d82850672 0xa146118875066a 0xce443880950126)) (q (w 0x106420d8a508a97 0x29464cf8802915f 0xcf208cc119077d 0x19ba53ac3391966) (w 0x2c742e88b910a52 0x20bc3ad840b0bca 0x21d44f88b630c1e 0x60420d841914b2))) (q (q (w 0x61453684d10312 0x294453a878f0686 0x219c1e783d707b2 0x19be438854b0fd2) (w 0x21b4315852d13f1 0x196c2d085e50b9a 0x111c245866f10d2 0x106c52c8875082e)) (q (w 0x61453684d10a26 0x219c1e783d707b2 0x29d43c7834302f6 0x152c3f4887114a2) (w 0x19be22e8419082a 0x17342e8819903e9 0x179410b8ad90333 0x196c42785a100ae)))) (q (q (q (w 0x27e63ad840b090a 0x6663ad840b0331 0x18e431d83e911bd 0x17942f5866d11bf) (w 0x85c56c81990cd2 0x218c240884f00ae 0x144c4fc88610cde 0x6240c28a6d09a2)) (q (w 0x1e3c1a1817b0302 0x296443a860f14ea 0x10641e7841b14a2 0x102c1eb83d9082a) (w 0x152c3f48867105e 0x4c11e419990e2 0x6ec2b8466f8272 0x8f420b841b037e))) (q (q (w 0x17942e6886d0c56 0x2541ec865b0b42 0xbd453782cf195e 0x66417688af10ea) (w 0xf641e7854b0fd2 0x219a0ccc87107ae 0x273c430854b8996 0x11d414e49f98952)) (q (w 0x320c4334475853e 0x66440d84150832 0x273c6544a5190e2 0x12a4265886101be) (w 0x294443386890cb2 0x10640848b1b005e 0x21c40cc881b082e 0x29d625489ce94a3))))))) (q (q (q (q (q (q (w 0x120c28b886110c6 0x1a2423c81a3090e 0x206c43884150832 0x16fc32d4c238332) (w 0x1c6c26d81d71907 0x2c6c065802f01ae 0xf641e7813d1846 0x21c40cc881b07ae)) (q (w 0x1e3c6588a510f1e 0xf5c1ec83cf14a2 0x121462f884e94a3 0x105420c84cb0a22) (w 0x206c3448a510fd2 0x1e3a611c8710332 0x304c65b8353056e 0x185415f8279060a))) (q (q (w 0x206c52887e90d12 0x304e32f88710332 0x32bc30082ed1941 0x18544e7844d10c6) (w 0x19642548a510fd2 0x206c3448c2310c2 0x2852611c8710332 0x32dc3c74a15990e)) (q (w 0x9e460983050346 0x285443a8c231006 0x1fa430a820d0d12 0x21c40cc881b14a2) (w 0xc1463f88748333 0x285620c841b05da 0x105c20c841b151d 0x2a3e41682d094a3)))) (q (q (q (w 0x219a609c34b0505 0x2f6c10b41998332 0x219c4be85169847 0x105420c834b0692) (w 0x2e1c43443498126 0x30c017871b03ae 0x32dc2ff83490506 0xc644df87e90332)) (q (w 0xd263c782ed0626 0xd2440d8bcf0331 0x18d425c434985da 0x19443258b6707d6) (w 0xb945ee824b0bda 0x24c09c813d0b62 0x20bc3ad840b07ae 0xfae40d822d0332))) (q (q (w 0xfaa5b3c2e711a5 0x206c5b38a6d1746 0x6641eb83d9079e 0xf6409b43eb859e) (w 0x124445b4137812a 0x1a1c43a85c90b1e 0x12ac3f488671516 0x17942f68b6f0552)) (q (w 0x9d42d88355069e 0x3640a6871b0356 0x22c5d180db10c2 0x20bc3ad840b012a) (w 0xfac0918199041a 0x53625a8b6e8117 0xf64167808b0cdd 0x22e1eb80950126))))) (q (q (q (q (w 0x22a1f5c0c30271 0xa52045c78f0692 0x2d4c0cc43498d32 0x344045866f9006) (w 0x185464888748117 0x317e20c841b0c1e 0xf5c049808b07d5 0x16bc25b86508117)) (q (w 0x260416f880287d7 0x2bba63fc08b0332 0x32460cc8c879936 0xb946484c7f98fe) (w 0x31fe0cc8c7f1036 0x21846478c1305a1 0xba4536864901b6 0x21d431885b10c96))) (q (q (w 0x664337808b11ee 0x304e1e783d707b2 0x304c09b882d0599 0x22e04583d90cde) (w 0xf9c051863511c1 0x2f7432582f705f2 0x2f3c32885ed068a 0x1d6c20585b105ca)) (q (w 0x66463f87e9105e 0x1942045c08b1036 0x15d42de41378b5e 0xb361cb84608333) (w 0x18c443a8c970679 0x18dc48945af95de 0x22e04587cc8b7b 0x2faa2d7c2e50b5d)))) (q (q (q (w 0x17b4453815907ce 0x18d45e783450ca2 0x21b442785f70c66 0x153c2ba85790c96) (w 0x1fa40ed85c10b62 0x102c1ec83cf190e 0x190c045882f0eb6 0x16be17285af0c0a)) (q (w 0xbe44708b470689 0xcf432883ed05ee 0x17dc31986350a86 0x20bc3ad840b0c96) (w 0x1fa42d788690b56 0x1922205c2e5190e 0x273404545af8b62 0x1d6e205881b0cdf))) (q (q (w 0x28ea3e6c4b51969 0x23e438d482f8b62 0x1ebc427c0cd01b2 0x322c3248861096a) (w 0x22c15a85ab0c62 0x1d6c434840b1036 0x219c3438c8c8eb7 0x206c20a84190952)) (q (w 0x16bc3ad88750816 0x105631b88c50f5e 0x200c51a868710cd 0x21d4205881b082a) (w 0x303c43144158eb6 0x106c33f82ed13c6 0x32643f482790832 0x102c40d8a351006)))))) (q (q (q (q (q (w 0x11e22d7c75b10ea 0x1a1c2d7878f090e 0x1d6c43a840b1036 0x102e433841510c2) (w 0xa7a20ac9d10115 0x21a223cc08b055e 0x11e40f18a570cde 0xabc20a886d0b9a)) (q (w 0x11e645788750116 0x21c413c8a150521 0x2e8416745af8816 0x1fa41ec85af1006) (w 0x1c6a2d7c47903c6 0x22c63c80cb01a6 0x1a0454f88748cdf 0x218c0708a5110da))) (q (q (w 0x19bc3c789e30526 0x106420d8279142a 0x11e43f4840b10e2 0x1a7c37b44798b5e) (w 0xb3c63e823c8b5f 0x22c19c809507b2 0xa7223cc4791006 0x16fa3adc1e301c2)) (q (w 0x22c1ec83cf139a 0x22be0e189b490c3 0xad44e6828310d2 0x11e4045862910da) (w 0x21844fc865a88f3 0x218c430c40b10e2 0x19bc3c7447988f2 0x312464e8b1a8cdf)))) (q (q (q (w 0x22c63c84170832 0x20b4061871a882f 0x105c19b828303b2 0x24c1ec82b518f2) (w 0x2184431808b012a 0x19ba20bc4790cbe 0x189413c886313c6 0xc7c63d88030fd2)) (q (w 0xbb420b88751902 0x21c420c841b08f2 0x2842f544178816 0x106e2e485908833) (w 0x21c223cc62d134d 0x219a2a5c40b0a96 0xcf417187af09a2 0x102c4388caf05da))) (q (q (w 0xbbc19e45919036 0x21b431584148cdf 0x24c32f8ac90666 0xcce401881b012a) (w 0x3254341884f09b5 0x1fa4155833310ea 0x164440182d70cde 0x22c1eb83cf0a96)) (q (w 0x102c43884171036 0x1056341886687af 0xafc1998875192a 0x22c155840b10e2) (w 0xa0c0ed85be8667 0xf641e782ab0cb6 0x152e20588710116 0x21b2045c1990115))))) (q (q (q (q (w 0xb3c5d0808b11aa 0x24c1ec865f066a 0x105443a408b812a 0xf3c1ec85bf0116) (w 0x22e2d0840b10e2 0x1962049c0210d45 0x102c438865b0116 0x272c401408b8a96)) (q (w 0xf5c2a587e90116 0xcca045c4171036 0x200c43a87e90d0a 0x317c64f860f0c2a) (w 0x22e045840b10e2 0x135c26184d314d9 0x13542628b2a812b 0xf7c261887f0f76))) (q (q (w 0x19e05580668333 0x1304199c43f174d 0xf5e23f88a2879f 0x14b460b802b00d1) (w 0xf66018845a8057 0x22ca015c5750055 0x22c04b440b8116 0x10560458906812f)) (q (w 0x22fa0b6c08b02d9 0x22c46144178116 0x1356045897e898b 0x24a226bc08b1205) (w 0x22c510454b8116 0x1c6e04588fa8b23 0x24ea3c7c08b1259 0x22c50847af8116)))) (q (q (q (w 0x200e04589048fd3 0x5a40dc08b1431 0x22c00a40178116 0x36045800c802b) (w 0x13e2416c08b12d9 0x22c60544f98116 0xa9604582a4909f 0x284a0b4c08b02d1)) (q (w 0x22c0c748618116 0x22e0458c84831f 0xb421ebc43907ad 0xbb414e4863818e) (w 0x224c26887bc90cf 0x21e426887b090d3 0x104021829c90db 0x21d65f1890a90e3))) (q (q (w 0x11de020804508ed 0x2372459c0170e3d 0x11c1df48bf8402 0x23ee298860a9187) (w 0x242a481c68511b5 0x16ec32a49058bb2 0x5c0068732920f 0x5c1b2490b802a)) (q (w 0xe2c494c3e1002a 0x5c00c492d871a 0x182a49dc015001a 0x5c39a496d8872) (w 0x241a4bfc00d002a 0x11043054907899a 0x27e619482a6934f 0x182a269c4d31275)))))))) (q (q (q (q (q (q (q (w 0x184c4434a118a5a 0x16e42a94a138c22 0x28660708a7c942b 0x15a2510c68510e9) (w 0x19e23afc5710ebe 0xacc61c4a358d06 0x13de27b868094a3 0x249252bc061012d)) (q (w 0x1fa42a5492583f2 0x8042b6454b987a 0x283e2628a0e94fb 0x1c9a427c00d109d) (w 0x2b260068015002e 0x1d8a5f1c2f70679 0xe142a84beb802a 0xa960ff82a4870b))) (q (q (w 0x291a48ec0f71239 0x5c5f54a478952 0xc42a84beb801a 0x9b450787e89817) (w 0x1143418a35126e 0x13c407d848308e6 0x33c06e8afa941f 0x22fe00988be981f)) (q (w 0x2ea53ec53514f9 0x70c10c40bb969e 0x80c19282a6969f 0x18ac60e43258c56) (w 0xf450387649827 0x103c5494c1d8072 0x5fc0c3869a881f 0x317e4cf88109527)))) (q (q (q (w 0x2c8a63dcadb1011 0x34c57d4c7d81c2 0x31fe1568c3d0196 0x1cda5abc2e716ad) (w 0x81a640c0cb01a6 0x321615382cf04c6 0x321e15381bb059d 0x196252bc03f14ad)) (q (w 0x8ec0458c8b8d1a 0xf42334c8d859e 0xe5c3d544678072 0x32166438c84991f) (w 0x316a648c09f145d 0x6d41414c5b84c6 0xa841348207192b 0x222264bc0fb172e))) (q (q (w 0x3443dd4c9985ca 0xbb464a829c9937 0x45c00c82e3067a 0x3443da80cb01a6) (w 0x3443da4c95855a 0x77c0eb8018993b 0x325664a8820993f 0x19862fb86610ac1)) (q (w 0x23e406580d30e69 0x1cfa654c2b31943 0x1cda657c1d303b2 0x62658c1d303b2) (w 0x76400c4cb381a6 0x32c1418cb583a6 0x1c8a660c2b3196f 0x2543d84cc381a6))))) (q (q (q (q (w 0x325e3168c96812b 0xd12662c51f170d 0x220a663cb6d1526 0x224264bc555192e) (w 0x273c25484b51916 0x35c3da8879192e 0xd9a64bc2ad01a2 0x18ac07d84f91826)) (q (w 0x1296252844489f3 0x6dc27c860b05a6 0xa0c009800b0a6a 0x31ec156862b18fe) (w 0x325c447882101ae 0x305c48c44f9992a 0x24660ff862b0aea 0x13e260bccbd08c5))) (q (q (w 0x17dc56144f99982 0x17345744c7b8ac2 0xe24021836498ff 0xf1415988e5124a) (w 0x1cca1c4c0cb0786 0x13e4449492591f2 0xbec17a87dc89f3 0x77c0eb8720992b)) (q (w 0x151e1be8546992f 0x15aa65ecb8d0521 0x2022660c5c503c6 0x28c5174cc9933e) (w 0x159c0da8b84945f 0xfbc2a44b858ada 0x18c45a58bb887df 0x16be2d7839a9997)))) (q (q (q (w 0xa3a666c2e50fe9 0xd0a667c0390076 0xbec5e74cd185f6 0x3356171833e99a7) (w 0x1ed466bc2e30679 0x13e43f782fb01a2 0x130c26944f99042 0x336617d8cd689a7)) (q (w 0x1cca66dc2570521 0x16266ec1d703be 0x73c2a34cdf803e 0xf1401983c28a8f) (w 0xf1604380788067 0x1d42670cb990521 0x5c409c4ce3836e 0x19ac31d8bb899cb))) (q (q (w 0x2efc3344ce78cda 0x173463d4ce99772 0x33ae34688da98f7 0x33961678ce505a5) (w 0x19b25d6cbad0cd5 0xa0a208c4130822 0x23e4068872d03b2 0x33be15c8ced8196)) (q (w 0x154219fc2fb067d 0x95c5df4cf18aea 0x32ce0658cb299e7 0x32da50ac52f1429) (w 0x17345e44cb78572 0x33d602a86989793 0x224a67bc0cb1985 0x23e467b4cf989f2)))))) (q (q (q (q (q (w 0x30346614cfb8572 0x2dde1768b769987 0x2c3a1f7c3ed07dd 0x16a67ec5f90c72) (w 0x180a67fc6950d4a 0x289426d4d01885e 0x31962638c649a07 0x340e32c8af11a05)) (q (w 0x2a02682c6f106fd 0x1aa43854d078956 0x34262dd865a8d53 0x2bc424f8a3917d5) (w 0x1e0c16886570cb2 0x1e52685c2ed05ea 0x23e45854d0d99f2 0xcce26383329a1f))) (q (q (w 0x1aaa688c0a10225 0xaac58c401d803a 0x344e5c681e49633 0xd6a68ac59d1741) (w 0x345e3d380cd01b2 0x51e0a3806f0295 0x27a268ccb250a51 0x17e431c863b0a7e)) (q (w 0x19a268dc66b0a7f 0x60468d8cfd1a32 0x190c3e983430312 0x34663b4883b10ca) (w 0x347615588f91699 0x20243da8c8d1699 0x347468c8adb05da 0x334666887ee991b)))) (q (q (q (w 0xa442a08cf30cd9 0x33ce2fd85f919fa 0x17541488601161d 0x19a4335852904ae) (w 0x6240c085d599e6 0x1fbc17d8cd199a2 0x20ec4328643191a 0x343458b8d0d0ed2)) (q (w 0x7940f58bda991b 0x3422679c2110432 0x18b44434d0989b2 0x1e22686c2a70c56) (w 0xe43614d1981b2 0x1fd415587d88073 0x346668c87ba8d87 0x347e3dd80cd11f2))) (q (q (w 0x322c0a88a1b0115 0x348e37883809a43 0x2d645ee84b11a0d 0xbfc17e893d140a) (w 0x33e43ca8d079122 0x349632f8339191a 0x12a45838a8711d9 0x341c0e581c51916)) (q (w 0xbfc17e8cf90f2a 0x322e692865f0672 0x19a24a0c1d71281 0x286a566c909159a) (w 0x34845a64d0782a2 0x335c44888090f6a 0xce432f8bcf133e 0x62435a4c8b9916))))) (q (q (q (q (w 0x34960c485289a43 0x32325abcb571a39 0xaac5ab889114f2 0x197c19c82fb0fde) (w 0x2f3c5abcc8b0fa6 0x1ed45518cd49a3b 0xaac66887ee99ab 0x20ec3b488650506)) (q (w 0x322c3e98cd5027a 0x34744488c8d0386 0x197c67c879516ae 0x18ac4e84b578672) (w 0x322e28f8aac93a3 0x1cb2646c1db192d 0x26d264bc79f03b2 0x6dc3b14cd1839a))) (q (q (w 0xb4401782cf0186 0xf7c51b4cd58f06 0x108429288e0946f 0x17ac2f2855f07d2) (w 0x34761cb85cd0c32 0xb32693c4ab0c99 0xd8c2af4d29885e 0x2f5468e4d2b86be)) (q (w 0x40a696cd2909ca 0x74c3c4410385ca 0xa0c0658c8c9a5f 0x1942bc83889a63) (w 0x73412343898912 0x144c25f8c409a67 0x34de20e83be9a6b 0xe4a53bc62914ed)))) (q (q (q (w 0xec10b491b9236 0x15c4eb4d39806e 0x8640f689d780a2 0x318c5954d3b8422) (w 0x34fe02b82169a7b 0x350601b849113ad 0x350e1ae83630a85 0x6c616181b103e5)) (q (w 0x34663dd80cd1a31 0x2d0a59acad91669 0xb8c5364b438302 0x196457885b9097e) (w 0x344594d458cae 0x31c46a248b3802a 0xb4c0618ce49a8b 0x108a6a3c5bf0b2e))) (q (q (w 0x34826a4c0590d52 0x165429c4d218302 0x264631689909a97 0x353625885b50c91) (w 0x137c44484830a31 0x2efc4708ac309c2 0x5fc0c3817b16da 0x1eec49085a705c6)) (q (w 0x179420e83e901a2 0x21bc3cd85cd0bd6 0x2d5c0818775108e 0x2db632f83390d16) (w 0x353e5ac88d30a51 0x275c6a7833b0225 0x2a545618bd505fe 0x17342f285eb07d2))))))) (q (q (q (q (q (q (w 0xbfc1218d3a97ab 0x7b469083450686 0x18e431d85610df6 0x17941f48bd50bee) (w 0x211c43785cd0bd6 0x2db408187d90eea 0xa0c0e18b7696db 0x32426a7c62b055a)) (q (w 0x353c3fa4c91806e 0x28726a7c89b05f6 0x16b43274d518952 0x326e1718c9a8c9f) (w 0x2db43cd8d4f067a 0x85a6a7c1030fb2 0x2c742f681f51a82 0x281c59e4d538b5a))) (q (q (w 0x216c20785eb0ae6 0x2cd402b8d410216 0x1b546a988970a5a 0x1dd45ac8345155e) (w 0xbfc17e889b10de 0x12b45ef4b3d85f6 0x1a5c35f8a870a82 0xa9c0f18211038e)) (q (w 0xbec176810d01c2 0x8420e3caaf05fe 0x32ee0e685ad1976 0x14455786d505f6) (w 0xbf4176833b1682 0x295450e88889aa7 0x275c2e283e707ca 0x21bc3ba85ed0bca)))) (q (q (q (w 0x1e2250ec05710b6 0x2ce44a081df1746 0xb8c3dd8a1d0b42 0x354c44b852d0ae6) (w 0xcec5a0805710b6 0x203c3fa862b167a 0xbd417d82fd05fe 0x226c437877505da)) (q (w 0x2cf62e88528943b 0x346a6aac6690cd6 0x6040c28d1b8a52 0x21bc50e83430312) (w 0x355e3ec8775108e 0x19b26acc2430431 0x355c2e8866919fa 0x353c50e8343030a))) (q (q (w 0x28765b681030fb2 0x2db65758ae71571 0x216c20e83c10711 0x2ba468e85eb112e) (w 0x222443788470eea 0x226c2e68479074a 0x305a1c4c2b313a2 0x17dc33185610eb6)) (q (w 0x1fd21e0c5cd05da 0xbec17e82ff0712 0x1e6c5ab844705da 0x34c06587888713) (w 0x326c1c4833c88f3 0xe2650e81030f36 0x2be2331c36d1aa1 0x26463d86b90e2e))))) (q (q (q (q (w 0x313414f809703c6 0x1dd4444862d1486 0x274444d877710de 0x844f5855e8eb7) (w 0x44c2a080e708be 0x10bc0c288f1021a 0x199c2708d1f13d7 0x226c2e6875b0782)) (q (w 0x203c3fa86c313a2 0xbd417d82fd05fe 0x21bc3ba820d05da 0x3844cd8cfc8783) (w 0x1d6e155862d0546 0x1d6c44489eb19f9 0x19b431d866103c6 0x21bc3ba85cd152a))) (q (q (w 0x287408183890782 0x27ae3ba8b3c8eb7 0x19a42f288df0bd5 0x237e437884713d6) (w 0x19ac67385f90a81 0x2bb4423877511be 0x237246fc3430302 0x1eec46f845d019a)) (q (w 0x18ac15180e11336 0xaac3ad889b03fe 0x40c1c483c10212 0x15045df475b943a) (w 0x7c414980e911bb 0x2a5445685fb0bf2 0x60456848ad8b9a 0x27a22eacaed0baa)))) (q (q (q (w 0x2be43358ce70966 0x3b407486b90e2e 0x2bb40c2899b178a 0x27ae5c6829291bf) (w 0x1d6c3fa88df0ba9 0x211c3ba8a1d0782 0xe26081838910de 0x35521e0c5a10bc9)) (q (w 0x23723adc66b15d6 0x61c1a248dd8bf2 0x11cc07f8a3691bf 0x2fac1d187931892) (w 0x142427f83a71a5a 0x2efc21184cd097e 0x17ac2d083e90cb6 0x2d5c2aa85cd0bca))) (q (q (w 0x1acc382878705da 0x1e3439c82ff05fa 0x287666a82828a13 0x52625980730291) (w 0x126621884ad0931 0x199c24c81491771 0x1ae438b88dd15f2 0x1e343c387390933)) (q (w 0xebc5dc85ea8967 0x273c4788541095a 0xa9c0f1801f00b2 0x12cc22e842f018e) (w 0x1dfc09187870e72 0x142459a87990c56 0xd1435386d5030e 0xbfc17e82fb198e)))))) (q (q (q (q (q (w 0x342c3c68739027a 0x12ce3bf82ed05a2 0x12b432d8bb90781 0xb8c25945098952) (w 0x4e404888b08967 0xa0c06981b707b6 0xab416780cb10e2 0x29cc47048dd85a2)) (q (w 0x273c2a084ad1772 0x23742594a43885e 0x12ce09e82ed0712 0x1d243fd88011485) (w 0x26bc40382ff05fa 0xbd41768783055a 0x290c0c389209487 0xaac50e44b38966))) (q (q (w 0x70c4da8732943b 0x34c47c80cb0e4e 0x27441068d310506 0xfa42114a438566) (w 0x2872539c5e50bd6 0x287617a82ed1486 0x85c3a044b38966 0x1132521c0370076)) (q (w 0x126421785410a12 0xb4409182ff05fa 0xbb417a87dd0fc2 0x61c17d87e70e8a) (w 0xe2425982e31242 0x12ce06888dc8933 0x86453f80a11659 0x16ec3cb81cd0422)))) (q (q (q (w 0x28e42f68beb07c6 0x1344631865b0b42 0x32ea284c77d0efe 0x2abc36a8ad199a2) (w 0x1422575c2fd05f6 0x2d5c17682ff0966 0x1e8a284c4990712 0xbd4284878301a2)) (q (w 0x1e02284ca1d0932 0x142450ec7a101a2 0x88a24cc2fb0932 0x126419e450980be) (w 0x28a45f54b3d85c6 0x1e4c6848abb0a5a 0x18ac3278b230f2e 0x1e64570815b02ae))) (q (q (w 0x17b42e685d1145e 0x1ce432d85a10bca 0x13441a1877d0f1a 0x193e5ab877d0efe) (w 0x25ec1e983df1905 0x6dc60682d319ca 0x32c19380d30e5a 0x34415688dd0506)) (q (w 0x2cf41c484990c9e 0x23761558d0e8f1b 0x662102c2630409 0x18ac53e4199888e) (w 0x25ee3118a2a84c7 0x27e2499c6271265 0x1a0c48349f98c4e 0x134e26584d2920f))))) (q (q (q (q (w 0x103a514c6270c15 0x1874694440f807a 0x29f62968cf09457 0x283a4f0c3d313c1) (w 0x18ac1524a0f8c4e 0x152e159854a854b 0xa0a2f7c5ef0cc1 0x8343224661855a)) (q (w 0x18fe31f8c428c8b 0x28425dec61d1779 0xd8c5ba4a118c56 0x7604d801c96eb) (w 0x31ea04dc6171791 0x10345174bc58c2e 0x6b610681ac945f 0x14fa4ebc03713ad))) (q (q (w 0x1044674453f8c62 0xe2f980029793 0x22fa2f9c60f1aa9 0x189c2a548bf8c56) (w 0x18fe2d3863e8a97 0x72528c62b14a1 0x10344eb401d806e 0x275e2068d3a806f)) (q (w 0x193a001c42f0005 0x2cf43be849911ba 0x34452e464f8712 0x1e343278499067a) (w 0x1e341598cec8f1b 0x92a327c64f167a 0xf242d98073046e 0x5744a9829280e7)))) (q (q (q (w 0x7ac670415d82be 0xdec228415f8ba2 0x18f40d8890886f7 0x193c50e41b184f2) (w 0x35642f6464f967a 0xa4a3c6ca2f1922 0x23760ab8ae10bf6 0x104419e83430f1a)) (q (w 0x1264327815f199e 0x28bc2f6478d967a 0x16842f285d111ba 0x193c24c83430cb6) (w 0x1df45ab84d10e72 0x1cb224cc389167a 0xae406980cb11f2 0x126459e878d0f3e))) (q (q (w 0x1ffa24cc49901a2 0x193e406880b17fa 0x319a24cc60f0931 0x183c1c4478d8b56) (w 0x271429f8bd48713 0x190c2e68d391a56 0x287624c8a710712 0x225459ec1cd138d)) (q (w 0x296a50ec499143a 0x287458a8bfd9816 0x181422383a70afe 0x42416880c7054e) (w 0x8341678c5b0932 0x90c5ac4a1d85da 0x2f541f48bbf13ae 0x29c44ebc5e50bd6)))))))))) (q (q (q (q (w 0x190c2e68d391a56 0xe2417e82ff0932 0x2db42078460962b 0x2db62178b070a82) (w 0x21ac68688951582 0x31c17e82ff162a 0x316c24c810905a2 0x2874176820d059e)) (q (w 0x173469589d6962b 0xbf417f83890c86 0x2aba4ebc49914e2 0x2c1c22785411a46) (w 0x275c686842f1817 0x2c5429d8c1d14e2 0x126408480c7143a 0xbb41678c5b05a2))) (q (q (w 0x16b41234a1d841a 0x275c44a8d53039a 0x8b424c8a4314e2 0xbb450e862d059e) (w 0x5c57d4b15841a 0x342455d8c17801a 0x275c3dc84d118c6 0x3f458a899b1486)) (q (w 0x18b464280e10082 0x12641068389143a 0x203250ec2ed16ae 0xbd450e874913ae) (w 0x32606484a493af 0x22143d98185038d 0x1c1453985c916da 0x2bd457d86b301b2)))) (q (q (q (w 0x29c4061805700a2 0x14b460e8217003e 0x78c02180c90c16 0x111c0638bcd054e) (w 0xbf417f84990212 0xb444eb862b0aaa 0x2f401c41c785da 0x266c5938d531816)) (q (w 0xbfc14288d3138a 0x29c41068a4305fa 0x1b545a140398932 0x2f61428b41166a) (w 0x1b5417e828515a1 0xda252ca71155e 0x28e42df85ed07c6 0x1edc268865b13e2))) (q (q (w 0x182c2168c0a938b 0x14425289c50a5a 0x29c401c80bd00ae 0xe240e3845d1486) (w 0xbb45ab8499041a 0x18ac2aa82fd05fe 0x80c32741c793ae 0x66c0c8874b15d6)) (q (w 0xe43d184d10002 0x1c145398665178e 0x15c028840f0d66 0x71c3a48801017a) (w 0xbd44eb85550c56 0x111c17682ff05fa 0x12641c486430212 0x3996ae))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336049359281422377),(1,140212619938585350100124480939458646032388),(2,14794586003383372529668),(4,14698373267),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,123156175143044),(14,23576857594766550171230217),(15,2751774725),(19,382846103252606981),(20,7969822190145161576581),(21,4990044760014843469300282594361490),(25,574473094970082794893888233608),(27,24483551959483569500528649),(28,55313042251835496605409321),(44,9740205143287027277828),(45,9740205152083120300036),(51,756693258285949060),(52,574464631308560197744541761668),(53,900812294652502148),(57,90067814630125091353280541),(65,14942214005766452543494),(69,1139539363417579677),(73,193140409339130255956431208457),(74,9335106465116342353948),(75,95668115996806),(77,69825901150270),(83,869295895367360566),(87,941344691298836612),(93,1360493835177742709519972781489244339184042007),(99,117658147291287),(100,117661972979867),(121,10256777044239291965458),(128,819742003801809042),(129,8523849793),(130,963870386017198226),(131,963870386419851410),(138,1040435979809480857),(140,65289669010057028514939041),(149,66498742336053757865033852),(155,68725651382332),(159,10883876259756947587076),(163,15287704142901838618574249777560788998),(164,382848303550930970),(166,68726725189661),(174,4686004453566807531547),(175,4686004453566807662633),(180,797232802361991302),(182,842261651340263558),(183,70125113998062017867710609),(185,1004422574141300882),(199,77378373740823015798841478),(204,995415928467324956),(214,636367678935053050150688849961),(216,5963342891073465657916917121663016),(217,463903199762612259),(242,19607695129203419520865495694713159684),(249,10847144907794660253730),(250,10847144912193109418018),(258,100067035119783),(259,1035923583082487970),(260,1035927981531660455),(261,1035927981531652258),(266,2324537473809044938760),(270,8449442045159869276297),(272,576945347975997265131506966697),(305,1044962120432017571),(313,12886352040),(315,16913375460),(320,4501537032622934810643),(327,34088551759894),(331,563005484463104005),(338,69822587350213336656715910),(355,819722210310119483),(358,4353895523839958990921),(384,3691323427),(402,1040434330542137494),(409,9335052420825262547101),(415,571992890830938144),(416,105014165512252),(420,160626238498417080042890779954383341879300),(422,9335083946572611239990),(429,89070240825411),(434,887298196832829572),(435,109412279795844),(436,950348591616016516),(437,1022406185653944452),(445,50583239761925),(447,11953868503918762827780),(448,97926681079912863791128601),(450,8560320698774472695972),(452,138546988621889),(455,954875284611965060),(456,1026937276696404100),(457,1026937276964839556),(460,179226167279687),(461,179227241021511),(462,179227241136199),(464,14362935495),(465,15436677319),(466,15436792007),(475,74357535088955371766227094),(480,1941614),(482,112160857497732),(486,14942340130748496445506),(487,8302034752697527656605),(488,923326993851793540),(491,1031445275377049801),(492,990910679573217413),(493,986377388634980484),(494,1058434982672908420),(496,128657491853447),(501,68724644610077),(503,55531578957860),(505,9887945731261939687428),(506,15369437353),(517,1013405584475791494),(519,3763460089245669244944),(520,8523472958),(522,869299743993495686),(523,1013416030708703366),(524,7382114313),(525,4686022493257574662186),(529,1513254010118275088),(533,114912656949392),(545,135255098613907),(546,981902380739747986),(549,116004651442244),(563,64877494984711),(565,67405547480326508163293320),(567,1144042962843959422),(569,999917878962077846),(570,7010591510957521068184),(571,1108004270019068039),(572,138549337989244),(584,5704917069),(588,69824693149720),(590,9076793500193768792262),(601,104466155495577),(604,262471399174598936929398964252),(610,1013405584475758726),(617,139103926198485),(618,140754468626603),(619,9076626847212655263888),(627,1576312102422495262),(628,1576329145188302878),(635,631423777755109345156205625502),(636,1144037463540572287),(637,1144036915731415198),(644,55617081717386495296479377),(660,307037844867143830225918492678),(661,14905446649199623692322),(668,1053968771944571042),(671,4686026984210871894044),(672,5704925261),(675,454917444138770437),(677,1148518521636069520),(684,1148553157863202982),(693,1071984270166769830),(695,8781690628810659405990),(707,54432000286788),(708,4501537039771236974642),(711,2751668229),(712,628931877675074408737221099578),(721,7181475876),(727,252561531298705554139634515972),(734,68726255222843),(737,130857454854279),(746,1416266119768524490747811264334594031390760966),(747,13503584176538450182190),(749,9445881518899972260015),(751,131407344877742),(752,139654017663150),(759,572024779554152486),(761,2576173065668878642127867799011334),(780,69825901322327),(783,3800421132487614603289),(799,58830785101883),(802,8117522257818525302825),(816,12282265753),(817,121509256028245),(822,69826371108926),(823,35738154917943),(840,14351864145614343290884),(841,200569258279278703153527357446),(842,14499438098204019703812),(843,14647012050793696116740),(844,1582191373794258791636246970105860),(845,14610172612439680614406),(846,14794766178158820032578),(847,15089733908562725355524),(848,15089787958356128956422),(849,193140408490553001469529890820),(851,3252489),(852,2760969),(853,1582216129874555527191914881269764),(854,3219725),(856,3350797),(857,14351918195407746891782),(858,14462598659850004201478),(859,14499618279578013556770),(860,14794640053176776130566),(861,126454709665820),(862,495452587550883862),(863,25692736069540179337207812),(864,3252503),(865,1135008819244875816),(866,3219739),(868,486444291267928132),(872,3350817),(874,3252519),(876,3350823),(877,3219755),(883,2555776748051376657561661292544006),(884,3350847),(885,89070240825351),(887,3219781),(888,3252549),(890,3252551),(892,14352044320389790793794),(893,14499618272979467206722),(894,14610298737421724516418),(895,572024230805069886),(896,3187055),(897,15053020595190753755202),(902,119988322814690196422017030),(904,1062975419295498403),(908,3318111),(909,77378373727303969975492752),(911,900808995714924616),(912,756693807639068712),(913,1144003375592931454),(914,2150187987981889525463080228667396),(915,1026909785281298532),(918,729668911339962396),(921,1035916984536039526),(922,963859390498111574),(923,864780198695960640),(927,954852191243370580),(933,837765198806908986),(936,819744202422255670),(938,141303285129407),(941,172884047904517556822271473830237388800006),(943,74357719596934553090203814),(945,729666712316706840),(964,1134996176338190460),(966,68726255427657),(967,1148524020670529670),(980,423386199433338905),(982,386269332112014665571836854288),(983,1148522920890466438),(995,116012168577221),(998,69827377668125),(1009,12550676639),(1012,1148522920622030982),(1022,837758600931737658),(1025,105015240040582),(1034,1053962173800874068),(1037,869299743725060230),(1046,8523265057397478129798),(1047,8523849820),(1048,121510733242538),(1050,116559575195732),(1052,119688268314298360822988829),(1054,4501537034272000925731),(1056,1144006124372000887),(1058,135255702675666),(1060,67103352950441143751065734),(1062,77077323026176458423263392),(1063,631420150498008126055739801686),(1072,869292046204256390),(1073,963874786412527767),(1075,828762947891413055),(1076,1144053408405110812),(1078,1139532215987372060),(1080,104465954168967),(1082,9445881489759491514502),(1104,105564458917952),(1105,8449599696438547857609),(1106,423386197889835030),(1107,56631425949743),(1108,4353823461296977666073),(1109,391858252256043033),(1110,172883050598073229507808931999190832250886),(1111,11073806437),(1112,6420237143906712600708),(1113,1053962173263970376),(1114,68726725025851),(1115,2150158270771006118228631549427716),(1116,77077212341178725563400278),(1117,125355601207443),(1118,13221142610),(1119,8523359633541422145688),(1120,104466155298973),(1121,7969930299079227113481),(1122,68725181472797),(1123,9076798002144061595846),(1124,4353927053985890885673),(1125,8191345281055680094367),(1126,139104060350621),(1127,9076798002144061595798),(1128,38552297673995191534375228919312760950),(1129,35738154672153),(1130,8523710567),(1131,100065961246871),(1132,9076870067985375895718),(1133,140754468642973),(1134,4686004453566807547935),(1135,35738154672145),(1136,2150158270771006118235229424582662),(1137,4686022498754260066359),(1138,1031434826929193113),(1139,101715093749800),(1140,141304223744064),(1141,954858789118541908),(1142,67701543152012896275398660),(1143,6778552361),(1144,5839167556),(1145,15369314457),(1146,138550947848221),(1147,140200686084250),(1148,12349415587),(1149,135255299866787),(1150,109962505429064),(1151,1024080),(1152,869295345141883030),(1153,1148557007496159389),(1154,9445881512852389896375),(1155,1148557008570163405),(1156,69822948237350),(1157,1053968771273293926),(1158,9076626847213192241302),(1159,8560320698775009566884),(1160,12953395364),(1161,68727664844860),(1162,69827377799228),(1163,8523368657784919367830),(1164,69823915515782244624121992),(1165,9445872501803569422468),(1166,1148519072331456665),(1167,140754467790941),(1168,4362338333),(1169,1062977070912282820),(1170,8486331029156361437286),(1171,8389140539),(1172,1053962173263945860),(1173,9076667381809868628118),(1174,1053968221517553861),(1175,90067187431812788232929292),(1176,68726255484988),(1177,1148520721666203798),(1178,9371810715761507786807),(1179,1153061707440644286),(1180,1148557008301646014),(1181,128657894621388),(1182,138553498017853),(1183,1135009369000779837),(1184,129757943210147),(1185,1134990673343651864),(1186,8523395679382683590806),(1187,140204713017537),(1188,968378385838825622),(1189,8707908163813708046537),(1190,102816619421853),(1191,9076798002144061079635),(1192,69822948237334),(1193,69825297104947),(1194,4685752250888431747114),(1195,35738288791561),(1196,131404391735471),(1197,139654017687739),(1198,69827377856572),(1199,97318457376927),(1200,4353854987594686193689),(1201,59380540940324),(1202,1076457628526428294),(1203,140754468741333),(1204,1062976521021759651),(1205,69823350931511),(1206,135255098581205),(1207,8560320698775009304709),(1208,1040457422299799716),(1209,572024229194113079),(1210,628911625031406149845175746576),(1211,2555776747748960717202868393869318),(1212,12953354393),(1213,1153061708111863998),(1214,14832353435),(1215,1053962173935091798),(1216,106115422937242),(1217,56628540153892),(1218,563009333827698724),(1219,827472),(1220,100063477383175),(1221,8389099579),(1222,463904850171019305),(1223,1040457422434017446),(1224,968375087236694169),(1225,67627213692964),(1226,4612172462718655627300),(1227,8560320698774203957381),(1228,40134926082070),(1229,35736074264598),(1230,531457195314110505),(1231,4362584123),(1232,40134322102289),(1233,9076653869361651851427),(1234,8707903660214080315556),(1235,135255098581139),(1236,17047535735),(1237,40134926139417),(1238,13221199957),(1239,968378385838825625),(1240,55531176370249),(1241,55531042013220),(1242,6913040420),(1243,11207516196),(1244,486444290798067748),(1245,486445391383535689),(1246,292768064599203865),(1247,17047142519),(1248,968375087236694163),(1249,463906499706937385),(1251,40134926172185),(1252,1031448573240443021),(1253,4362559543),(1254,15369511081),(1255,6174728277),(1256,1040435979876753577),(1257,128655344148651),(1258,12282306724),(1260,139652271947804),(1261,139648245416020),(1262,69825901404230),(1263,47832447057945),(1264,71335072952453208495915140),(1265,391847256133091353),(1266,74356833941526190025367704),(1267,1582191373794443236556237485244420),(1268,8255144021),(1269,973056536625236998775969464324),(1270,9076870067984168173734),(1271,1112510068736827588),(1272,16980344941),(1273,1144000075715321917),(1274,140203236409507),(1275,30238247641096),(1276,1148520721598955670),(1277,47832447000584),(1278,572025880072405054),(1279,70125113957525223174881425),(1280,16040419490),(1281,124259244064951),(1282,69827377725500),(1283,531472590490353686),(1284,67626139820100),(1285,563000536661000252),(1286,62870636635070971071570060),(1287,77078356066362034069364889),(1288,127008962658487),(1289,15436791927),(1290,1139539913710534820),(1291,8560262142083443769413),(1292,972895723387936791),(1293,129205166956698),(1295,9298154428528259072029),(1296,9408978994412817670278),(1297,14362787959),(1298,121510733267131),(1299,8523395679932774949014),(1300,140202900865207),(1301,463922444504834121),(1302,1144019321196298385),(1303,24482445096286304323436550),(1304,8781690636508180562086),(1305,2576128491667288936085706539925510),(1306,9408979023553500029150),(1307,8670825501387631329426),(1308,130307900031163),(1309,69827377856604),(1310,8191327264457341984921),(1311,104465886666878),(1312,9445881518899032973502),(1313,1376263),(1314,68010268698602296885641361),(1315,121509256011858),(1316,698223874893051050564908204060),(1317,9076766462650938220691),(1318,1031417784297619619),(1319,4353823444802960932889),(1320,1040432130579177622),(1321,4353854987594887520281),(1322,8781695141208057897161),(1323,905319193217540233),(1324,1148548761762881719),(1325,70126147164364328548991108),(1326,102265050898493),(1327,30239321513992),(1328,30239724216328),(1329,12961311734122567836594179192653938692),(1330,50583239729157),(1331,1582191373794258791633498526580740),(1332,12961311744026692613809543955792052228),(1333,1801492083791020062),(1334,1053962173263609884),(1335,1053962173263855674),(1336,79),(1337,184725336031248),(1338,14831771733),(1339,71939646596774211337511113),(1340,1507365),(1341,140200686084266),(1342,1040457421158686884),(1343,55531042054180),(1344,67703757013528611200942096),(1345,77380661308244735919988896),(1346,1053962173263904832),(1347,6174711827),(1348,486421747521003537),(1349,382836206641291283),(1350,1582191373794443268086383283216388),(1351,1053948428227485850),(1352,218259903807559),(1353,119686534126683053747314694),(1354,69827176489022),(1355,42539859952030084304253405766475497580),(1356,1957996),(1357,131407344877745),(1358,76775312972733532064891048),(1359,69825901084731),(1360,1053962173263822902),(1361,1008892082800304153),(1362,117658348617879),(1363,9076761955752708718744),(1364,131407546204334),(1365,9076626847204601176072),(1366,59380406698025),(1368,4990047236500343923828957760905298),(1369,204807),(1370,9076653868802365382664),(1371,50033483989021),(1372,2150158272886700134573121592303632),(1373,139103993372892),(1374,1062976521022054601),(1375,572022027821768727),(1376,8523702373),(1377,69827176489054),(1378,14647174191377277067272),(1379,869295894964731967),(1380,1053967671761666148),(1381,1053962173263708200),(1382,40878466961410817424006835169797824567),(1383,118780688424810906686865444),(1385,973051399391569989443606691846),(1386,21103969149527676949783973099494047750),(1387,69826907693103),(1388,2751750152),(1389,8523358267),(1390,16617074145268167293809603641629261828),(1391,193137990638882247014594248710),(1392,572024230804463647),(1393,6778331174),(1394,1058448727910678691),(1395,6376087637),(1396,901221),(1398,35738288857105),(1399,8389607484),(1400,17181941965),(1401,35738154917935),(1402,696387),(1403,7181475881),(1404,1576312102154051614),(1405,1107974578573983876),(1406,4686022498751642591257),(1407,141304224292990),(1408,16980344942),(1409,50033483800605),(1410,382851052397142045),(1411,35736879570961),(1412,18444864046566870888793636277804122116),(1413,10872922136),(1414,34636764012569),(1415,4575269964072977317916),(1416,8389492795),(1417,11208532009),(1419,4362313753),(1420,837770147347537978),(1421,12953510052),(1422,59380406231075),(1423,118479416146543790589607942),(1424,8707903660214080577700),(1425,51682885672982),(1426,61026049794084),(1427,22541934731281),(1428,35738087563289),(1429,1135035763589218428),(1430,3984839033077979398160),(1431,17594266624019),(1432,531457195313979417),(1433,1157565308879208512),(1434,10847144912193109434376),(1435,77077323026175908667465888),(1436,1062976521022021796),(1437,7248633903),(1438,55530236485657),(1439,1153061705292898464),(1440,74355948493228977818902536),(1441,119686534126683053747281926),(1442,262470492148165809933201719312),(1443,7248027665),(1444,101552757562464904969060361),(1445,68727664713805),(1446,15033712668),(1447,11073298440),(1448,8389607483),(1449,1024059),(1450,328801260268757017),(1451,1008876143438897217),(1452,35738154639377),(1453,77379849651506592546889888),(1454,262469585527588075253608267780),(1455,1071986469458231459),(1456,4686022498755333808183),(1457,55531041792005),(1458,572013781484757033),(1459,68723839049753),(1460,1071984270166646947),(1461,486423398399205388),(1463,68726725247061),(1464,4501537032622934777875),(1465,9076761955202013356184),(1466,250093812170447533423001124868),(1467,9076626847206077702180),(1468,4353895519990527082518),(1469,59380809375812),(1470,18144022437896),(1471,10872922196),(1472,8523368657784315240595),(1473,819744202421616668),(1474,609136625549358428175966994597),(1475,68726255534121),(1476,633902378211444699010794512454),(1477,391847256132993049),(1478,14499438109751106387972),(1479,56631627276329),(1480,1764762774112797123438590556241924),(1481,255041340828938943801141018628),(1482,207996898847158477818741964804),(1483,1107986124788408470),(1484,572022031244574771),(1485,22542136057861),(1486,534852968530387125362879660041),(1487,7822288782596716560530),(1488,15704875175),(1489,104466155282579),(1490,212947450041573385342862540804),(1491,8191345281055680061597),(1492,1153061708849602727),(1493,184668477657915415),(1494,35893517124252781412683822187927814167),(1495,9076838541686392299686),(1496,205521622862499596563317391364),(1497,131407344877759),(1498,9445602261633785397393),(1499,9445602261633785372817),(1500,314470320990737138909272211462),(1501,135255702692050),(1502,495452589698654230),(1503,2576170576490284032236265043787782),(1504,990910679707459780),(1505,65288783381669163634597926),(1506,69825901346854),(1507,531476438915391558),(1508,21103887980270949476648556491102617606),(1509,74356907868128918665347224),(1510,1040435979809480854),(1511,8389140542),(1512,108309143920738),(1513,68726725304412),(1514,21104009753964894851266179356183175174),(1515,752166016339730502),(1516,1044936279962468485),(1517,1582191373794627758048966672064521),(1518,8389484604),(1519,21103644591356310488466182758950109190),(1520,20936923122511850962987213731374628870),(1521,35738154885167),(1522,563009333827764284),(1523,68725584134173),(1524,973056536625205464232729034756),(1525,1053962173263577112),(1526,3800421139085892444185),(1527,531472589483565078),(1528,77380661402803833272656022),(1529,35665341045682192544636950),(1530,1765480329537863710),(1531,4353895523839958917142),(1532,7247896585),(1533,69823915659915026832359586),(1534,8560320698774942449828),(1535,1153061707843117231),(1536,1148548759414038623),(1537,572022030775107622),(1538,59380406312996),(1539,59380406591556),(1540,68726658211900),(1542,15369437347),(1543,135254225731718),(1544,140202900938967),(1545,1040432681274597526),(1546,1017918530891579555),(1547,9076852046438362923142),(1548,1044961018638000213),(1549,68725315903517),(1550,117655663714311),(1551,9445881518899301408958),(1552,74357719596934553291792550),(1553,1582191373794627758048967208976409),(1554,68726389776420),(1555,9445602263284059660464),(1556,4381530368342877992108847482945672),(1557,66498890031626627358703748),(1558,200569863074356010082480930825),(1559,69827377799233),(1560,828762398336139292),(1561,125355198021660),(1562,1058469072567173276),(1563,1144007225158811774),(1564,9076838516946374041750),(1565,1148519072331587753),(1566,135252279746695),(1567,950352441181880454),(1568,9076816017642015588498),(1570,680108420758151238),(1571,116561924391109),(1573,9076870068535265927331),(1575,68727664844892),(1576,69827377799260),(1577,140754468823269),(1578,9076667381809868628134),(1579,1040457421293019305),(1580,60480387555345),(1581,126455314186407),(1582,9076667383459068715158),(1583,1144016568389738558),(1584,9371972910221762240575),(1585,120409275457693),(1586,9335038892430503157900),(1587,59380406591561),(1588,55531042054185),(1589,1765455589251022864),(1590,55531041751045),(1591,14160724053),(1592,140754468741277),(1593,54429986775078),(1594,906210194015870844047968247847),(1595,1144040760464474152),(1596,12953395363),(1598,83019436843093),(1599,8523669605),(1600,105563989155904),(1602,74357424264360346458062998),(1603,9076653871010919243926),(1604,531454995149824019),(1605,59380540940329),(1606,125905155538984),(1607,7379400247656378327068),(1609,7084410011900531949695),(1610,837769594772398143),(1611,6088155213235491242012),(1612,1135024759613431869),(1614,15033638940),(1615,125909115117714),(1616,963871486669693014),(1617,1582191373794627758048966672064534),(1618,463904850170945558),(1619,12818325564),(1620,963870936913879126),(1621,40134926172165),(1622,1053946778960117922),(1623,954856040809250900),(1624,864784048261840960),(1625,15033712793),(1626,123156645060754),(1627,15033770137),(1628,14647039066893768007684),(1630,973056536625236998777043206148),(1631,101159969038361),(1632,1044962120431427623),(1633,9371977414924458672254),(1634,68726389776425),(1636,123157785092158),(1637,2576175538224595779991507235373062),(1638,1135007166018068534),(1639,4161200135),(1640,6913040425),(1641,69827377504311),(1643,4362584093),(1644,69823350890525),(1645,4353931535042644164655),(1646,1035953819450753126),(1647,79791760610380616759902217),(1649,6715385049086065410102),(1650,981887534513750162),(1653,9372085523309775028381),(1655,11342651420),(1657,160626238498434412714598076822514678497284),(1658,12961453738228705761251635348446978052),(1659,139648849617022),(1660,139653010686105),(1661,139649319379070),(1663,1460496911638618596537382763282436),(1664,4501537032623069241394),(1665,77380587516760441730064540),(1666,14647093138680357363716),(1667,1058467421017628829),(1668,139103590523037),(1671,101166412439576),(1672,44532368613393),(1673,534943488494844467983945707837240998150148),(1674,15235113127),(1675,10872184860),(1676,138549337751580),(1677,1416266119768524490747811153582058251200102406),(1680,118477608307068424572575750),(1682,20604960974047996359031758943693250566),(1683,563017029738209340),(1685,64878568857667),(1687,9297920212206147895420),(1689,486444289120092201),(1690,344406633669241821734335777662480619405458),(1691,7969898772232433369169),(1692,335879),(1694,76170960630786924215509116),(1695,40134926188569),(1696,210474290304261106597189853193),(1697,7248584771),(1698,9445872502354196570173),(1699,8744783631513827106972),(1700,24483552076567813023670276),(1701,1067479570826682530),(1702,563017030409297997)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2482383,get4 s2482383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2482383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103a018c0311429 0x281c088805700a2 0x17444218d1a817b 0x196c2d085e50b9a) (w 0x6040c283890c86 0x290c20883430312 0x1eb20e3c499041a 0x18ec2f783e903da)) (q (w 0x160c2f285eb0cda 0x1ee453685cd17aa 0x71c26884cd097e 0x6145ab83890c86) (w 0x10441a181890302 0x71e24c820d1486 0x17445a18d411589 0x12640c085ed0bca))) (q (q (w 0x29b46378bba894b 0x12a426884cd097e 0x18ac0c283890cb6 0x71c2aa84a50b42) (w 0xd0c208820d1486 0xa145ab80390932 0x46628781188073 0x338a01cc60f0071)) (q (w 0xa0c167802f0186 0xbb417d8c9505a2 0x2bd429f85f2838f 0xd0c57681850302) (w 0xaf45218a71038e 0x42419c820d0072 0xe61c486430932 0x71e30d8b9913c5)))) (q (q (q (w 0x12961558ba10539 0x28e425288d50fe5 0x1262287c2cf0b42 0xaac4a445ef962e) (w 0x196c2d08c768be7 0xf72327c79f09a2 0x23e4438802f0186 0xb4415584a50506)) (q (w 0x6fc29c466d859e 0x318c305834d0b3a 0x19b43d0862f09a2 0xb3c16880c70192) (w 0x3f40178afa8a73 0x18b414188f910e2 0x196a07ec2ab0be6 0x1e8446b84d10a1e))) (q (q (w 0xb44327853901fa 0x143e32f82ed05f6 0x2a5229cc65f0c9d 0x23e435d8d170a7e) (w 0x17342688b008be7 0x22b2327c7f30f42 0x333c20885cd1a56 0x210c2ea48ad8c1e)) (q (w 0xaac3278ccf115a 0x104457685390be6 0x42422385ef0a1e 0x12645ab80390c86) (w 0x289a287c3890c1e 0x18ac61c45398902 0x62404945d58556 0x4340878c0718ce))))) (q (q (q (q (w 0xa9c3ea80e10127 0x28e45658ba11a12 0x318c315865b0b42 0x1f2c3cf87bf09a2) (w 0xaac4e845f3859e 0x2645c887ec8c9f 0xdf43f280970ade 0x319c04981ab0472)) (q (w 0x1fc45d08b83180e 0x196c1a6895b1472 0x318c5d1813113e2 0x1f9c3d087e109a2) (w 0xb3c2f9864f0e8e 0xbec17f82fd05a2 0x2d5c01c865f05da 0x143c1c4860f0932))) (q (q (w 0x14fc3ad40938bde 0x2bb420883890c86 0x2acc57a84990c1e 0x17bc04982ff8932) (w 0xd360bd83428127 0x1f0426882f50256 0x190c08484470f3e 0x12645ab80390712)) (q (w 0xe62f780930c1e 0xbd464a8b190f45 0x1fec31e82c68823 0xe420882fe858f) (w 0x151201cc0930bde 0x1cc2049c1c90a46 0x76469742ff8db2 0x37406787628823)))) (q (q (q (w 0x17be0278cf48a1f 0xa3a2f9c5cd0abd 0x1d6e07681c71982 0x1f2e247843508c1) (w 0x1f9e06e80cf0e65 0x30aa456c0dd0e59 0x2fbc4f1494987b2 0x33c06e8788938b)) (q (w 0x18f45d6895093af 0x290e30d8acc943b 0x157a4e2c0ed1389 0x33c00c455f8a4a) (w 0x147c5e84aaf81ba 0x2ad655a810e958b 0xb4a566c27913c5 0x14d44a44ad18b2e))) (q (q (w 0xe0c4944aeb8c12 0xa3a1c1c3d908b6 0x14c460743d98aba 0x15e40ed85510c0a) (w 0xab44d74929870e 0x201425987ea962b 0xbd417d80390f22 0x1c3b14b1985da)) (q (w 0x2c6466b4b6d801e 0x1ec406887909633 0x113258cc0391632 0xb9449f41418282) (w 0x2e6660a8334927f 0x25525d6c1f70381 0x349a13fc27f0462 0x12c409b4bd18c6a)))))) (q (q (q (q (q (w 0x16d62da8650826f 0x2f4460488e10962 0x1c4c1af86fa97ab 0x1ea407684e9140e) (w 0x19425f7c03905f2 0x9642f24c0b8b62 0x30e62cd8ba0982b 0x92c123802300e9)) (q (w 0x28040df860a8047 0x19ec167844500eb 0x2ae2621cc631746 0x1a042cd884f07c6) (w 0x2382427c62509e2 0x213a3b2c8370eca 0x318c16882cf0262 0x2a043d689750eca))) (q (q (w 0xbdc5e88bdd026e 0x6141768039050a 0x1d961a281890302 0x1c0c35885b10045) (w 0x2bd45e88bdd0d63 0x166c500801707c6 0xb3c11684f10d02 0x1ac23d6c62518c6)) (q (w 0x213e5e88bdd026e 0xb3c11687ad1076 0x36439a47ad85da 0x1fb40638627190e) (w 0xb440848ba30f5a 0x1e9c42747ad85da 0xd140c481850f5a 0xbb4167822d0eca)))) (q (q (q (w 0x1d94425884e8ecb 0xbb401c82cf045a 0x1d961a28189030a 0x2f745e887e10d61) (w 0x3641ee47ad826e 0x28fc3138c87047a 0x117406382cf0f5a 0x1eb61688ba30212)) (q (w 0xe43d687a70d61 0x2f745e88189030a 0x212c35847ad826e 0x6240c280390f5a) (w 0x94409b8bdd17a2 0x4dc5f78977049e 0x184c60e8bd117ba 0xbb401c876508ba))) (q (q (w 0xd140c48181057e 0x2dc240806a84a3 0x36457d406b8a26 0x1d960858ab48d63) (w 0x1cd23d6c5c514b1 0x1ac2427c0d9139e 0x94252ccb83147e 0x128c0b9425185ca)) (q (w 0x128e3098bc682e7 0x104c20685b10bd1 0x2d64470425184a2 0x2f445ee8137081b) (w 0x1d24321893f0827 0xbdc17c87fb1002 0x17a649382510fba 0x1fec40087490825))))) (q (q (q (q (w 0x44454380f2956b 0x17ac2f280a10c8e 0x117427886810b8a 0x25c0708bf081e7) (w 0x19f426f84f31646 0x7f415346478c4e 0x191404b80e10f82 0x141c27f84f31646)) (q (w 0x13fe313844709be 0x1a042e28d110bd5 0x3cc403864709fe 0x62437286c1156a) (w 0x4244bb83110132 0xbb401c8a3f050a 0x20043a485e90c4e 0x24fc1a240f384a2))) (q (q (w 0xc46128864302b2 0x96427fc5b10bc9 0x944404831101e6 0x1de420940f3924e) (w 0x204416d884b10e6 0x204417882f30072 0x3ce128803901e6 0x1032128c17b0689)) (q (w 0x2c8a16dc6350c66 0x2c320b0c16102ca 0x117460e431182b2 0x104e25f897e881b) (w 0x346406c89690721 0x25c26780770812 0x4c469e85a1083a 0x6143dd85e50bd6)))) (q (q (q (w 0xb443bb8447068a 0x1f62283c0f305da 0xce428382bd197e 0x177c29c885b0b8a) (w 0x1a04167859b04ce 0x42416888d70c4a 0x3cc49b868309e2 0x165c209450785da)) (q (w 0x2bc432b8659059e 0x2c82209c8890d06 0x14d444b885b0b42 0x2ba402b85e5036e) (w 0x193c3ec8be11402 0xb3c2cd82670bbe 0x17144378775050a 0x141c34186810a73))) (q (q (w 0x104c312893709e2 0x141e07982ed0072 0x141c2f4c0f31121 0x27c41f180228d83) (w 0x1ac40a8823b002e 0x3484356876b045a 0x1fbc5d18c6305ee 0x62455188650ed2)) (q (w 0xb441678345030a 0x141c17686250d82 0x196a011c5071106 0x9642f285a112fa) (w 0x21943b4894d12ee 0xd140c081891546 0xbb401c85e905a2 0x8e01182850a0e))))))) (q (q (q (q (q (q (w 0x203c40389391011 0x8e07982ed0046 0x3462199c4f50665 0x2b6227ac2ab1346) (w 0x2a1c539869500ae 0x1f6409584a90b1e 0x3484359870509ea 0xd140bd81850312)) (q (w 0x224427886810b8a 0x1dd417684470212 0x18943fa884710de 0xbc415f80f31112) (w 0x13d601182ef05e6 0x141e3dd84cf1121 0x6ce0e281e90365 0x136a2f4c015182d))) (q (q (w 0x24e43128af11482 0x1ab649c87ee89b7 0x1a541188a490899 0x8c654386c50b1e) (w 0x8c2360c4310899 0x3f43e9812b0952 0x20ec3b488651a42 0x1ab41a2817b030a)) (q (w 0xafc07984470212 0x24e417782f305e2 0x8e27a802305da 0x220c118c68318e1) (w 0x1ab446987b28d5b 0x432011c4f50046 0x1dd4591899b1a4a 0x1fd407682f905ee)))) (q (q (q (w 0x4c62044f581e6 0x1b9610386ad837a 0x1b0c0f18bab0689 0xa1407082a1054e) (w 0x14e629c880e9003 0x253607982f10a51 0xe44a685390d01 0x3cc313877505da)) (q (w 0x266c5918b5909be 0x13d431381611002 0x13d601180f305da 0x6f430584a10889) (w 0x17a20dec2070026 0x234c3d0453987c2 0x19f426f87a90bd3 0x177a400cc7105da))) (q (q (w 0xb3c4b4c59b04ce 0x266c26f87a30cfe 0x17a417780ed0f52 0xbb463888010c46) (w 0x137c3d487ee8bd3 0x2022400c2ed0cfa 0x29ba4cdc4471a06 0x19fc2c985df12b2)) (q (w 0x195c2638b2309be 0x3b44cd865915e2 0x200431187ef05de 0x1d22f4c2ed0bd2) (w 0x1d616882cf0192 0x1ea2400caa30689 0x58407982f70a52 0x184c5ac845d183a))))) (q (q (q (q (w 0x1a0c400813d0fde 0x164c29c45e98bd2 0x1f4c3b2834492b3 0xbb407082a10556) (w 0x1d44a688088ecb 0x1d9459184df0d02 0x8c40b08c1d16b2 0x184c22e8447027a)) (q (w 0x5862f482ed0c4e 0x290457889590cad 0x6f23b2c67b0cb2 0x6f615082a70556) (w 0x1e7c4838ae30f6d 0x78c4bd88d30a72 0xa8415381bd0556 0x137c0448b2301c2))) (q (q (w 0x1a0c60f867d0c8e 0x28fc313845d088e 0x17a40b088010072 0x8e01184f505da) (w 0x113a0b0c2ef0fe9 0x2ce444b41bd8042 0x28042ef8ae9036e 0x1714167859b04ce)) (q (w 0x222449b889089eb 0x279a2f4c2ed01e6 0x182c04c842d037a 0x6ac11c81bf012e) (w 0x4c468c810d0226 0xbdc40782cf05a2 0x1ddc17687f505de 0x4f4079884710de)))) (q (q (q (w 0x6fc236860a837b 0xda236c2cf190e 0x13d440782f105e6 0x15c2d083e910b6) (w 0x17145a085eb0bca 0x1f6434784f10d02 0xbb419c81bd01fa 0x6f6312833b01e6)) (q (w 0x17a2178c1d10a89 0x3cc4448023037a 0x13d617187ba837b 0x6f601180f3037a) (w 0x17a607989df0fe9 0x3241538d151451 0x189c16782d1018e 0x111c08485e9127e))) (q (q (w 0x8c22e833b05da 0xb6440341bd837a 0x24e463884130f66 0x74412442d98d06) (w 0x44c086801d13ce 0x2641f18d09111a 0x8ec4f880970a72 0x1ac40a881ab0472)) (q (w 0x4c409e883b0ed6 0x23c358401d845a 0x72209c1bf047a 0xb3c63182d11746) (w 0x2c1c34c8210803b 0xaf414181c315ea 0xce4084820d1736 0xbe4432801c8bd3)))))) (q (q (q (q (q (w 0xbb4011833b05ee 0x30544bb401d837a 0xb6400e87ee8c8f 0xbb40798023037a) (w 0x8c0de82d91012 0x220a00ec2ed01e6 0x6f416c801d0c4a 0x7617680f30046)) (q (w 0x296408680e1190d 0x2e8c3138285027a 0x8c00e80390676 0x1d427b401d85da) (w 0xb6400e880880eb 0xbb40798023037a 0x1ed200ec02305ae 0xb6400e84f785c6))) (q (q (w 0x8c0de82ed01e6 0xb6626d8658803b 0x1d431389df0fdd 0x111c1688c630262) (w 0x202226dc23108ba 0xbb426d868f85ae 0x1d226dc2310676 0x1d6168813118c6)) (q (w 0x8c0de84db0039 0x1ac653a865889b7 0x136c27b88018d06 0x760de801d0046) (w 0x195c25f8a3908dd 0x2042011c65915e2 0x1ef417680231652 0xe4079889f18e2)))) (q (q (q (w 0xe400e8893003a 0x6f6434865a8047 0xe4079889f11a6 0xb8c0de44db803a) (w 0xb440a889f289ef 0xbb43fb82ef1022 0xb4249cc01d0072 0x136a4a6c2ed02a2)) (q (w 0x74079889f09ee 0x74435544db8072 0x22645ac82470496 0x8b423783e31a12) (w 0x204463182cf1472 0x1fdc17782f705f2 0x1684439877905da 0xafc32341d18f7a))) (q (q (w 0x5ec0c081890256 0x74414280fd068a 0x1de417684470212 0x194c2d0888b10e6) (w 0x3cc44f802309b6 0x13de469801d0072 0x319c0898c2d180d 0x34242f488990bda)) (q (w 0x28e4091846f1516 0xbe440882d118c6 0xbb43fb82ef05ee 0x1684079889f10e6) (w 0x8622f4c01d0072 0x2274240839f1186 0x73459e8c8b10ba 0xfe41ff88990d1a))))) (q (q (q (q (w 0x318c51c846f1a12 0x227c2d082ed0672 0xe4445802301e6 0xb5c4084023803a) (w 0x3f43ed80230c8f 0x136c44582ed0bd2 0x13dc19d8039003a 0x13dc01c801d13e6)) (q (w 0x227c63888928047 0x136e01c80f3003a 0xe407981bd113d 0x34cc44c44f7803a) (w 0x11bc2528d090fb6 0x28e463180c7045a 0x12962d082d1059e 0x1a360668c370505))) (q (q (w 0x94409546ab8556 0x194c0e884a50d56 0x4243de84db09ee 0x3cc44f82ed088e) (w 0x8c00e803908ba 0x2e8415341d191a6 0xb441678a39018e 0x17a449c865a894b)) (q (w 0xe4079801d113e 0x196a19dc1d10676 0x226226dc7bd129a 0x11bc44e8d091916) (w 0x16842528a390c56 0x1f6c1768c6309b6 0xcec32387bd0d56 0x1174079889f0212)))) (q (q (q (w 0xe43de802303a2 0x760e882e3003a 0x100c28b4023867a 0xf3c2c9853907f2) (w 0x189420584f10cf2 0x334208828281e7 0xa7a0e8c6c30fb2 0x9ec45b433b8652)) (q (w 0x16e04c805a8807 0xdd4633891f08a1 0x136e31089c4894b 0xe8a27bc4811489) (w 0x8a21dbc47b076e 0x4422f4c8030156 0x203c69087af00b6 0x2fb413c81f10d4a))) (q (q (w 0x278c1478ca513d6 0x211c4378775003a 0x1bf202dc0ed0eee 0x10a424546539522) (w 0x281a361c5170a2a 0xca403a486f8756 0xb943bb40758c4e 0x247e064860a9187)) (q (w 0x225a49cc59515a2 0x113c172885b06ea 0xe3c2168c3f0aa6 0x166406c80cd0c16) (w 0x145c54184270a72 0x230c20587af01e6 0x13c433c83cf088e 0xf72079c9370656)))))))) (q (q (q (q (q (q (q (w 0x36406682cb16be 0x2a429c81531272 0x21342768677084e 0x1ebc195840b0a2a) (w 0x32643d48ccc8cef 0x122c214851709be 0xca420587af0cee 0x42462188c30656)) (q (w 0x8c0798023088e 0x166c0a882d281e7 0x133c29c84f10cf2 0x273c64c46778982) (w 0x8c07986770952 0x9dc1c8840881e7 0x144c2348baf0723 0x2c213807713ea))) (q (q (w 0x102c04b85390bbe 0x30e4098859b1402 0xb3c168868104ce 0x2da234c4f1079e) (w 0x14c410e81c10436 0x2bec0e988f90722 0x54c06c80cd0596 0x9da10dc42700ee)) (q (w 0x2b942cf821f0aa2 0x74c47c823b0a6e 0x364066838f15f6 0x102c10d8539043b) (w 0x11a419586730f5e 0x1a021c8c4f1079e 0x99e19582cf04ce 0x13dc3d788c1012d)))) (q (q (q (w 0x13c41c882670816 0x182c2ce84128723 0x2e8c1678c63088a 0x87409a8c168827) (w 0x144c0548153019a 0x102210dc48b0436 0x182c1b6853104ee 0x33406488f115f6)) (q (w 0x111c03b815301b2 0x226c1be805a80ef 0xb9430981d1112e 0x18244f08ba10ebe) (w 0x170409a8ba705a6 0x10a403b820d0a72 0x42433a86730436 0x104c3d7832b0816))) (q (q (w 0x111c1c88c9911e2 0x36457d81d301e6 0x16e01188c3019a 0x16c1ef86ad15c9) (w 0x3640668afb03a6 0x8c07988c30722 0x286c57d405b888e 0x1de06c80cd02a2)) (q (w 0x3ce26784c10a72 0x16e01188c300b6 0x177a0e8c2e51a31 0xb3c33f823b0472) (w 0x102c361421b8c46 0x189410d832b0f5e 0x841d58cfe8437 0xd7c08788f10132))))) (q (q (q (q (w 0x8e426d8a8b012e 0xb4416781230262 0x137c0d5821b0ce2 0x4242068a5303a2) (w 0x183409e801d088e 0x189464c80ed1186 0x189c666820d0046 0x286c00b421d8046)) (q (w 0x130409e815103a2 0x8c02d821d099e 0x25c213806a80b7 0x4c40a782730a72) (w 0xf3c16782d10476 0x1ae27882670816 0xb9442d89c70fb1 0x13dc14181c30046))) (q (q (w 0x1ac19487af057a 0x42427882670816 0x3640668afb0672 0x3102035c0231186) (w 0x8761678c63037e 0x6dc0dc891f05a5 0x87419482bd0506 0x3640668afb00d6)) (q (w 0x230c22383390212 0x8c46180f30046 0x19c40a8821a80d7 0x137c0db82cf05a6) (w 0x33341418a5303a2 0x18943138c99057a 0x424461806b0c1a 0x4f401184470672)))) (q (q (q (w 0x741a1405b80b6 0x16c49e802280d7 0xa445c6870680b7 0x3ce596837d0846) (w 0x3ca0e8c6010521 0x18546338c070922 0x16c49f40f38bda 0xb94011405b8046)) (q (w 0x8c02d84f50437 0x136403b893a80b7 0x2aec49d40778ed6 0x27c4079888d1a12) (w 0x223a10ec7691076 0x189403b41f183e2 0x87425489cf1106 0xa3c0f8852880ef))) (q (q (w 0x1ea42df81bb11b2 0x19c43398b4d01da 0x220c32c865b05a6 0xccc263813518c6) (w 0x190c03b83d307be 0x33ca03bc769027a 0x1f4c14181c30b1e 0x219441d8109057a)) (q (w 0x30120ddc7ef0c2a 0x1dc0dd41f18b5a 0x6040c482310fde 0x16c00e833900d6) (w 0x195c2d080f280ef 0x35143db873d0f4e 0x62455187a10d06 0x1dc03581850302)))))) (q (q (q (q (q (w 0x1de02d8023003a 0xb4407e80c70cd9 0x11b43d685e481fb 0x1d40a88b4d13e2) (w 0x1a0c03581851546 0xb4431384470eca 0x1ae02d80770652 0x16c01182310d1d)) (q (w 0x8c0358a5d00d6 0x364066872280b7 0x31941e28b9880d7 0x2aec298801718c6) (w 0x3cc61b88991a12 0x1de406c80cd00d6 0x6f42d087f71096 0x2c946a04075827a))) (q (q (w 0x17b42f281c3169e 0x1d43ed82bd0506 0xd0c576817b0302 0x42426881bd0b42) (w 0x4f4439801d0672 0x16c01c821b113e 0x1d602d80391126 0x122c37883a70701)) (q (w 0x10fc250870f1a6a 0x2a1c305844f0976 0x318c58482990866 0x2aec298846f091a) (w 0x111c08488991a12 0x1f6c09e884b0ef2 0x6ac44f84d10d56 0x2cf45968ae280ef)))) (q (q (q (w 0x226403b8c0c82a3 0x334035849102a2 0xd0c0c4818102f6 0x10742f2858f003a) (w 0x4f40de85a10bda 0x227c03a86ab0fb6 0x224c01c805b0436 0xe44f9803900b6)) (q (w 0xe4323805b0046 0x8da00ec05b0046 0xfc4125824d035e 0x16c4328864b05b6) (w 0xf9c25c402397ba 0x1d6076888880b7 0xbdc69086db0045 0x8e1a28181067a))) (q (q (w 0x1de14f8c39059d 0x217c49382e50045 0x8e00e88330ec2 0x12e44bb83f116d5) (w 0x192c32886350c6e 0x2d6419e818117ba 0x197c2d888d3068a 0xb94419876110be)) (q (w 0x7443f801d0046 0x54617b8bce8047 0x60613c82ef13c5 0x62620f84211791) (w 0x6be02683730769 0x158a0ddc2a9053d 0xa7a0dec613072e 0xb7c2de421b836a))))) (q (q (q (q (w 0x209c3fc8823043b 0x75c0ef83668463 0x24c4405426792e2 0x1fe2139c64d0c6e) (w 0x9de49f882705be 0xb6e0e685b71309 0xcce0ef81d706d1 0x1f0a1b9c9cb1015)) (q (w 0x1af21c8c823039a 0x15921d5c5cd03de 0x7bc1d58bc51432 0x3bc2d743c58b9a) (w 0xf3e2178b2308c2 0x1bd4077839b08c9 0xf3c27086fd116e 0x33c65843cf885e))) (q (q (w 0x5f4071816687e3 0x1acc2eb84e30612 0x49c37687010df2 0x15241f28b9506fe) (w 0x8bc03885e50b1a 0x17b45448247049a 0x204c117c963138e 0x1f0c3c2874d1032)) (q (w 0x8ba184c2dd0b5a 0xc22117c2dd0b5a 0x6ac0eb8823088e 0x1e9401780cf0e6e) (w 0x70c06b83f101b6 0x1e9417489848613 0xf7c2df44098b5a 0x196c67283d387a6)))) (q (q (q (w 0xc243fc8409104e 0x75c0db882301b6 0xbc06787370386 0x10264188ce48613) (w 0xc24204822f0ff1 0x6ac0eb81b71046 0x1e1439b87a50f86 0x35c06780db07e2)) (q (w 0x111c3a688191026 0x19a2184c02f0386 0x94e18382c304a6 0x30442a985bb182d) (w 0x13b451a42c3942a 0x11342fe8544860f 0x102620a8a3887e3 0x1df2205c5c70abd))) (q (q (w 0x2ecc60f440d81b6 0x173c5174307860e 0xcea209c5e50bda 0xe43c8433b8c4e) (w 0x11a6314896c884f 0x11b616789690cf5 0x192225dc6f10e11 0x194227ac6330b52)) (q (w 0xd2227bc5b105d2 0x43a294c2791662 0x594207853780a2 0xa544f181ef03d6) (w 0x3b421784650f52 0x167631e8b608abf 0x116a2cfc3051439 0x3400a836506d2))))))) (q (q (q (q (q (q (w 0x19621f0c3e1002e 0x237c470445b91d2 0x16a65ee8be707d6 0x2f8c2d482f90679) (w 0x41606081048c8f 0x29a2110c2210779 0xb144aa8125024e 0x10041c941258c7a)) (q (w 0x8d420d402d805a 0x72c45b42358c7a 0x2f4437e4393838a 0x2692200cbdd026e) (w 0x15dc113441b8a5a 0x2f4c2a2466d80ca 0x19de0da81e08ce3 0x1caa347c0510431))) (q (q (w 0x39c2d746ab9972 0xb6a073c46308c2 0x298a230c89505ce 0x10c455b45af94be) (w 0x107c5dc8adf0d5b 0x17b405181570ba2 0x74089810f0bca 0x17b431a805a8d87)) (q (w 0x16c45ee864b0ca2 0xabc0fc847480b7 0x7406d887c8e03 0x3443cc470f904a) (w 0x743cc470f8e1e 0x1d9606d80d110fa 0x152a3b5c0d30e65 0x142615981f90a12)))) (q (q (q (w 0x1eb606981d30e65 0x206616d8cdd1129 0xa0a418c0db0f71 0x217e156884d8f5a) (w 0x21ce06e80cf1249 0x2c5c3dc48c38556 0x209406b87990eca 0x236401c887c91b3)) (q (w 0x1e6246cc89d104a 0x1ee417380d711a6 0x247e44d882501b6 0x19542dc83071215) (w 0x247c2658683120e 0xc1e46c8627111e 0x223c26586830cb1 0x230c3eb490791b2))) (q (q (w 0xc1c483889b08c2 0xc1e41280db0f72 0x1eb466e84610fad 0x1e6415680cb0506) (w 0x2094183887d003a 0x1e64068889b0f72 0x2094183887d003a 0x307c5d486e488c3)) (q (w 0x189c19e82ed053e 0x1a0c63887b905c6 0xab444788d908c2 0x21f4412801d0f32) (w 0x29d428d46e5860e 0x14244868117016a 0x1a0c31387ad0e66 0x34c2a5888708c2))))) (q (q (q (q (w 0x23643728c3b098a 0x21f400e8799055a 0x1dcc4478825060e 0x21f400e87990196) (w 0xe8a262c825060e 0x120c2788473141e 0x246c1df46e581f6 0x1b9426248c381a6)) (q (w 0x1e6446c888f08c2 0x2094183887d003a 0x11862db8be4860f 0x337433b44c585ca) (w 0x32c14180d30f5a 0xaa431680fb0546 0x6e43054677860e 0x10e431682a90506))) (q (q (w 0x3740678733060e 0x2b845738bb88dcb 0xde4086866b0cd2 0x26407089b30c7a) (w 0x206c151889d1352 0x6d444a82ed063e 0xa0c60681c30436 0xaa442187730ee2)) (q (w 0x1b9443e862d060e 0x223a151c6770f32 0x12d41394677834a 0xd6444786891136) (w 0x21844e682dd0cee 0xc7440d831b040e 0xbc3998a4b1382 0x18b418382a90ee6)))) (q (q (q (w 0x1aec15f86e510fa 0xa8e1838b1b0546 0x292c017821b0e65 0xa8c40683130506) (w 0x86e31683070552 0x33443e8c1b0f71 0x86c4438819019e 0x27342db88948547)) (q (w 0xa8c3eb431b860e 0x18dc16f864b0636 0xa8c58d83068547 0x68c29e8a968547) (w 0x22dc44782810d12 0x15045818af70952 0x6ac5b189b3139e 0x1ccc21788950fae))) (q (q (w 0x1ee443e8cdd0f5a 0x1dc406880d70196 0x284c443886b1086 0xa0c01781c30436) (w 0x1dcc510889d0c7a 0xa8c18382a91136 0x223c28681188637 0x5ec4d588590cb2)) (q (w 0x23c4254836d0002 0x221c1d287d7139e 0xa8c44d82bf0436 0x643e831b0f32) (w 0x1dcc08cc417111d 0xd4c18e88608437 0x223c344831b86b2 0x1ccc06089010436)))))) (q (q (q (q (q (w 0xbc3b9800118f2 0xaa4151889b0506 0x1a244b34001860e 0x226c000888f0437) (w 0x11d2000c2a3060e 0xb4416780fd18b6 0xbc39942a38966 0xa7414180c1036e)) (q (w 0xc4c16782a918b6 0x1436000880d060e 0xa7423a80f510bd 0x20344c083130552) (w 0x11d628683070002 0xa0c0ec80c31161 0x143423a81fd0552 0xc4c3b98981059e))) (q (q (w 0x61838001101a 0x21ac4218771045d 0x11d6606876a860f 0x223a286c5d115d1) (w 0x264211453d8d12 0x96c0e68a7f04ea 0x203233bc20d059e 0x1be4382867705be)) (q (w 0x12c42558ac10bda 0x21ac42189151476 0x203233bc5ab10fa 0x218448982df1182) (w 0x227431886770fae 0x1ee43b9888f0d0e 0xd4c1a7853d1136 0x1aee25a84f68cef)))) (q (q (q (w 0xd4c29e889b0cee 0x1aec44d467790fa 0x337229ec53d0dcb 0x22543dc8283019a) (w 0x21f433b853d0ed7 0xc1c406453d86a6 0x6dc3dc8799059e 0x36c44a80d70386)) (q (w 0x1f9c0d58c0d0506 0xc1e22388730fae 0x68c447453d8a7a 0xc0454646778a7a) (w 0x7344d9837d0f5b 0x1e644478417049e 0x21ac42187730cee 0x14f40bd80010fe6))) (q (q (w 0x1f9e3eb830710fa 0x16dc40cc2e912b9 0x1a24343889b113a 0x24404487b90352) (w 0x7640e98733019a 0xa0c33b87e70a7a 0x14f43b9811906a2 0x21840ca888e8233)) (q (w 0x1f9c3b9853d0232 0x1f5c5cd87ac8233 0x21ac421835104de 0x1a2437241a9849e) (w 0x5ec3b984170352 0x14f400087f3111e 0x4643b5830710fa 0xc1e06584748353))))) (q (q (q (q (w 0x46444a81a90f32 0x6a618388948233 0x48407081f10525 0x21642448219008e) (w 0x35c43e89b306ea 0x1fcc30a888f0346 0x73408c82ed0002 0x6a4065884d0fae)) (q (w 0x21c0568c288353 0x6a60d4879883e3 0x18c440683191139 0x13d445b43078c6e) (w 0x21ac421877103ce 0x185417686010522 0x19d41db822883cf 0x1e3c4308bb700c6))) (q (q (w 0x314444e83230c4a 0x3840f181e70fae 0xdf4149829110b2 0x1804218837906ea) (w 0x11342288887085a 0x2a1c1768773139e 0x1aec3dc81190c2a 0x2272031c0010fe6)) (q (w 0x1c4c18c84e712a6 0x9ec13c8ad3101a 0xa4407480e501da 0xbb44218771051e) (w 0x56c08641e78c2a 0x19a44a982570d6a 0xc6420a889d0132 0xa2c13c8ad3101a)))) (q (q (q (w 0x1dcc3b8827b04fa 0xc1c176886b1086 0x79e30a84ab03ce 0x39445b837d089d) (w 0x180c14985230a42 0x21ac421877103ce 0x12c430a830705da 0x16dc60341e78956)) (q (w 0x18c0f384490453 0x6a400087f30232 0x16dc183864a80c7 0x79c174883083cf) (w 0x18e08c806310fa 0x226c0f3c68918e1 0x10c63448658876f 0x1bc0a5c1830295))) (q (q (w 0x21f432b85a101e6 0x55421884a90996 0xbb44218771066e 0x223c34480010fe6) (w 0xfc2079c80d05ba 0x12a443e8155839a 0x196410d85a10fae 0x3cc191894710c2)) (q (w 0x4643b9835904be 0x1ee444d86890352 0x3ce031888f076e 0x1dc4254827f028d) (w 0x227416e886b1086 0x105c12783210cb2 0x1dcc40680f302f6 0x226c344811905da))))))))) (q (q (q (q (q (q (q (q (w 0x18c44783b70f72 0x12fc568890a81e7 0x196432b8af112fa 0x223c34480f3062e) (w 0x18e031889b0232 0xc5c4be8ad1151d 0x273444a40f38506 0x5f4546411980c6)) (q (w 0x163c10881eb0d32 0x70c66e80b90602 0x1fcc593886b1086 0x4643eb82830002) (w 0x18c3b588950352 0x12d41708a0480c7 0x51e34389368233 0x6a63188307113a))) (q (q (w 0x2382183c319028d 0x2f741f58be7164e 0x1dc41708b31133a 0xadc3cc886b1086) (w 0x1fcc30a82b50fae 0x432170c0630002 0x44a0bec0e902fa 0x178c0a28b3b006e)) (q (w 0x2b545dc8bdd0b4a 0x12dc2578b2702fa 0xadc3cc88430ee2 0x43f982b50fae) (w 0xc1c44e81a900c6 0x51627b82e1101a 0x103c37981eb17d1 0x10dc1a442e18736)))) (q (q (q (w 0x12c17084650c02 0x2c9c0be8999021e 0x221c170c0ed0c2a 0x21ac4218771028a) (w 0xad43eb82b70f32 0x51603180010fe6 0x434188815b1149 0xadc3cc834981d2)) (q (w 0xede00087f300c6 0x2e6c27185c90805 0x27f43348293165e 0x2d2c44e830d15c2) (w 0x36c0d4830710fa 0x3a440683b7110e 0x21ac42187711662 0xad43eb82b70f32))) (q (q (w 0x18c00087f30c2a 0x328a0d4c1450f72 0xa4c1dbc28f03d6 0x308a201c86b1086) (w 0x2034183889d0616 0x21ac421828704f2 0x11d629b8ade882f 0x2b7c257c0a311fd)) (q (w 0x105c14a8255021a 0x21ac3b888870806 0x1f5c15b87990672 0x43f98615056a) (w 0x100e0d4814500c6 0x1b3220bc25508e9 0x1fc0c6801f171a 0x105e20b829508ea))))) (q (q (q (q (w 0xce443588430ee2 0xad43eb82b70f32 0x18c00087f30c2a 0x1e6223ac1a9028a) (w 0x138e03182b7021a 0x138c23a83b713c5 0x1e6443588430806 0x1fcc15a87d7056e)) (q (w 0xede0d480630002 0x42c2578a6115bd 0x1f5c19c886b0ee2 0x18c15b8799056a) (w 0x2272085c0010fe6 0x1ad4406815f060e 0x1dc40f28d1304f2 0x44a201c86b1086))) (q (q (w 0x42c5cd840300a2 0xad43eb86150352 0x1e641db80ed110e 0x43f98063056e) (w 0x2844f34403828a 0x16c418085ed042a 0xbb40a3889d0616 0x221c0858b9b0806)) (q (w 0x210c0d483b701da 0x1f5c15b879910d6 0x18c00087f3056a 0x49c545410b828a) (w 0x5164ce869b0d2e 0x12fc6a385b91215 0x51e32c865715e2 0x133425f8c531215)))) (q (q (q (w 0x42c44d86890cb2 0x21f425483f08353 0x7342d6821b0cb2 0x226c34481a9112a) (w 0x18c15a87d70216 0x18f44714063911e 0x57e185815e8217 0x43f989cb1019)) (q (w 0x1ee20d4c063104a 0xb9c32343b78eca 0x18c1db882487e3 0x21ac421877107e2) (w 0x18c41280010fe6 0x100e031870e876f 0x209420182e30f71 0x132c447447580c6))) (q (q (w 0x2272257c3b71136 0x1964447868312d6 0x209400087f3095e 0x11d41db889b00c6) (w 0x100c34181468003 0x22740d483b71136 0x2094000887d0072 0x2602000c88f00c6)) (q (w 0x1792031c3130e02 0x16ac5b741479772 0xede18982ce8353 0x19f2201c09f0765) (w 0x11d6313831f0d0a 0x12be009817305a1 0x12bc271ca01059d 0x28ba29bc67b0cfa)))))) (q (q (q (q (q (w 0xbfc2eb453d85f2 0x191e154874685ff 0x1cea33aca390479 0xb3a33bc871055a) (w 0x23c00888cd0cea 0x1b9658b872c8ceb 0x36c0088007001e 0x3c39b801d11d6)) (q (w 0x2340428011000e 0x21c41548677011e 0xe439f46778e8e 0x44003800f0e03) (w 0x2db40c283428e1f 0x1cdc008870f01ae 0x1dec008800f000e 0x1cb406d870e830b))) (q (q (w 0x3c0038737030a 0xbb4189877b0022 0x23c3a589f90cee 0x104021808d010a) (w 0x10c5cb41858e8e 0x36c47546778082 0x19de33b87468e67 0xbb406d89bd0e59)) (q (w 0x2db400e88eb054e 0x1c020800f0cee 0x23404280430022 0xa9e0c28747011e) (w 0x1d3c3a382a91879 0x2a5400042a7854e 0x189c3bd863d0c56 0xa741768185054e)))) (q (q (q (w 0x191c3a380410086 0x1c56d87368c8f 0x191c3bd8011001e 0x1d1c0c282a70c4e) (w 0x17bc0c483b2830b 0x1d6427080ef08be 0x15d42b987670e86 0x1d7401a8a310b86)) (q (w 0x61402280430ea6 0xd41f842a782c6 0x196222fc7530eba 0x942a145ef8d0a) (w 0x189423d464792c6 0x104216842f0ece 0x3c00c4677808a 0x10c23a3c011000e))) (q (q (w 0x306c22687770952 0x213a218c42f0e8e 0x3c218872d08ba 0x194a3b2c011000e) (w 0x1d4c3ae85c90b9a 0xa1c2ad86028ca7 0x105c05e455b8d7a 0x156c3b985770e86)) (q (w 0x139432981c70616 0x1ddc3bd84b10c62 0xd45ad86890d0e 0x119419c87530eba) (w 0x6743ac842f01da 0x1c00780110e5a 0x6143d4848f09be 0x17842c186fa817b))))) (q (q (q (q (w 0x1dcc1cd856b0de6 0x18c432981c70ab6 0x10c3a9875d0cbe 0x614076808f008a) (w 0x417683d8882f 0x178c2e285c30cfe 0x1a1c28b841d0b62 0x3c25884170e46)) (q (w 0x3b42178011000e 0x6143d4848f09be 0x1d9405e841687b3 0x1384217861508ca) (w 0x1ddc3188b4b0f52 0x2db40768a7503ce 0x10c4396818501a2 0x1d1c003800f0022))) (q (q (w 0x27344cc8742817b 0x1ddc05e878d0ede 0x3445b680ed03ce 0x44218872d030a) (w 0x2f63a38007001e 0xeec1d383d90ec9 0x1a1c28a85170916 0x79c3bb80bd0e46)) (q (w 0x1ea423284df14ea 0x6740688b6d01da 0x1c00784310e5a 0x1d1c0c286150022) (w 0x2f6217845d088e 0x10aa1ddc45f0309 0x2c2c39643d987f6 0x2f439b801d0776)))) (q (q (q (w 0xeee008800f000e 0x1c3a388010e45 0xeec3bb8011001e 0x2f439b801d0932) (w 0x2f60088007001e 0x120c0d182b70241 0x37a1ddc03f0082 0x111c00783fb827a)) (q (w 0x2f43b383bb000e 0x1e343b744178e8e 0x10c2e687731462 0x171405e8767008a) (w 0x1d743a9853f0cce 0x10c60c28615082e 0x1dcc227842d122d 0x140c1df85cd06da))) (q (q (w 0x1204022803f0082 0x245c31489ec807f 0x117e02280430082 0x1d0c22f83c50001) (w 0x120401f8353056a 0x199c2e284310eb2 0x2f43b3861509be 0x44396819d030a)) (q (w 0x1d4c29f8007001e 0xfe20b87470eba 0x1ae42d284210bc5 0x2be438987170df6) (w 0x17345a581650616 0x1d4c3ae8035152a 0x15c21e2cae7030a 0x18a423d860909c6))))))) (q (q (q (q (q (q (w 0x1d6421883c50ee6 0x1ddc01f84730902 0x10c020874b03ce 0x23c0468085008a) (w 0x4439680bd0ece 0x1d4c29f8007001e 0xfe20b87470eba 0x1bec051836f0769)) (q (w 0xb24029858d0226 0x1ae4240812d0eb2 0x1c4c38b84730d8a 0x39426f8ae704ae) (w 0x42c182859d15f2 0x9e459889511212 0x185402280350082 0x1d4c29f81850ece))) (q (q (w 0x1dca021c7470eba 0x1dbc2e98291054e 0xddc1ba86fb171a 0x44c05183b506de) (w 0xd403f8053021e 0x61430a87530eba 0x12043ac85c515ce 0x11402084df08e6)) (q (w 0x4b638987470ece 0x44c12b804d1979 0x1b44096818d0d72 0x2be438987170e3a) (w 0x61430a8669006a 0x1d643ae87530a7e 0x10426f84730902 0x2bf43a38767008a)))) (q (q (q (w 0x79c176877713fa 0x1d7429f8043007e 0xeec5b686150ea6 0x6143a380bd0ece) (w 0x3c00884170e5a 0x2cda01ac74f000e 0x4ec254815307b2 0x19dc45c8481089a)) (q (w 0x1c8c278830708e6 0x2140228041006a 0x67405e8767011a 0x4420b872d0e8e) (w 0xd63a78007001e 0x11cc278870f0ef5 0xd400e873b0906 0x10422380bd0ece))) (q (q (w 0x1d2a01ac747008a 0x25cc19a863d05a2 0x137c0c282850672 0x114020847302e6) (w 0x18943bd800f01b6 0x23ac23e843908ee 0x214047808d006a 0x1644168403f8e8e)) (q (w 0x86c3bb810b0e96 0x5cc3bd803f0e9e 0x11dc239862509be 0x3c06d843908fa) (w 0x61430a80450082 0x23401a88eb0e8e 0x8f201fc085011e 0xb3c06d8041946e))))) (q (q (q (q (w 0x1dec085874b0b22 0x61430a8011001e 0x23c046803511d6 0x10453d4043810a) (w 0x234042874b0632 0x2d4c0078011011e 0xd447580db0086 0x106042808f011a)) (q (w 0x4439682e915dd 0x1c72021c007001e 0x954274830f0dd2 0x12544f1829502ca) (w 0x2d4c02185fb0c62 0x35c5b680ed0c2a 0x23c046803511d6 0x1d9c0c28011010a))) (q (q (w 0x2dfc3a78041007e 0x1dda020c011006a 0x1d1c3a780410436 0x23c046803511d6) (w 0x28dc6564041810a 0x196434183350cea 0x234008800f0996 0xce40c28285011e)) (q (w 0x23c04687328087 0x2d9c3964045810a 0x1ddc008800f008a 0x6043a580070086) (w 0x1040c2803f0ece 0x23c046803511d6 0x1cea003c747010a 0xd4475800701ae)))) (q (q (q (w 0x1e042808f011a 0x18ba007c4ab0d81 0x15542bf40118aaa 0xfe2aa83a2806b) (w 0x15f2020c5550af5 0x15541d240438aaa 0x2162968000808b 0x2046c5330001)) (q (w 0x15b4000408f8ace 0x4b62b48000817b 0x209dc56b0001 0x155410541738ae2) (w 0x6162aa85de8303 0x8220f3c555040d 0x15cc00042078aaa 0x82e31580008413))) (q (q (w 0x210dc5770001 0x18a400042558aea 0xb263118000854f 0x20ffc1ff0001) (w 0x176400043078a6a 0xe962ee80008747 0x21cfc39f0001 0x7ec00042018402)) (q (w 0x80e101800083f7 0x21dac9170001 0x25c400043bb931e 0xf6654e8000878b) (w 0x220bcb690001 0x2af400044319672 0x11de5c0800088bf 0x224ac82d0001)))))) (q (q (q (q (q (w 0x2fec00044e39562 0x14b65e6800089d3 0x2299c9230001 0x2ffc000453594aa) (w 0x159e61080008ab7 0x22b4c56f0001 0x2514000456b91a2 0xae01580008adb)) (q (w 0x316a2b7ca270001 0x45400045718aaa 0x15ce3af8000822b 0x22baca510001) (w 0x2844000426384c6 0x15ee48280008aef 0x22bec97b0001 0xa94000457f917e))) (q (q (w 0x16365dd8000854b 0x22c8cc130001 0x2e140004325864a 0x170e2aa8c848b4b) (w 0x22e9c9190001 0x315c00045d994fa 0x177e4e880008bbb 0x2311c64f0001)) (q (w 0x15546a545d58baa 0x18ae62580008c53 0x2317ca770001 0x2bac000464f8eb6) (w 0x19d652180008ca7 0x233bc5551551 0x19b4000426784ce 0x11b62aa846c8cdb)))) (q (q (q (w 0x2234c4690001 0x15544b440018836 0xa8e2aa82a28837 0x6ba2aac5551535) (w 0x219c04d41af883e 0xe5c2e68bbd01c2 0x121c26983e08d73 0x1b460038afa8d8b)) (q (w 0x1b9600e8b7f0dc9 0xf6c1ee86c50e01 0x1d8c32f8cf907a2 0x1b1600383390dca) (w 0x1c3a8862715f5 0x15c2d7810e8dd3 0x7344dc45af964e 0x49616e81248e03))) (q (q (w 0x25a387c41b0591 0x1c20a4097800e 0x5b6003816c882b 0x1e3a399c00712c9) (w 0x1c3d7473b800e 0x1d1e00387e88e87 0x206a3a5c0071005 0x1c424474f800e)) (q (w 0xf4600383d08ea7 0xf721b4c00706d1 0x1c1ed43dd800e 0xdae003836a87b7) (w 0x12521b2c00706c9 0x1c6154495800e 0x5a600381688eb3 0x63a3adc00710c1))))) (q (q (q (q (w 0x1c607418f800e 0x1d7e00388748ebb 0x2882152c0070549 0x1c4a44765800e) (w 0x194e00386528ecf 0x17a23b5c0071251 0x1c16145e9800e 0x167e003859e8587)) (q (w 0xcca204c0070811 0x1c18d4333800e 0xc6e01a8bfc800f 0x2eb23b7c2711419) (w 0x2c404b42398472 0x5ae1a9825d02d6 0x1ae23b8c0ed12a1 0x1ae62e6839717ae))) (q (q (w 0x5a2121c2430bc9 0x1054168416984b6 0x1dde105860a8ee7 0x25440f980e5027d) (w 0xc1c3bb413f9212 0x43c0c189e68ef7 0x9fc092478f8226 0xe0e26983828f33)) (q (w 0x17f42918ab7116d 0x32d42d185450172 0x1da441d88650386 0xa0c603837d06f2) (w 0x31e45578879169a 0x2232291c5ad056a 0x2482291c523139a 0x21e22d1c7b51546)))) (q (q (q (w 0x1e5400e87ad81b6 0x168c29188210f5f 0x32dc29188210f2a 0x175c01086aa8a47) (w 0x152405083af04ae 0x2ba410c821115ee 0x1f4c3dcc1cd0bda 0x33e42d6865f0212)) (q (w 0x260c19c85230f5e 0x1f5e29187d3039a 0x16b44c188d30f71 0x148c3e981cd0cbe) (w 0x1ee63eb87b505c6 0x33e43ca8aa3067d 0x1ed417187b91126 0x168a19fc3390fae))) (q (q (w 0x2d5c3ca887919d6 0x2244449860f09f2 0x3443d744f98672 0x2ddc4cf47af8b46) (w 0xcec1768cc88f73 0xab431381e3053e 0x1ebc0e682110f2a 0x1f4c19f87ef09f2)) (q (w 0x303400c433f8a46 0x743ca80d3055a 0x32c19f888d10f2 0x1f5e43c801d0f2a) (w 0x22343f3cc0d1965 0x21e400e8795067e 0xccc45e82c28fd3 0xb0e305842d0882)))))))) (q (q (q (q (q (q (w 0xe823f9c0850592 0x19cc09681730412 0xb4416984d5040a 0x202430587f30192) (w 0x148c04282c91396 0x21e4448833f111a 0x17b226ac7d70fde 0x196c2d0831b1a6e)) (q (w 0x64254836d0a62 0x47406589cf11e2 0x260c0e180d3023e 0xcfc4468883008a) (w 0x1fbc43c801d0f2a 0x1f4c26a87e90fae 0x224200cc8910a46 0x32ca08ec6250586))) (q (q (w 0x223400c811d0a62 0x21e400e8795067e 0x1ebc06b87948033 0xcf200cc4f90032) (w 0x220a08ec343160a 0xeac183846905c2 0x20ec432815f13ce 0x2c9c30781ab0ed2)) (q (w 0x26d4234857e8587 0x30340e181b9111a 0x2abc06b82a91636 0xb0a0dcc0191042) (w 0x2abc06d87b50b1e 0x224447480d70f2a 0x1fbc29187d30032 0x8bc40441b98372)))) (q (q (q (w 0x16e44468d47039a 0x195c57884d30986 0x1e540d581b90cb2 0x36c06b8aaf0f6a) (w 0x1f4c3b4883b10ca 0x6e622388910a46 0x22420d6c2b70359 0x2cbc02c422f8cb6)) (q (w 0x2b8438486a70d2e 0x17dc1be8b2d0846 0x2ab42a48b1d17f2 0x183c4dc82110432) (w 0x17b40e687691076 0x22442f788928587 0x2232170c0191042 0x8bc2d085bb0586))) (q (q (w 0x148c3e9889107c6 0x8be17081b910f2 0x16b42a483790585 0x318c0d642c3839a) (w 0x1f4a0d6c6590696 0x6e443c85230586 0xadc3f3431b85c2 0x219402b86c2867f)) (q (w 0x2d121a5c7691076 0x2194593834b0922 0x17942e485ed1076 0x6b46068b4c8697) (w 0xcfc3ca834b0f6a 0x24ec246865b0b42 0x1f4c18d888d1576 0x224400c88210a46))))) (q (q (q (q (w 0x8bc17081b910f2 0x16fc0688c34835b 0x224c474894715e2 0x21e429187d30586) (w 0x223444881ad0372 0x8be00c8821067e 0x6444988e905b1 0x32b216cc1b91122)) (q (w 0x2ec4404824f05da 0x163c226814511da 0x1854593817d0602 0x5163b4883b10ca) (w 0xaa458d8b131381 0x273c44181450fde 0x6441087b5186a 0x6e443c81ad0952))) (q (q (w 0x148c3e9822f0f2a 0x51606680b90026 0x8dc49783f3048d 0x144533852905d6) (w 0x1854108821903d6 0x2852127c58f0602 0x70c0e6888d135a 0x1abc36e86e1049e)) (q (w 0xc042c78a870d2e 0x643b4883b10ca 0x1e540dc88790952 0x4f429187d3045e) (w 0x1364263893b0b06 0x2232127c1ad1122 0x2d344498c0d0586 0x93c3f782a90eca)))) (q (q (q (w 0x224400c8821027a 0x148c3e981b910f2 0xbb458f82d8849f 0x2a1c2268bb10d2a) (w 0x220c59383010b1e 0x1ed45cf87ef139e 0x8bc3ca8145049e 0x20ec43281ad0952)) (q (w 0x208429187d30ed2 0x660dc88790032 0x182a0a2c0cf04cd 0x14c41b541ad810a) (w 0x8be25a86508373 0x2ea127c2e91939 0x25444ae8bd1026e 0x9e416f83050232))) (q (q (w 0x86c2b540bb8c62 0x93e12780188233 0x302a133c579132d 0x3443da84b5049e) (w 0x93e00c80d710f2 0x4c127890f01bd 0xb66298813d0016 0x1c1c170cb270845)) (q (w 0x18d41f588ff0df6 0x15e43e9864b0c66 0x1e54432883b05b2 0xba41d385b1049e) (w 0x24443e942d98032 0x1e542d1882105b6 0xba409e8019049e 0xb6616c888d0032)))))) (q (q (w 0x20e401284b51a09 0x150c2a2865107d6 0x1fba175c64b0bee 0x23dc03181231516) (w 0x21e401188b71042 0x194406d802507da 0x18d440485430a8a 0x224c2fb86370c66)) (w 0x20ec3b4895d0c96 0x93c3ca864310ca 0x8e00c81ab0b62 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1062975417483559014),(1,140212619938585350100124480939458646032388),(2,14794586003383372529668),(3,9445602261634724995232),(4,14698373267),(6,128657491853445),(7,8389353557),(8,1144050109400924263),(10,128657491853459),(11,128657491853475),(12,1835132),(14,5704785945),(15,2751774725),(17,8264902542979639320636),(19,382846103252606981),(20,7969822190145161576581),(21,4990039799489383772207118158020710),(22,125358554259597),(24,1139539913710272645),(25,574473094970082794893888233608),(26,128106527785063),(27,24483551959483569500528649),(28,8523522113),(31,13423403111),(32,128108407095399),(33,128108406833255),(34,14362927207),(44,9740205143287027277828),(45,4612064363681470185500),(51,756693258285949060),(52,574464631308560197744541761668),(53,139648849649790),(57,90067814630125091353280541),(58,9298122851643283415063),(59,9076874549042196447415),(65,14942214005766452543494),(66,15369789542),(69,1139539363417579677),(70,15772442726),(71,9076870068534930620518),(73,7248584739),(74,9335106465116342353948),(75,11678236816),(77,69825901150270),(83,869295895367360566),(87,941344691298836612),(93,38388006841631757394468919),(94,9076843043636752203878),(99,117658147291287),(100,117661972979867),(115,160630226750391141527820944769468277506052),(121,8744752092571667751096),(126,855786745819898008),(128,819742003801809042),(129,8523849793),(130,117659959230615),(131,963870386419851410),(133,572022030170808375),(138,855784545454334054),(140,37555072413775955084939704092934979686),(142,382851052665815069),(146,172876403707588198608537414690264666128388),(149,66498742336053757865033852),(150,9076870068534930358374),(155,68725181620284),(157,1071984267951915110),(159,172880391391568124506847047286924408569860),(160,382851050518061083),(162,1031441426146713702),(163,314469414296372427937391181830),(164,382848303550930970),(165,3394471141484796190732),(166,68726725189661),(168,68723839262767),(170,486444291267928105),(174,4686004453566807531547),(175,572022027553464361),(176,9297978736455878959163),(180,97318255992987),(181,77378373754333815217905815),(182,102815142985872),(183,70125113998062017867710609),(185,9076870065234516426854),(190,30238650376217),(192,819750800901554279),(194,131407344418919),(196,21103887980272460892195515005181083654),(199,9445602263284059545757),(204,995415928467324956),(212,68726255485013),(214,135255299866726),(215,42336096821253),(216,5963342891073465657916917121663016),(217,56628808589347),(220,125909316288644),(221,1107991623957405862),(222,463924643527991334),(227,4685968438514153873433),(232,531470389923471398),(242,19607695129203419520865495694713159684),(243,783718705347706983),(248,4381530368342878068671140659871889),(249,10847144907794660253730),(250,10847144912193109418018),(253,92919941062758),(255,100616656707686),(256,100616522457190),(257,100617059360870),(258,100067035119783),(259,819750800968704103),(260,128108474212454),(261,16577388646),(266,2324537473809044938760),(269,128106594902118),(270,8389435451),(272,65289669010057028515078313),(276,68726255427652),(279,563009332753956893),(280,1135032463309357120),(282,572016533485404219),(284,8338770590665645785251),(289,7382474789),(295,1835161),(296,10805059644),(297,38387896309776206765899823),(298,128108473950310),(305,1044943977483362406),(307,8449626709787021705349),(313,1026922978011217980),(315,138551351525437),(319,571991241563529251),(320,4501537032622934810643),(327,34088551759894),(331,563005484463104005),(337,855786745887121511),(338,7121267468501817434214),(339,16577650790),(353,1008876142298046505),(355,837769594772832323),(356,17114783846),(358,4353895523839958990921),(364,1008916828456771613),(365,68726255222825),(368,101552757562481948473139225),(373,309517654545068286959610724381),(376,59380406697989),(383,10884146518071693852718),(384,3691323427),(387,15235047526),(388,117110874611776),(392,4228112409),(402,842273747377504358),(409,125908242702482),(413,1148520721666203814),(416,105014165512252),(420,47832447049753),(422,10805059646),(429,89070240825411),(434,108312768168068),(435,109412279795844),(436,116009349562500),(437,124805442584708),(441,1026922976333275191),(445,50583239761925),(447,11953868503918762827780),(448,97926681079912863791128601),(449,76473192148755271688798409),(450,8560320698774472695972),(452,138546988621889),(455,954875284611965060),(456,1026926279431553061),(457,2150158270771006118232481115291654),(460,179226167279687),(461,179227241021511),(462,179227241136199),(463,118210990497894),(464,14362935495),(465,140203773485158),(466,140203772993638),(469,572013781216206870),(474,7969961829224621981798),(475,106115422937258),(477,1031442525658071142),(480,1941614),(482,1031441426146426982),(486,14942340130748496445506),(487,95043462222458291947203576251559880482925205348466692),(488,112710814679172),(489,15906668763),(491,1031445275377049801),(492,76775239122699144586920038),(493,120407396073604),(494,129203489095812),(496,8634067138275356352716),(501,68724644610077),(503,55531578957860),(504,37781809852305973625200646),(506,15369437353),(509,954846693685231645),(512,14610384303065865404476),(513,360328107061944337),(516,1067482317256614032),(517,64878367531078),(518,117108189134872),(519,3763460089245669244944),(520,1135000025904070780),(521,32644797307509454141587462),(522,106115691405456),(523,1071984266945257574),(524,7382114313),(525,16040419431),(529,1513254010118275088),(531,954846692409614360),(533,114912656949392),(536,1062975419631042662),(545,135255098613907),(546,981902380739747986),(549,116004651442244),(557,139102985896000),(559,1062975419899781222),(560,68726255288380),(563,64877494984711),(564,124259244089446),(565,67405547480326508163293320),(566,9445881518896952336487),(567,1144042962843959422),(569,999917878962077846),(570,1148557008100139191),(571,7969961824275611672678),(572,138549337989244),(584,5704917069),(586,869295343665283174),(588,69824693149720),(590,9076793500193768792262),(593,51682885673030),(594,1153060599606452297),(599,1004407183058952348),(601,104466155495577),(604,262471399174598936929398964252),(605,2761029),(610,68726255288385),(619,9076626847212655263888),(621,391851654649405465),(625,4990047234985534171455083548172370),(627,1576312102422495262),(628,69218936178212807294337126),(634,68726658211932),(635,8389361693),(637,1144036915731415198),(639,1024110),(643,1135028615890567196),(644,77075773301490041740353689),(646,8523653167),(647,117108861239320),(661,14905446649199623692322),(662,855784545454309478),(665,1062977070777794662),(666,8781695138458540515430),(667,9445881518896952336540),(668,135255635476684),(670,1643036129143503411737708472762374),(671,4686026984210871894044),(672,5704925261),(675,454917444138770437),(677,1148518521636069520),(682,131407344443495),(684,1148553157863202982),(685,1153061705292832870),(687,292180146544197145004463169561),(691,74357719574411606278586470),(692,8781618563517892575334),(694,8191322758109136601190),(695,8191327264457543041126),(696,94019519832167),(697,74357719574409954863661158),(698,824251650810232934),(699,125908175741030),(701,9445881512849839677542),(702,1153061708111528038),(703,7896035226495378194534),(707,54432000286788),(708,4501537039771236974642),(710,135255702519910),(711,2751668229),(712,828762947690086502),(718,572022031244550199),(719,534855084482621865784955592759),(721,123155771826201),(722,609136625364764877852272533606),(724,2535494339052261692928522721665030),(727,193140711459945228117802688516),(730,563005484933161020),(734,68726255222843),(737,74355948511321450781786215),(745,69217755442460957411967078),(746,100616656568422),(747,13503584176538450182190),(748,1031432078150107238),(749,9445881518899972260015),(750,1031433178601300070),(751,855785096552456294),(752,139654017663150),(756,70124745022639900491784337),(761,572022030775107654),(780,69825901322327),(783,3800421132487614603289),(785,104465886945382),(788,1067478471247413351),(789,9076870068531105128550),(791,71939646556238516089069670),(799,58830785101883),(802,8117522257818525302825),(803,486445391383642117),(807,574464024742419781414476505113),(809,1022438076189417574),(816,12282265753),(817,121509256028245),(822,60755311598653848641806438),(823,35738154917943),(824,563009333827960868),(826,4990047234985534171455081400459319),(827,131407545745511),(838,1144015471764545662),(839,22542404493329),(840,14351864145614343290884),(841,200569258279278703153527357446),(842,14499438098204019703812),(843,14647012050793696116740),(844,1582191373794258791636246970105860),(845,14610172612439680614406),(846,14794766178158820032578),(847,15089733908562725355524),(848,15089787958356128956422),(849,193140408490553001469529890820),(851,3252489),(852,2760969),(853,13540234422471194910724),(854,6107602973),(856,140754467610709),(857,14351918195407746891782),(858,14462598659850004201478),(859,14499618279578013556770),(860,55617339782625950507393097),(861,8389304349),(862,495452587550883862),(863,25692736069540179337207812),(864,6174761045),(866,9334782164709875376193),(868,486444291267928132),(872,135250803048580),(874,3252519),(876,3350823),(877,3219755),(882,729663412841750553),(883,2555776748051376657561661292544006),(884,1148506975220301878),(885,89070240825351),(887,3219781),(888,3252549),(890,3252551),(892,14352044320389790793794),(893,14499618272979467206722),(894,14610298737421724516418),(895,572024230805069886),(896,486444290798067753),(897,15053020595190753755202),(902,119988322814690196422017030),(903,140204310388907),(904,1062975419295498403),(908,3318111),(909,77378373727303969975492752),(911,900808995714924616),(912,756693807639068712),(913,1144003375592931454),(914,2150187987981889525463080228667396),(915,1026909785281298532),(918,729668911339962396),(921,131403519107230),(922,963859390498111574),(923,864780198695960640),(925,140200686117008),(927,954852191243370580),(929,140200551866512),(931,140200551833744),(933,12819243169),(935,106115691372688),(936,819744202422255670),(937,8191327264458147430550),(938,141303285129407),(940,8117540287063797284996),(941,106114751733918),(942,16510525602),(943,1153061705292906679),(945,729666712316706840),(947,990910679573217442),(949,125908377215145),(951,62871263824369477196325004),(952,572004985391734809),(953,106115422699664),(955,124258908299366),(957,115461003173990),(964,1134996176338190460),(966,68726255427657),(967,1582191373794443236558436642652164),(972,172876403707588198911100983044842769661956),(980,423386199433338905),(982,15033671764),(988,74355727132313289255886884),(995,116012168577221),(997,531475889428029510),(998,69827377668125),(1009,12550676639),(1022,837758600931737658),(1034,1053962173800874068),(1036,69827377856541),(1047,8523849820),(1050,116559575195732),(1052,119688268314298360822988829),(1054,4501537034272000925731),(1056,1144006124372000887),(1058,135255702675666),(1073,963874786412527767),(1076,1144053408405110812),(1078,1139532215987372060),(1079,35666521794946491247411209),(1104,105564458917952),(1105,8449599696438547857609),(1106,423386197889835030),(1107,56631425949743),(1108,4353823461296977666073),(1109,391858252256043033),(1110,959355791541944348),(1111,11073806437),(1113,1053962173263970376),(1114,68726725025851),(1115,2150158270771006118228631549427716),(1117,125355601207443),(1118,13221142610),(1121,42540427879312979536288026402531516552),(1122,68725181472797),(1123,9076798002144061595846),(1124,4353927053985890885673),(1125,8191345281055680094367),(1127,9076798002144061595798),(1129,35738154672153),(1130,8523710567),(1131,100065961246871),(1133,140754468642973),(1134,4686004453566807547935),(1135,35738154672145),(1136,2150158270771006118235229424582662),(1138,1031434826929193113),(1139,101715093749800),(1140,141304223744064),(1143,6778552361),(1144,5839167556),(1145,15369314457),(1146,138550947848221),(1147,140200686084250),(1148,12349415587),(1149,135255299866787),(1150,109962505429064),(1151,1024080),(1153,1148557007496159389),(1156,69822948237350),(1159,8560320698775009566884),(1160,12953395364),(1161,68727664844860),(1162,69827377799228),(1166,1148519072331456665),(1168,4362338333),(1173,9076667381809868628118),(1174,1053968221517553861),(1176,68726255484988),(1177,1148520721666203798),(1178,9371810715761507786807),(1182,138553498017853),(1184,129757943210147),(1185,1134990673343651864),(1187,140204713017537),(1189,8707908163813708046537),(1191,9076798002144061079635),(1192,69822948237334),(1195,35738288791561),(1197,139654017687739),(1198,69827377856572),(1199,97318457376927),(1200,4353854987594686193689),(1201,59380540940324),(1205,69823350931511),(1207,8560320698775009304709),(1210,628911625031406149845175746576),(1212,12953354393),(1214,14832353435),(1215,1053962173935091798),(1216,106115422937242),(1217,56628540153892),(1219,827472),(1220,100063477383175),(1221,8389099579),(1222,463904850171019305),(1224,968375087236694169),(1225,67627213692964),(1226,4612172462718655627300),(1227,8560320698774203957381),(1228,40134926082070),(1230,531457195314110505),(1231,4362584123),(1232,40134322102289),(1233,9076653869361651851427),(1235,135255098581139),(1237,40134926139417),(1239,968378385838825625),(1240,55531176370249),(1241,55531042013220),(1242,6913040420),(1243,11207516196),(1244,486444290798067748),(1245,486445391383535689),(1247,17047142519),(1248,968375087236694163),(1249,463906499706937385),(1251,40134926172185),(1252,1031448573240443021),(1253,4362559543),(1254,15369511081),(1255,6174728277),(1257,128655344148651),(1258,12282306724),(1259,138552760615036),(1260,139652271947804),(1261,139648245416020),(1262,69825901404230),(1265,391847256133091353),(1266,74356833941526190025367704),(1267,1582191373794443236556237485244420),(1268,8255144021),(1269,973056536625236998775969464324),(1271,1112510068736827588),(1272,16980344941),(1275,30238247641096),(1277,47832447000584),(1278,572025880072405054),(1279,70125113957525223174881425),(1281,124259244064951),(1282,69827377725500),(1283,531472590490353686),(1284,67626139820100),(1285,563000536661000252),(1290,1139539913710534820),(1291,8560262142083443769413),(1295,9298154428528259072029),(1297,14362787959),(1298,121510733267131),(1301,463922444504834121),(1302,1144019321196298385),(1303,24482445096286304323436550),(1305,2576128491667288936085706539925510),(1308,130307900031163),(1309,69827377856604),(1310,8191327264457341984921),(1315,121509256011858),(1318,1031417784297619619),(1319,4353823444802960932889),(1323,905319193217540233),(1325,70126147164364328548991108),(1326,102265050898493),(1330,50583239729157),(1331,1582191373794258791633498526580740),(1333,1801492083791020062),(1334,1053962173263609884),(1336,79),(1337,184725336031248),(1338,14831771733),(1340,1507365),(1341,140200686084266),(1343,55531042054180),(1344,67703757013528611200942096),(1346,1053962173263904832),(1347,6174711827),(1348,486421747521003537),(1349,382836206641291283),(1350,1582191373794443268086383283216388),(1353,119686534126683053747314694),(1354,69827176489022),(1356,1957996),(1359,69825901084731),(1360,1053962173263822902),(1362,117658348617879),(1363,9076761955752708718744),(1365,9076626847204601176072),(1366,59380406698025),(1367,15034130594),(1369,204807),(1372,2150158272886700134573121592303632),(1373,139103993372892),(1375,572022027821768727),(1376,8523702373),(1377,69827176489054),(1378,108309143937125),(1379,869295894964731967),(1380,1053967671761666148),(1381,1053962173263708200),(1382,391847256401567769),(1383,118780688424810906686865444),(1384,130307900006554),(1387,69826907693103),(1388,2751750152),(1389,8523358267),(1390,16617074145268167293809603641629261828),(1391,193137990638882247014594248710),(1392,572024230804463647),(1393,6778331174),(1394,1058448727910678691),(1395,6376087637),(1396,901221),(1398,35738288857105),(1400,17181941965),(1401,35738154917935),(1402,696387),(1403,7181475881),(1404,1576312102154051614),(1407,141304224292990),(1408,16980344942),(1409,50033483800605),(1412,18444864046566870888793636277804122116),(1415,4575269964072977317916),(1416,8389492795),(1418,118210252169369),(1419,4362313753),(1420,116556755902488),(1421,12953510052),(1422,59380406231075),(1425,51682885672982),(1426,61026049794084),(1427,22541934731281),(1428,35738087563289),(1429,1135035763589218428),(1430,3984839033077979398160),(1431,17594266624019),(1432,531457195313979417),(1433,1157565308879208512),(1434,10847144912193109434376),(1438,55530236485657),(1439,1153061705292898464),(1441,119686534126683053747281926),(1443,7248027665),(1444,101552757562464904969060361),(1445,68727664713805),(1446,15033712668),(1447,11073298440),(1448,8389607483),(1449,1024059),(1450,328801260268757017),(1452,35738154639377),(1454,262469585527588075253608267780),(1457,55531041792005),(1458,572013781484757033),(1459,68723839049753),(1463,68726725247061),(1464,4501537032622934777875),(1465,9076761955202013356184),(1466,250093812170447533423001124868),(1468,4353895519990527082518),(1469,59380809375812),(1470,18144022437896),(1471,10872922196),(1473,819744202421616668),(1475,68726255534121),(1476,633902378211444699010794512454),(1477,391847256132993049),(1478,14499438109751106387972),(1479,56631627276329),(1480,1764762774112797123438590556241924),(1481,255041340828938943801141018628),(1485,22542136057861),(1486,534852968530387125362879660041),(1487,7822288782596716560530),(1488,15704875175),(1490,212947450041573385342862540804),(1498,9445602261633785397393),(1500,314470320990737138909272211462),(1503,2576170576490284032236265043787782),(1504,990910679707459780),(1505,65288783381669163634597926),(1507,531476438915391558),(1509,74356907868128918665347224),(1511,8389140542),(1512,68725584339004),(1513,68726725304412),(1514,20771236167982662500072394989102039046),(1516,1044936279962468485),(1517,1582191373794627758048966672064521),(1518,8389484604),(1519,21103644591356310488466182758950109190),(1521,35738154885167),(1523,68725584134173),(1525,1053962173263577112),(1526,3800421139085892444185),(1529,35665341045682192544636950),(1530,1765480329537863710),(1531,4353895523839958917142),(1532,7247896585),(1534,8560320698774942449828),(1536,1148548759414038623),(1537,572022030775107622),(1538,59380406312996),(1539,59380406591556),(1540,68726658211900),(1542,15369437347),(1546,7248273455),(1548,1044961018638000213),(1550,117655663714311),(1554,68726389776420),(1555,9445602263284059660464),(1559,69827377799233),(1560,828762398336139292),(1561,125355198021660),(1569,633902378211877104504580563101),(1570,680108420758151238),(1571,116561924391109),(1575,68727664844892),(1577,140754468823269),(1578,9076667381809868628134),(1580,60480387555345),(1582,9076667383459068715158),(1583,1144016568389738558),(1584,9371972910221762240575),(1585,120409275457693),(1586,9335038892430503157900),(1587,59380406591561),(1588,55531042054185),(1589,1765455589251022864),(1590,55531041751045),(1591,14160724053),(1593,54429986775078),(1594,906210194015870844047968247847),(1596,12953395363),(1598,83019436843093),(1599,8523669605),(1600,105563989155904),(1604,531454995149824019),(1605,59380540940329),(1606,125905155538984),(1607,7379400247656378327068),(1609,7084410011900531949695),(1611,6088155213235491242012),(1615,125909115117714),(1616,963871486669693014),(1618,463904850170945558),(1619,12818325564),(1620,963870936913879126),(1621,40134926172165),(1623,954856040809250900),(1624,864784048261840960),(1626,123156645060754),(1628,14647039066893768007684),(1633,9371977414924458672254),(1634,68726389776425),(1637,2576175538224595779991507235373062),(1639,4161200135),(1640,6913040425),(1641,69827377504311),(1643,4362584093),(1644,69823350890525),(1645,4353931535042644164655),(1647,79791760610380616759902217),(1650,981887534513750162),(1655,11342651420),(1659,139648849617022),(1661,139649319379070),(1664,4501537032623069241394),(1667,1058467421017628829),(1671,101166412439576),(1673,534943488494844467983945707837240998150148),(1676,138549337751580),(1680,118477608307068424572575750),(1685,64878568857667),(1692,335879),(1695,40134926188569),(1697,7248584771),(1699,8744783631513827106972),(1700,24483552076567813023670276),(1702,563017030409297997)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2482383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24f4012c9111041 0x48e00c864300c7 0x21e400e89cd1041 0x8c4468531121e) (w 0x1ed412787950246 0x18c011412385b2 0xb643da80190c86 0x8c2bc888c8047)) (q (w 0x7402d40238246 0x2fcc349406385ca 0x1c346898b8d01ca 0x28c21187090e0e) (w 0x39458441238b1e 0x2a34086807f0102 0x1fbc248800f0246 0x163c0d587691636))) (q (q (w 0x21e42d885e511fe 0x64031882101b6 0x1e543da883b10ca 0x15644104123849e) (w 0x36c1008879003a 0x184430a88930fde 0x1f4c091860d0c1e 0x1e5416c87b50046)) (q (w 0x1eb2011c3a7049e 0x208453d88930586 0xba449e88090f6a 0x22343e982db05be) (w 0x8c64f8cb5036e 0x8e00980190c86 0x2c6c3f789e71331 0x36c43c801d1042)))) (q (q (q (w 0x72c0e188651076 0x15c10b8257138e 0x23fc21085b10bca 0x48e00c824f0f2a) (w 0x2a040a180e3017d 0x92c45b85fb0bf2 0x13dc5f3864b17ba 0x8b409187b505d2)) (q (w 0x95c210841f149a 0x85c47f85e503c6 0x70c0e681cb111a 0x20ec3b48057138e) (w 0x16c4127879510ca 0x92071c1ab0032 0x93c3ca813d0b46 0x4c07187d3196a))) (q (q (w 0x2734633888c804b 0x36c43c801d1042 0x38c3e980250f6a 0x93c3ca802310aa) (w 0x5ca011c0190b62 0x8c5a640258b8a 0x12d4557887881c7 0x64071802309ee)) (q (w 0xdfc25d84228033 0x14434d402387ca 0x3152071c70d042e 0x189c23641238416) (w 0xc1433a41438652 0xb0e02b83b2849f 0x2f6153839f0179 0x6216cc5bb08bd))))) (q (q (q (q (w 0x1a2400c431b890a 0x6760ce8018867f 0x621a5c6870031 0x132c00c43b38d06) (w 0xfce243801887db 0x6222fc4d10031 0x65c00c419b8336 0x10962128018832f)) (q (w 0x62236c4cd0031 0x132400c4485899e 0x12ee2788018890f 0x62261c4ed0031) (w 0x13cc00c44c789de 0x132e28180188993 0x62266c4fd0031 0x10a400c44cf8a02))) (q (q (w 0x134628280188853 0x62244c4890031 0x120c00c44818902 0x11f623e80188907) (w 0x620d1c1a30031 0x12f400c44d38a16 0x12fe25f8018897b 0x62260c4c10031)) (q (w 0x65400c44d589d6 0x64e0c98018832b 0x620c8c1910031 0x68400c41a5834a) (w 0x13ae28d80188343 0x62276c5110031 0x145c00c44ef8a2a 0x13ce289801889e3)))) (q (q (q (w 0x21b200cc5190031 0xabc00344f987da 0x42e30d810a800f 0x1dba27ec61b0b39) (w 0x185c2f9419f833e 0xb3630e82cc8a03 0x5721c1c31b0705 0x12cc07e415d8c36)) (q (w 0x57e30d815e81fb 0x94a281c15911b9 0x185c35c42538c7a 0x6c618281b08a0b) (w 0xbaa285cc430a6d 0xb743cc42eb8b56 0x144e173833c8a23 0x19e228ac3ed0cb1))) (q (q (w 0x12ec51e45178976 0x146e2d685e28a33 0x2ce27780b309d9 0x252a291c60f0ccd) (w 0x2ba294c209010a 0xef40ed81df01ae 0x5141c383c50786 0xef2057c2090636)) (q (w 0x621dec39f0902 0x102a2acc429034a 0x1c4c37a86fb0732 0x182a2b5ca710e2a) (w 0x10bc08e44a18942 0x168e21483be8b3b 0xa2e2ff828b0ac5 0x5400b800d0d89)))))) (q (q (q (q (q (w 0x17ce2dd85ef950a 0x20743d888d30f21 0x19d6048895e8ce7 0x28ca341c9b70375) (w 0x1a1e57a842f0a82 0x17740ff89c10741 0x79e0da81e68d13 0x279a349ca710d45)) (q (w 0x29c441c46a394e2 0x1ae65388a8c8d5f 0x1bf234dca710d35 0x29c453346c394e2) (w 0x1ace53886b28d8b 0x1ad2041ca710105 0x29c435046b594e2 0x1b7653887028d43))) (q (q (w 0x1a72370ca710df5 0x29c437c469d94e2 0xf3653883cc8df3 0x2b3a37dca711571) (w 0x29c425c46fd94e2 0x1c0e53888e08973 0x79238aca7115b9 0x29c456f41e594e2)) (q (w 0x1da65388b908ecb 0x2d72373ca710dcd 0x29c434c476f94e2 0x1e565388bda8d33) (w 0x2a4a001ca710005 0x29c45ba479994e2 0x1ebe5388bbe8f5b 0x2d0a29fca710a7d)))) (q (q (q (w 0x29c469047b594e2 0x1f5e5388bde8fa7 0x22da3f3ca7117a9 0x29c41c947e994e2) (w 0x16a653885a88727 0x1002092ca710249 0x29c41e7440194e2 0x16e538805a879f)) (q (w 0xfc22d7ca710b5d 0x29c43c743f194e2 0x144653885108f1f 0xbaa05dca710175) (w 0x29c403142eb94e2 0x38e53880e280c7 0x2dfa3f7c09f0ec9 0x200640a87f39a0e))) (q (q (w 0x179402d82590b51 0xb941a281590b62 0x202632984689007 0x228a406c6f10d85) (w 0x210225ec43b097a 0x264407d80290196 0x26ba014c9bf055a 0x68c09080610e9e)) (q (w 0xa2030c0fb0562 0xa6309888b0906 0x68415680fb09ad 0x183430980291116) (w 0x183625f88148053 0x206e25f846d0bdd 0x2a52410c4f90cb1 0x12ec33e48258c62))))) (q (q (q (q (w 0x303439f482d8c4a 0xadc418c0cb01a6 0x20ee0f78d3e9073 0xecc32c8af10c19) (w 0x21061d988208c1b 0x31940a984d91029 0x4f4420833489b3 0x17342b348438672)) (q (w 0x92427982430916 0x220430584a1087e 0x2a442183290532 0x1d5403c8815010e) (w 0xa0c06885a1080e 0x6dc0df865b0cb2 0x8f45d0808b0016 0x21fc1698265045a))) (q (q (w 0x1b416b880505ca 0x2c11d8b7e8017 0x2e16b880505a6 0x201400580a502d9) (w 0xbb41a6400b85ae 0x13643f9815280db 0x2c172887f00da 0xb94420887e8017)) (q (w 0x21c19c8335027a 0x2c631406d8112 0x16ac338400b826a 0x20741f887ea80f3) (w 0x1d8441983190652 0xb3c387867e810f 0xe7c24e408b8cfa 0xe7c2c040a5854e)))) (q (q (q (w 0xcc4264867c8153 0x8f61fe84dc837f 0x1ee2121c2ed133d 0x258c3f582c9055a) (w 0x22043e781cd1396 0x2ca43c88b19106a 0x21fa124c87b0b5a 0x20741248b531042)) (q (w 0x841d780228493 0x8642a485ed17f2 0x1d6a011c5ad039a 0xd441a98265832a) (w 0x8c3e74299856a 0x1fa21a6c299066b 0x21ea093c1270252 0x1c6427341298046))) (q (q (w 0x6c416286d7092e 0x32ba0d8c2790c7a 0x1a1fec283019a 0x19aa203c74f034a) (w 0x2cc41298a9f0362 0xff43d882dd13c6 0x18f430788350f22 0x9e415a82ed1102)) (q (w 0xd343e784070fd6 0x1d6c0d283588363 0xad40d883230e76 0x9241a681290f9e) (w 0x50c31141b190f6 0x30465742498652 0x17942e682830baa 0x16b415582491102))))))) (q (q (q (q (q (q (w 0xcd40d8880510f6 0xc6414c424990f6 0xf943b7846284a7 0x1e442a181c901da) (w 0x147c4b186470b8e 0x137c1648877106a 0x1d8433f867b105a 0xcd62e286150b5a)) (q (w 0xcf4171806d0f61 0x179419a82ed0e86 0x16b4129881d0bda 0x1b63f580230f9e) (w 0xd441a987e30eb5 0x3cc32c4335856a 0x206443f80f38cae 0xad40c787b1066a))) (q (q (w 0x21fc1718820831f 0x207417d8bcf067a 0x1f3c0368881031e 0x201412487eb0046) (w 0x1b643d85ad0362 0x63e27783f70031 0x20520d8cb9d0431 0x5ca124c4bf08da)) (q (w 0xb3a19ac1e30a3a 0x12a4278434d882a 0x125e6068b7e87ef 0x125a26ccb531009) (w 0x12fc32c44978552 0x1b432b85b9102a 0x206226ec65908da 0x137443f85678b62)))) (q (q (q (w 0x16e430645ab8f62 0x14da306c06d0cae 0x192c31b8805010e 0xb243d882e90b62) (w 0x21fa043c5ab1102 0x16ac44080870c1a 0x16ae09e8820810f 0x201418c882d0a15)) (q (w 0x21c2d5887f16a6 0xb9402d450b8592 0x4f4419850b103a 0x16e04385ab10fe) (w 0x2582285c19b012d 0x1fac3c884df086a 0x20e40ce84f10972 0x172420e83e7092e))) (q (q (w 0x19242f285ed103a 0x20cc29a88770206 0x183c2d8813d010a 0x16ac43f86310412) (w 0x16c454c806d010e 0x10d604385ab10fe 0x21c2d584ff10fd 0x15c351810e8c1b)) (q (w 0x1e44210858f0c8f 0x1fac41c83010bda 0x1c3e2d88833092e 0x1c3c40e82e512b9) (w 0x21fc2d8860d0ba2 0x183603680870b56 0x1f3c0ed825517f9 0x220421a88510c1a))))) (q (q (q (q (w 0x16e036808500b6 0x1214260880109b1 0x21c2d5805b10fe 0xa3c18886e680b7) (w 0x17342e787910d46 0xc042f2883917f2 0x2c440f78217003e 0x1d8441984970fd6)) (q (w 0x16c419c805b00da 0x7bc2fd8a4e810f 0x20b43f5864b10ee 0x20e418c8791167e) (w 0x2574440861100da 0xba426c85b100b6 0x1faa043c0870f62 0x50c43b84df12c2))) (q (q (w 0x201439d882d0116 0x25742fc86371102 0x1e443d882e90c96 0x21c0d1819d034a) (w 0x16e2d8805b0c22 0x1b402d89cd0f9d 0x195c2dc824880b7 0x1b402d887f0cb2)) (q (w 0x1b64018bce80b7 0x16c40e84dd10fe 0x174a02dc7611066 0x862043c57501ea) (w 0x10cc3f440498092 0x33dc360844d0356 0x1a3221ac84b0ef2 0x744148485856a)))) (q (q (q (w 0x227a26cccfb0f3a 0x114425484b508b6 0x1e7400e84d90f7a 0x12d40d4445b99f6) (w 0x20a424287bd0353 0x121667d879d003a 0x20a4242833f113d 0x136667d879d003a)) (q (w 0x12041de84cd08e1 0x258a1dec2a7073e 0xdb415a83bd14f2 0x113421686570b42) (w 0x196425489cf1116 0x136422d837510ba 0x33ec3ce801d1052 0x15140e48002877b))) (q (q (w 0x11343d683bd0436 0x212c3bc8a870d82 0xdd442e837d06f2 0x12a432b85a108b6) (w 0x227a1dec4d90cb2 0x11ba1dec3bd090a 0x196457885b9097e 0x121644c845b8cae)) (q (w 0xad41de83f51131 0x33ec3ce801d1052 0x33ec58b879c877b 0x133611d8ce487eb) (w 0x22044ec83f51051 0x37439143f5877a 0xfd415a80cf11f2 0x85a1dec3bd1102)))))) (q (q (q (q (q (w 0x7ac10843f580a2 0xdf42c3854689b3 0x151e606806a89bb 0x48a2bac5d70bcd) (w 0x1e822c3c2af03fe 0x1a7438b40a7814e 0x13f44f184e70b92 0x9e459883050216)) (q (w 0x58c34e8a6a8b57 0x27f433482930b92 0xc2c33445d38c62 0x43c04f87651772) (w 0x1e9c0768349021a 0xddc3d5460d8e7a 0x137c2e4856d0fd2 0x1e9c41289fd0cd2))) (q (q (w 0x1a363188b4b0e7a 0x1b9e08687ef021d 0x180413d868d089d 0x1ecc16882ed0ba6) (w 0x2d2c2d5860d0f46 0x185400e87a70c62 0xb7c3d1460d801e 0x18343de468d91ee)) (q (w 0x183600e87a50d1a 0x101c0ca875b06a1 0x1e157833f000e 0xf4606780dd07a1) (w 0x1d8c3c28c790efd 0x1df2203c0d701ba 0x118a346ccef1a1e 0x153a144c6010512)))) (q (q (q (w 0x7741334601810a 0x1e1415a877e83bb 0x36c3e7426791ce 0x10343c8470f8f3e) (w 0x26c41be83ce881b 0x1cb40d58c0d0f6e 0x185406980cb11e2 0x1e921e7c73d0f4e)) (q (w 0x34c396471785ca 0x32c3cf8c790e33 0x260c57b83ce8edf 0xa0c3db85410386) (w 0x1cb43d88c0d085e 0x32c3b780d301ae 0x12643d843cf856e 0xf3c3d2810901ae))) (q (q (w 0x103c0d789ea879f 0x138457686b51772 0x22942ae825709ca 0xbec26d81c7051e) (w 0x3b439e87a70c2a 0x13e20d7c3cf0efa 0xcfc32c84a9139e 0x1ec20d7c1af0f4a)) (q (w 0x33c06180c50c1a 0xa0c64b81050172 0xa143cf82b511f2 0x1c042af40c38efa) (w 0x17f423184e10972 0x2e1c57b8c0507de 0x245451d80c3039a 0x1e9c22e86150b6e))))) (q (q (q (q (w 0x3b43d281af0f76 0x157a061c3cf0efa 0xf3c3be8615138e 0xc2c59281c6820b) (w 0x71c3ca8218838f 0x1ea427287a7020a 0xa3a082c3cf0efa 0x2fcc3ca820f0616)) (q (w 0x139408281c7821e 0x1e7c3d386150f52 0x3b406187b7139a 0x4163d283cf0efa) (w 0x83e3cf83ab015d 0x44428181c7138d 0x1ec410787ab00ae 0x1edc4e6879f020a))) (q (q (w 0x1e9c30a87a50186 0x334c1e7877d01da 0x2f2061c1af0f76 0x62082c30703f6) (w 0x6be0d081118852 0x12ec0d787471059 0x83e21e8368838f 0x95e0d08193012d)) (q (w 0xf741b585e10ae5 0x74c0ec8991063e 0x125404486230196 0xdae0ff820b0566) (w 0xdac111805f0929 0xa9615981ff054a 0x2de21b5c5051111 0xfbe1cb83ab8c22)))) (q (q (q (w 0x103e03284890241 0x49224ac5f70ac1 0x74c58d412584fe 0x15ce0ec8b1a8933) (w 0x83464688af0e4d 0x32c1528b1b0ae6 0x35c42842a58932 0x126615288170072)) (q (w 0x1c4206ac0d50e3d 0xf542cb88450f8e 0x1c7c526833b13a6 0x88c113804101a6) (w 0x126442e86270566 0x15cc0fc80d48ae7 0x7640e9871e81ab 0x152e02f854a8ae7))) (q (q (w 0x21742a5857301a9 0x285442d40d58932 0x274c1ea838f16a6 0xcec02087ff149a) (w 0x1c7c0fc8509044e 0x152c06a857301a6 0x32c159849910ba 0x7e6241851881ab)) (q (w 0x482113cb151951 0x17e02f84998342 0x103c0bc803f1479 0x7fc02f84d7012e) (w 0xacc241899103fa 0x89c654862d01f6 0x17fc2fb82c480bf 0x89e3708bf482f3)))))))) (q (q (q (q (q (q (q (w 0x1b72159c54115ce 0xc9c62f42c58db2 0x135e156891d05da 0x4842a884890069) (w 0x85c0e680471132 0x113c1b681930422 0x1814105842f03ce 0xa74150888b03c6)) (q (w 0x3dc04884d7162a 0x276c156891d0fb6 0x2c62048c2ad123a 0x24407bc10901ae) (w 0x64e0e18a7e8123 0x212c1cd86fd0de5 0x168432d889e83cf 0x273c64584a9096a))) (q (q (w 0x6d42c889911116 0xab40688cf70f7a 0x10a26bc7db053b 0x137421a40438a76) (w 0x79c1e383cb095a 0x34401987bd0086 0x281c5a78395008e 0x135c07080fb1116)) (q (w 0x70c29d84470052 0xa63ed819310ba 0x1f6c01481170539 0x25c52b84988053) (w 0x3112019c29b04d2 0x6842d18121072a 0x1982021c09714ae 0x75c67b40298052)))) (q (q (q (w 0x276c01488990cc2 0x3ee1d081728053 0x45e2dd85b90029 0x27fa0c9c3b30cb1) (w 0xabc18e874f0eb6 0x79e23e88088343 0x492115c5790455 0x1be038806f04f2)) (q (w 0xb3437080eb17e9 0x3ae1cb87cb08ca 0x412019c4890065 0x27943ae41058436) (w 0x10e430382ab01ae 0x9a623e8bc0824b 0x27742a183a90bc5 0x145214dc51f0b9a))) (q (q (w 0x86c0d0429d867e 0x5a41db41a183fe 0x5ac1a841699302 0x6bc27d84ea82d7) (w 0xc7c18e874f016a 0x1224030835306b2 0x22f402140618346 0x10e21784890112)) (q (w 0x199c334830d09cd 0x6be30a88c88113 0x1b0a18ec4df09e5 0xb321d4c6330c6a) (w 0x147c2eb43b789be 0x1d4a1e3c54316f6 0x166c0b943cb91ae 0x64e22f8192886b))))) (q (q (q (q (w 0x8aa24cc01d1631 0x1962115c2b900ca 0x337c10b44d788be 0x139e17c829289bb) (w 0x162227dc2f719b5 0xc6c25e45098b16 0x2e2c1448294897b 0x42c24785aa8513)) (q (w 0x20b42ac873a8a33 0xb3a2a5c4810976 0x11c43048173040a 0x2bc42df4573854e) (w 0x162e04685898cae 0x17b22c8c6990529 0x18f4127459b8842 0x16ae31688fa849f))) (q (q (w 0x178a306c4df09e1 0x8c3ed46618b66 0x80421a8a4c8ccf 0xe341ee83a1006a) (w 0x153c2a9892d070e 0x10e421e843b0666 0x142a1c6c6090c0e 0x11f42cf44358322)) (q (w 0x1e4423e87928a17 0x1d1e23e88c68db3 0x1d3e34b80f10d35 0x28b4215871b0add) (w 0x13bc1a9801908da 0xcfc15d81a30906 0x299441e86968adf 0x146434d849309f2)))) (q (q (q (w 0x107c210818909e2 0x18f42d685ed083a 0x137c56b833f060a 0x39430a8b310216) (w 0x112c2cf418992a2 0x12a427c84d306ea 0x124e21c850a8897 0x168432e844b0311)) (q (w 0x1eac24987b118ce 0x1df414881e30ad2 0x13f426f85c50ade 0x1cf415f810b153e) (w 0x197c13c86150f4e 0x1e8406187b3060a 0x1d6a0c4c33f000e 0x112e1a983590646))) (q (q (w 0x9941a881a50e75 0x112e15a82658896 0x112a249c0cf1159 0x1edc0c487bd0d0a) (w 0x62410e87ba8313 0x23e424941898f6e 0x68c19f83528897 0x2e2451544d3856e)) (q (w 0xaa27ec61d072e 0x300a015c68903fe 0x1b9a0f4c52703d2 0x3162285c4b50622) (w 0xbe434087030b8a 0x2f7409b8bd105da 0xb940a88bcf068a 0xb941a245198b62)))))) (q (q (q (q (q (w 0xbe400e8a2e8adf 0xd1419e806d0bda 0x54417285b107e2 0x100e05184028b3f) (w 0x56e0ad81571149 0x18fa24ac6110929 0x117c536463f8a4a 0x11b4283465d9656)) (q (w 0x7443b45078cba 0x743cb465d8f26 0x3400a83668d13 0x10ec451473b802e) (w 0x1a641bd87028edf 0xec0be86c1150e 0x2a4096437b83d6 0x234153859302e6))) (q (q (w 0x1c0e1f6865a8153 0xa0a3dcc2e905b5 0x40c3cd47c78612 0x28cc3eb866a8207) (w 0x1f2e307841f0842 0x1e023ebc1d30a1d 0xa0c17182ab12d6 0x8c3bf87d7081a)) (q (w 0x17ca206c427088e 0x1ddc1c6843b0b72 0x1df22f9c0850bba 0x17cc3c080db19b2) (w 0x109c20687970672 0x16843e585ec8be7 0x26c32d85f705fa 0x18641cb840b0a02)))) (q (q (q (w 0x1b641d0878b0be6 0x1ce43c3847d0636 0x109c1f684470c1e 0x17cc40483a08137) (w 0x17bc3b785e50b9a 0xce42d085b90b76 0x109c1f6840d0f2e 0x109c1f6865b0136)) (q (w 0xbf618d88a28137 0x353204dc09b0205 0x265a081c3791412 0x1e6a206c1df0412) (w 0x11b45f5442789fe 0x76c1c24501897e 0x19646298500870b 0x6860d085de8be7))) (q (q (w 0x1e742efc09b0f09 0x99a30cc3b3067e 0x9e430146d9839a 0x1f2e30c86b08edf) (w 0x17cc3cb86d90505 0x1b6604d81c30c32 0x86c0f18ae30efd 0xa9c1cf853502e6)) (q (w 0x164c2ca89630f16 0x140432b85ad18ce 0x196430c85f30f2e 0x18643e587930db2) (w 0x33c01184068db3 0x17cc3cb86d90f22 0x1e4a203c6190136 0x1c043c5854b139e))))) (q (q (q (q (w 0x1dfc13382648db3 0x1e4a132c3390db2 0x1f2e31286d98b3a 0x1f2c33c84bb0db1) (w 0x1e0c4e587808db3 0x1e1433d8a390c4e 0x1e44280859304ca 0x168432c84a90a2a)) (q (w 0x1e742f987970cae 0x1b623e5c619080e 0x9943c287cb05da 0x14043c8877d0b26) (w 0x64c3cb85a10952 0x17cc32b86590a2a 0x99630c84070f3a 0x19a4012c1e30049))) (q (q (w 0x2d941cf84079212 0x1a843854501860a 0x99421345f38846 0x34fc00f8ba4884f) (w 0x150425686fa8c33 0x186236ccb27089a 0x6bc2b28527007a 0x7bc30a8c891a56)) (q (w 0xecc02d403d884e 0x7bc07686bc835f 0x20e201ec427007a 0x1aa4539442781ae) (w 0x10642f583ad09ba 0x4240f786150aca 0xf60f78217007a 0x134a090c0c10241)))) (q (q (q (w 0xbbc49a43ad85da 0x1df407687b28833 0xd2c06b805a8a4f 0x209c1d985148acb) (w 0x2cca2b2c565103a 0xeb44c6461991d2 0x12245e143ad84f2 0x222451582b710b6)) (q (w 0x159426f81a3075a 0x12ec30a829501c2 0x24245a986190cfe 0xf42e289c303de) (w 0xeb613c898d05da 0xb0410881490725 0x155c16e86030c82 0x3bc21785090946))) (q (q (w 0x12ec1d68813103e 0x186433f84df0aca 0x24244e1803d0b8a 0x263417682851312) (w 0x18540f78279052a 0x134c44f414996a6 0x24240a484190583 0x9e44c682ed03de)) (q (w 0x186426b414996a6 0x155e20c87a5104e 0x26345a98149075a 0x270c0f7890904f2) (w 0x270c0a485570582 0x9e44c682ed1212 0x4aa0a4cb5303de 0xcfc434819d11b6))))))) (q (q (q (q (q (q (w 0x4aa160c89f0f7a 0xeb60ce845f1206 0xeb403ac0750f35 0x186433f84bb0a4e) (w 0x20b440f42c18582 0x1e1420c80ed0c32 0x20dc07143ad85da 0x26741328c8901da)) (q (w 0x18541428989052a 0x12ec03a84bb04f2 0xa5448486190cfe 0x25d203ac61504f2) (w 0x2c0c228848506f2 0x16c2378583164e 0x145457884a9097e 0x1e7444f833f0cb2))) (q (q (w 0x5241d682c100ea 0xf42e2820d16a6 0x24244ce89c3057e 0xbb430a81ef052a) (w 0x1d613c898d0606 0x1bfa04fc09f042d 0x173401e41498c72 0x89403280408583)) (q (w 0x59411340418446 0x9b40c24225867a 0x136c1ca864e8607 0x27ec0258694875b) (w 0x9ec13e839b0de6 0x9ee076855f140e 0xc3a20cc34b0a95 0xe643d4866502ca)))) (q (q (q (w 0x742ff82790ac6 0x59612c86e30de6 0x59414a80e901c5 0x32240e5869504b2) (w 0xe62071c1c503de 0x31cc147856301da 0x71434a86f301c6 0x8440f78c890396)) (q (w 0x18540f7803d1076 0x5961ce840281c7 0x71602b89fb1356 0x145a12cc33f09ad) (w 0x160420b428f8c4a 0xb6e17282da861f 0x8de1208b11046d 0x168a120c41907b1))) (q (q (w 0x13cc1cf80a5047a 0x295c21484df01a2 0xc5420a83170cd6 0x842052c1a305da) (w 0xd4c26581b1066a 0x68c15b80a50ae6 0x24aa052c39f054e 0x6c61898c5502d6)) (q (w 0x208a11ec4e109c5 0x187c42d43158d12 0x1b943b143359112 0x1fd419a879a8733) (w 0x540068398866b 0x100e18a887a87b3 0x1f7c3f5801d0f01 0x4943bd875c882f))))) (q (q (q (q (w 0x12fc54244198416 0x114632c8af118a6 0x21421ecc01707b1 0x21fa242c78b003a) (w 0x1fb2265c79b003a 0x3c427344d780be 0x115e22b855089b7 0x95a270c3130229)) (q (w 0x33443db425784da 0x26d40e1891089c7 0x138e3db84e30f3e 0xb043d044e7939a) (w 0x289418c83130f7a 0x19646298af114da 0xc4c15482a28a2f 0x1a143de82c10f42))) (q (q (w 0x138c273879f0a2e 0x11d446a87bc8547 0x1d44e6879e88eb 0x168424d84750f42) (w 0x314c32b8af114da 0x1e8c271833f0cb2 0xc641a942a38546 0x68c2d88b110f46)) (q (w 0x11d61a582a30f76 0x1df43d3873d01c5 0x2d4c3d1447588ea 0x1eec23a879f04a6) (w 0x1e82129c34b0546 0x94e1a582530ebe 0x1e7c3d080e30ef9 0x94c15a82a9056e)))) (q (q (q (w 0x94e3de87a70e7a 0x11d660680cb0e31 0xa8e15185b10f75 0x94e15188d504a5) (w 0x1c5a151c163044d 0xcc4c844e384a6 0xab402f8091162a 0x189425d85188067)) (q (w 0x1e9c39e80390f7a 0x1df422e80330f42 0xce12987a5003a 0x1e943d3873d0b3d) (w 0xe43de409184a6 0x2443d081f909cf 0x743be8033007e 0x89a019c2530f4a))) (q (q (w 0x2f440b184b10c66 0x28ac50386510c96 0x18443d387ab191e 0x94c3d280390b62) (w 0x2c8c2e28c008123 0x24cc0f180e1092a 0x22d432587a30676 0x1e9401c87bd0b62)) (q (w 0x1df415682e504a6 0x1ecc12987a5003a 0x27c1a241638066 0xf40f784fb0d6a) (w 0x944207409f8c22 0x38404f879f0572 0x136c37082271646 0x2f4425885fb0c66)))))) (q (q (q (q (q (w 0x138c04886510c96 0x1ecc0b187a1079e 0x18443d3873d0066 0x94c3d2801d0efa) (w 0x10c04b40338b62 0x24631381be8087 0x13aa04fc4df18f9 0x130c2838a6d084a)) (q (w 0x189c19785db0cfa 0x13aa0b1c7bb0766 0x295c21485a3148e 0x10bc1288163012e) (w 0x12240e387b3008a 0xecc048801d0efa 0xcc3dd80390f7a 0x2c3a048c2530f4a))) (q (q (w 0x10bc16684fd0a4a 0x1eac01f81f90f66 0x1e8431383b30122 0xcc3dd801d0efa) (w 0x94c3d280390f7a 0x141c6298d468123 0x196432b8af1097e 0x270c3d181638f76)) (q (w 0x1ef41d980910f3e 0x1eec12987a50072 0xae434640918066 0x743be8091037f) (w 0x1df2048c2530f4a 0x94c3d2801d037e 0x127c2cb8a6c837f 0xb3c32c865715e2)))) (q (q (q (w 0xbec3de83b305a2 0x1e8c01987bb05da 0x71e12987a51386 0xd0c4ab81570315) (w 0x2e343668ca5003a 0x7bc00f8217131a 0x1e7c3d3873d038e 0x1e920abc2530f4a)) (q (w 0xecc0a141c794ba 0x2440e380390f7a 0x94c3d280330f76 0xce0df81570f42) (w 0x34c3748ca70229 0x743be87a10196 0x272c01980390f7a 0x10a048ca5d0f46))) (q (q (w 0x278c3d5877d056e 0x1ecc51182790e02 0x1e8417683230f3e 0x15f43db8189051e) (w 0x141c62985930af6 0x1a142ad8643097e 0x251c32c85a10066 0x31419940438d0a)) (q (w 0x4560428b1b0eee 0x314c57884bf14d9 0x22ec5cf41438cb2 0xcfc1548b1b00c2) (w 0x1ecc153850082af 0x1eac0ab87a10186 0x141c04681cd14fe 0xcc2238659097e))))) (q (q (q (q (w 0x1ef431e860f0c86 0x6243cf87b70086 0x1e943d1833f0286 0x139c3d240438122) (w 0x190c0b1833f0766 0x30c3d940438086 0x24616482a70f7a 0x50e5c385b717a5)) (q (w 0x29e20b1c60d13f9 0x2943cf4189856e 0x2243d985c5020a 0x1cb427087a10186) (w 0x18c4019844701a6 0xe243d2860f0f76 0x1bf438984890086 0xdf43d680b90f4e))) (q (q (w 0x1eac0c485490a8a 0x11d425587b718ce 0x1e945a58649056e 0x16c439e83890c62) (w 0x10c3dd8b530f46 0xc641a58536814b 0x1eec5a987a30313 0x6fe01982c90086)) (q (w 0x62c03f85d718b1 0xf340ac86cf0e5e 0x2f745e783450d3a 0x16c41728bd1026e) (w 0x71c0df87a4838f 0x1e9c3be80a50f7a 0x29602187bb0066 0x9f4072850b0ba5)))) (q (q (q (w 0x2d2c25587e9037f 0x28ec061815f0b92 0x163c0c487bd0c62 0x1854048830109fe) (w 0xad4154879f0f42 0x16c401987a70e7a 0x29400e87a50f46 0x7e602187bb16a6)) (q (w 0x1b0c00e81bf0e19 0x6fe25586311696 0x12041cf821b142d 0x1edc63387ab0452) (w 0x10740df879f139a 0x13fc2f685c90ba2 0x1e9401987a70e7a 0x16c451d860f003a))) (q (q (w 0x1ecc02187bb014a 0x1be438242518186 0xfd469f84230b92 0x1e7c0f188ff0bca) (w 0x1e84105858718aa 0x28ec5a584ab04a2 0x16c401987a70c62 0x29400e87a503f2)) (q (w 0x10c3dd8b530f46 0x1ef4164818883f3 0x29400e87a503f2 0x1eec0198b530f46) (w 0x112c3d840338086 0x8c3db40438066 0x1df406e86e5181a 0xcc3d880d7019e))))))))) (q (q (q (q (q (q (q (q (w 0x374372850e814b 0x1e920fcc0d7019e 0x10e021879f014a 0xf242c2837f078d) (w 0x29cc05785d70f6e 0x2cd402b804b0f56 0x1bbc36a872f0e0a 0x1f4c3da80830d66)) (q (w 0xbcc156877d16b2 0xcf457987a105ea 0x1ec439e83450cde 0x183c56b40838066) (w 0xcc23487b0814b 0xaac3cf4251860e 0xb5c4e580830f42 0x8c0a287b68107))) (q (q (w 0x8040b9879f0742 0x30c3d0820b0556 0x1ec4420895b0f7a 0x196c3d983070066) (w 0x10c04187a304a2 0x66426641458f4a 0x1ec43dd8145012a 0x1e9404187a30066)) (q (w 0x1b2021c0430026 0x20e01987a70e7a 0x1e82021c7a50086 0x10c0fc40918122) (w 0x10e01987b10f4a 0x15603f80551669 0x2102048c20b0121 0x173458040958066)))) (q (q (q (w 0xcc27c80950f7a 0xa8c23240438086 0x10c04187ba812b 0x1a8438e40438f4a) (w 0xcc24987b08107 0x6244c587a2828b 0x1e8c16f80430122 0x62604880430312)) (q (w 0xccc0618b1b0f41 0x11a430587b3087a 0x24401987b10086 0x2460c487bd010a) (w 0xc6404584af0289 0x17942e687bd0696 0x10c2d88b110f46 0xa74021408b8122))) (q (q (w 0x22c3dd80330f62 0x1ec415a844a8117 0x88a021c0430066 0x8c3cf409184d6) (w 0x22c3db80330086 0x1cac1bd8cb88067 0x175c0388ae30432 0x1794544824d164a)) (q (w 0x2e3c0e6802314fe 0xcc6a3881105ba 0x12a42c183d51096 0xef43ed85a10cb2) (w 0x10e32b8c531132 0x10c46d81551101 0x1f6c2d086590952 0x314c44c8657077a))))) (q (q (q (q (w 0x2c7417f81f48087 0x7345718b2515ee 0x258c2f2808b8b5a 0x108a061c5ad039a) (w 0x78c2f6821317f2 0x20443708c550e0e 0x2c4425884ab06ea 0x2bdc0a1820b0a92)) (q (w 0x212c0e68cc50b6e 0x5120a1c89f0552 0x16c46068547029a 0x227c15481431132) (w 0x51622380228287 0x1aaa0c4c3bd0fb6 0x15245fc85d706fa 0x73400e85ad15d2))) (q (q (w 0x260c10c81eb15ee 0xa43fb83a70422 0x624440801d0f3a 0x22641de87db039a) (w 0x6660ce80328313 0x142a0cec2591051 0x136462781e50d46 0xdf4068879d0d1e)) (q (w 0x1fdc4df884b0ef2 0x17fc0e68549163a 0x227c2db8aad0bee 0x6761de87db033a) (w 0x6740f5c3bd0ccd 0x30a0cec1891132 0xef43ed819d050a 0x55c0a140c39132)))) (q (q (q (w 0x62441483bd0fb6 0x26520abc4470186 0x6762db82e9096a 0x7d61de87db039a) (w 0x2bc425f80430b7d 0x227c19f86590cae 0xcc0ab87f703ea 0x22640c488290186)) (q (w 0x30e0f588988087 0x23bc3ed40438086 0x21740618375077a 0x116c021c8990086) (w 0x36c58b80328187 0x20a400e888102af 0x33c39141898f3a 0x9ec44541eb83be))) (q (q (w 0x30c19f818883eb 0x6260658cc28187 0x30c109c043056e 0x30c0c48042849b) (w 0x1c40e582448313 0x1ad41678695045a 0x237c5f182ed05f2 0x21a454382e319ae)) (q (w 0x1c642587790952 0x13cc66b82ed095d 0x34408d811f0066 0x11bc20e80090e46) (w 0x196c4f885bb0bda 0x34c18080711576 0x62402189cb1022 0x20a401487f70fb6)))))) (q (q (q (q (q (w 0x1c606183bd049a 0x1c444080d70185 0x212c3bc80e280e3 0x7d2061c3bd0fb6) (w 0x212c3bc83a70482 0x1fdc1de87db0086 0x7140c6411b937e 0x1a7c00286f70d9e)) (q (w 0x26ac4fb80e90b1e 0x46c42e80571332 0x1ac44081ab0186 0xcc425877901b6) (w 0x1fdc1de87db0f3a 0x18c41440058672 0x1c444f879d1096 0x50c24b4005800a))) (q (q (w 0x1c402183bd0fb6 0x20a400e806c80d7 0x1de43ce800500d6 0xcc038889f1096) (w 0x7aa002c03301a2 0x50c4408283181a 0xef43ed80430552 0x7bc63a404380e2)) (q (w 0x1b8438687291912 0x2f745f386af0bca 0x26fc17485b107d6 0x84c3ce80430fee) (w 0x1c444f884b0ef2 0x10e00283bd0fb6 0x20a4425877907e1 0x14038889f0086)))) (q (q (q (w 0xa45b3879c80d7 0x10c414806b0fee 0xef4038889f000a 0xa65fc8692800b) (w 0x2f8c2d482f90a25 0x1ae0cb80328087 0xca038c3790f59 0xe43f540c381b6)) (q (w 0x128c41b411b8fbe 0x11b44bf411f86be 0x197440f4143897e 0x63624288168313) (w 0x65e25f846d1509 0x7163e1801d0f9d 0x21ea0f5c3ed0491 0x1fc20fac8230932))) (q (q (w 0x84e40588850ee2 0x1faa116c4c71195 0xd4a120c87701da 0x132c4134245856e) (w 0x2cc21584ec8493 0x13541e584a6849b 0x182431e840684a3 0x10ec3bb42538c0e)) (q (w 0x14c40eb890e84b3 0x1bc0a5851084f7 0x36c43d406f84f2 0x52e2e484fe81b7) (w 0x221213ec4bf1a8d 0x78c05482a3939e 0xb046a3880b1212 0xa7443d813d041a))))) (q (q (q (q (w 0x16fc32c84bf0952 0x2a619f865715e2 0x2a4002828f0545 0x2bc425485bf0b26) (w 0x21ec19f86590cae 0x18c51740a9853a 0x54417c88ff0086 0x1db441f8345067a)) (q (w 0xc52021c89705ca 0x18e01980db01a2 0x195a06dc33905c6 0xecc32c8af104fa) (w 0x318419e41938326 0x10c06d82850326 0xcfc32c404386e6 0x64e021882301b7))) (q (q (w 0x64c22f80a90065 0x1c9a054c0431046 0x64e06980cb18f2 0x2dfa13ec4bb0009) (w 0x234c13240138026 0x4c01982e30196 0x77c018401390fe 0x117c672823b0e7e)) (q (w 0x19ca018c81b097e 0xce401982e301a6 0x8ec15680de8477 0x4c0198cd90fd6) (w 0x30340ef839881bf 0x4c06f88310506 0x2c6538c6281bf 0x2aec2dd881501be)))) (q (q (q (w 0xce400980310cb6 0x21fc56d88050017 0xf941f485488027 0x4e00981288063) (w 0xbb417d80fd0fd5 0x2b6c40280130f9e 0x31cc1788b8c81bf 0x24c0f940fd8522)) (q (w 0x1f4c3da86d501fa 0x31fc15585d10fd6 0xb8c01983fd0bca 0x1d842d6833d0686) (w 0x26c06f860f1066 0x4e00987cf106a 0x2014009800b10f5 0x16a005c87f15b6))) (q (q (w 0x190c32f83390d16 0x1d84036400b8016 0x140d7887f1066 0x34401940138016) (w 0x3463a180048127 0xa8206fc3ff0b81 0x3f615481bb02d6 0x12094c3b30009)) (q (w 0x10d4019416b8986 0x177422e83a0835f 0xde42f9423b80be 0x26ec2a185ed02fe) (w 0xa3e28f85ad068a 0x3ea144c0ed0511 0xe1207dc085015e 0x4c40e42a38af2))))))) (q (q (q (q (q (q (w 0xbc601c801285af 0x1d6206dc4bf01b5 0x20e416b42f3841e 0x8ae0ed822a85eb) (w 0x6c217cc0850819 0xabc0d041b18552 0x576186815c8343 0xa2a11ac5a70469)) (q (w 0x18c4334428b8bea 0x1861588060855f 0x140a0f4c61703d1 0x2c40f842ff8c36) (w 0xae11d802a83e3 0x56a081c4b10205 0xd8c392415b82b2 0xa263108288860f))) (q (q (w 0x157a044c61b0111 0x2acc37343158c42 0xace57a82b28677 0x39a001c5fd0005) (w 0x187407540e788ce 0x8f631d823c81d7 0x121a1c47f119d 0x189400243638c4e)) (q (w 0xb26164800486e7 0x12194c3290009 0xc64002431f863e 0xdee1d280048633) (w 0x12198c3310009 0xc84002432f865e 0xc8e19180048643 0x12196c32d0009)))) (q (q (q (w 0xe8c002432b8656 0xd2e1a5800486ff 0x121c2c4c90009 0x19ec00243898cfe) (w 0xe9633e80048747 0x121d9c6790009 0x197c2f040058d02 0x4632f8010877b)) (q (w 0xca19bc65f066d 0x4c401941338266 0x53e0a780328263 0xca09ac1350065) (w 0x36401940cd819a 0xf1e260803281b3 0xca1e4c45f0065 0x644019419b8336))) (q (q (w 0xce0a980328323 0x1ea09cc13d0271 0x4f40d3407b827a 0x9f4515881e827b) (w 0x102c075415389be 0x22a440f40eb872e 0x26ea0d3c395073e 0xc0c1d243cb8b5a)) (q (w 0x33439b43038766 0x324c0b543cf81b2 0x8b61e384a7045a 0xf1e0b9827d0741) (w 0xf5630580c905a1 0xf9602b8b7d1355 0x207a1f4c3290009 0x5c409c43eb93f6))))) (q (q (q (q (w 0x137c070856c82e3 0x2b84597869687eb 0xc42118b2d0e12 0x2b8c4c38993163a) (w 0x1a3c5b185ad14fe 0x1d4a1fec1cd0c1e 0x11f41b9827d0686 0xba406143438872)) (q (w 0x17ec205c913080f 0x1e34411440d93c6 0x22ec01783fa8857 0xf6454244358506) (w 0xc8c190809687b3 0x15441dc8a5a8647 0x10e651d88268773 0x112e3ec803d0fe9))) (q (q (w 0x10e62ef801d0871 0x28e222dc2c90745 0xdcc3a3445d8632 0x254166445f84fa) (w 0x18d4309839706e2 0xeca04ac5f90c66 0x4021b8c27d06e6 0xe240ba83d9063e)) (q (w 0xdcc238847b0906 0x40600a873b04fa 0x10e3f880431045 0x4a1ecc2e50ca1) (w 0x11be04d8467803a 0x1e6a22cc459188d 0x55c178447181ae 0x275a04dc0f70136)))) (q (q (q (w 0x30343c440f791f2 0x32c15c847581a6 0x11d6065847488f7 0x11fe44b847b0fb1) (w 0x239412e8c0d0301 0x60615282bb0456 0xac46348475112d 0xe82115c2a50fb2)) (q (w 0x17041bf808f06e2 0xaee04282c90c02 0x203a23ac5930b7d 0x9f41d2416182c2) (w 0x124e1718092890b 0x10bc4d182ed0239 0x216a08ec05f06c6 0x16b40fd8c670cda))) (q (q (w 0x2f8c23d8897051e 0x4743fa8345030e 0x21fc06987890eea 0xae406584110926) (w 0x47604980d705e2 0x184c30a805f0fe9 0x61e2d68c6680bf 0xb4202846b09e5)) (q (w 0x25c214819f00f6 0x6043ad804103ee 0x194207810501f2 0xb624181a30572) (w 0x216c4798187112d 0x34c3c48093005a 0x32c20880d710fe 0x11fa020c11d104e)))))) (q (q (q (q (q (w 0xd2c10d85cd0a36 0x13cc27783c3083a 0x41c5038177072a 0x1224032840f01c2) (w 0x68c152805f041a 0x273444b405f9112 0xdb402f885b1362 0x10bc4e7844f0952)) (q (w 0x35c43f80411112 0x47441380cb0572 0xc7c1b183a28083 0xca403b83e880f7) (w 0x3e6197829e80ef 0x1c9a031c33900c5 0xa82083c1d903a6 0x1e5a08ec3630652))) (q (q (w 0x5de03180d7162e 0x4a4150809f0749 0xd8c009899f05da 0x5dc20182ad03ea) (w 0x90c58a409f8672 0x5dc201809f110a 0xbbc66b409f8672 0x27e031809f0fe2)) (q (w 0x202c02183290965 0x5dc0fa8403013e 0x4dc113409f8672 0xd1431a863302fe) (w 0x3844428b230c9a 0xab4194811d162a 0x100c171883f0086 0x225c25a833903ea)))) (q (q (q (w 0x18c0bb8013013e 0x27c44b84b504e6 0x18c17181770026 0xc64566880a8027) (w 0x5a41a9404385da 0x202a031c313184e 0x208c2d880631622 0xd34405409f8026)) (q (w 0x2c42d88b11036e 0xa641a8835303c2 0xa0c01780131046 0x6944be860c8163) (w 0xb4c18c842913fa 0x202c42b8415062e 0x208c2d88b11138e 0x6dc17686150026))) (q (q (w 0xbc0e1820d03c2 0x27c3f880b10506 0xdcc021888482d3 0xba443d84b5140a) (w 0x23e40838c33019e 0xa0c05881690faa 0x27c3f880131046 0x2c60d28bb48087)) (q (w 0x41e3188b511015 0xd6425480b502c5 0x41c20a81a5105e 0xbb430a80131046) (w 0x202a04fc09f0fe2 0x27c18c810796a6 0xe8a04fc0131046 0x1ccc2d882e912ba))))) (q (q (q (q (w 0xd441a986750332 0x208c021809f0532 0xd8c07e40438026 0x1854527409f863e) (w 0x58e174864a81fb 0x208c02185670695 0x28c34341698026 0x6fc35c80ed1646)) (q (w 0x57c0a588ff0b1e 0x16c4324883f0eda 0x25a051c6150c62 0x1f52098c7730262) (w 0x30cc0d580a311f2 0x5a4061887b0696 0x5de02180131046 0x4c4118313020d))) (q (q (w 0x6062e684fe820f 0x82c0dd82011865 0x5dc3f881070302 0x4c41180430696) (w 0x1c74044404382d2 0x22631886a11996 0x41e19d8ae10219 0x5a602887950b21)) (q (w 0xaa43f883010145 0x208c02182b50faa 0x101c32540a38026 0x21ec0bbc6310b62) (w 0x208c1a580a38146 0x7bc144419f8026 0xe8c26f88850592 0x67c051838906e2)))) (q (q (q (w 0x1fc42d885e50b8a 0x10c15a87d50552 0xb220cfc0131046 0xe2416783a50836) (w 0x23143b28b9a834b 0x794070834310f6 0x1db4598899d0526 0x185415a87d5107e)) (q (w 0x278c44283230132 0xbb418c880b04f2 0x10c15487f1033e 0x10e05180131046) (w 0x28e02180930f2d 0x1e5c06b86bb10f5 0x30ca021c0a30086 0x28e009882318f2))) (q (q (w 0x4aa0cfc6470e29 0x10d4095c3c90332 0x18c10681090a2a 0x10c44b833f0552) (w 0x98a0dbc0131046 0xe841768581152a 0x1e5c4c884d300c2 0x18f40f081b5036e)) (q (w 0x18c04f802f1016 0x208c19f82a91636 0x83402188970026 0x6de1e48658836b) (w 0x1fc402180a9112d 0xb140f940a9836a 0x9fc05281491606 0xf4443d8a951212)))))))) (q (q (q (q (q (q (w 0xbb463c883f07c6 0x18f400387f10c2a 0x202c16e80b10646 0xcfc15a829901e6) (w 0x4c4118043112e 0x29605487d50146 0xa9c4d3801b0e4d 0x2a54254821300de)) (q (w 0x29456485950cb2 0x31e406d883f0eda 0x1fc40c9879705da 0x2c4191863d000e) (w 0xa64079880b05ba 0x10c44b833f056a 0x1f5405180131046 0x225c19f86570152))) (q (q (w 0x4e00988230086 0x14d2021c3190745 0xb3a037c5950b26 0xcb404b40a38632) (w 0xdd426240a584da 0x64e09481b68153 0x184c4b18b1d01cd 0x6d606c839881cf)) (q (w 0x142a0dfc2650f35 0x84459281e50d8a 0x22c5b186150d1e 0x16dc4b18079180a) (w 0x74e01181cd09fe 0x1e1400988130e9a 0x64c41341d98126 0x4a428a41d983b2)))) (q (q (q (w 0x6fc00e802283eb 0x764049801305b6 0x1dfc06181c483b3 0xe920ecc09303b2) (w 0x9f41b884ef04ae 0xe4403c41f78252 0xb5c0ec84b50026 0x253a109c013028a)) (q (w 0x90e086844d01c2 0x2ce27780b30279 0x16403f80a10ae9 0x1bf202cc6a50e52) (w 0x152401080590d5a 0x26e4645821915ee 0x42403fc5ad039a 0x31ac2f340a19026))) (q (q (w 0xc540458b270dfa 0x322c4dc89cf095a 0x26cc1bc85ad180a 0x5d4059408b839a) (w 0xe941bf8473032e 0x9f41b8839f0902 0x205c164808b103e 0x28413289b91916)) (q (w 0x4a42d681cd1026 0x22c28a82d68117 0x76410988270252 0x12d4498408b8026) (w 0x10942df40a185ce 0x335c17683a28167 0x2ba44b185c50592 0x76400981cd0b5a))))) (q (q (q (q (w 0x7403f413d8116 0x4f409480a1108e 0x4c16b808b03b2 0x4f625b85b48117) (w 0x22e04581450025 0x76416b84b507b1 0x4c2db808b0f86 0x1d043e2806c82eb)) (q (w 0x5d404587c3088e 0xdc44e787d082eb 0x19642df84a90b26 0x4a416b865715e2) (w 0x145404581750fb2 0x22c0ba87d90252 0xb4413e80c68117 0x3e60fe80f8818f))) (q (q (w 0x230a0bac2e905d5 0xe54070840f09a2 0x122426f8bc708c6 0x22a0ecc42f00ca) (w 0x2941d241fd9142 0x29613e837306e2 0xcac00282610121 0x209c09484a48123)) (q (w 0x66c08842138f1a 0x29458887f88223 0x29613e84810222 0x66c21483f70c91) (w 0xcb44f180970bf6 0x137c0d282ed0656 0x16dc58887a90ff2 0x209c2db80a5103e)))) (q (q (q (w 0x1f7c16b8213102e 0x6dc00981fd0f0a 0x72431a87e8814b 0x19c427a864906fa) (w 0x40c2db8a870d92 0x171406880048223 0xdcc20e84290bc6 0x3a401440d184fa)) (q (w 0x434089851f114e 0x13cc110817b034e 0x83413e848101a2 0x2ba2014c615102e) (w 0xcec11382218b96 0x207c07687a90692 0x8a41b6837d0052 0x8c408884a90956))) (q (q (w 0x4a441385b70206 0x84c409874d014a 0x22c3c287df05ae 0x5d2014c1fd0026) (w 0x1bea088c2131026 0xdfc3d68183114e 0x2a1c36082430b06 0x5f43a684a9032e)) (q (w 0xdc432c827d06e6 0x13c2113c7df0902 0x5ec2c186550166 0x43426f82b30952) (w 0x3b421787a9139e 0x84c40b8227103e 0x301c1be837902fa 0x7f43c287df0b5a)))))) (q (q (q (q (q (w 0x209c059c1290026 0xb5c00980290222 0x11c65880908053 0x5b408980970266) (w 0x13cc0bd81910336 0xdcc13e848101a2 0xacc110833a808f 0x207c07687a90692)) (q (w 0x12a41148449008e 0x205c58887f916de 0x1e143ef82d70426 0x16dc014808b03fa) (w 0x204c41381750026 0xa600982d70426 0xa409480b30149 0x11e061802985ae))) (q (q (w 0x25407e8c1503e5 0x72436a881f081a 0x264c1d484a904d2 0x4f4328836d0bf6) (w 0x204c17584611226 0x24641382e90b6e 0x1e14045820d0026 0x11c01481fd0fbe)) (q (w 0x25428a8028812b 0x2540948090812b 0x4c3ef8029008e 0x7f43c2808b041a) (w 0x11e1b180f88053 0xaac048c8630239 0x8c204ac2310652 0x9f41b182ab00ee)))) (q (q (q (w 0x7f4014808b012a 0x29d440f40958326 0xf2c0ff8aa6814b 0x31f42ea40b38556) (w 0x182c062844481a3 0x2dcc26f80d10c52 0x17a427840c586c6 0x25c10d81ff0852)) (q (w 0xe941d983310cee 0xf4c0598817018a 0xaac02380a50caa 0x6a44138363103e) (w 0x7f4014809505ae 0x280a023c0130116 0x12a40cb859918de 0x6a4413804706e2))) (q (q (w 0xa4009809505ae 0x2ac3a58222814b 0xfe44e084f11962 0x164c33b85bf03fe) (w 0x25c15580a50caa 0xdc41d2826d0662 0x6a4413804704fa 0xd8c045801305ae)) (q (w 0x1f1a023c0950052 0xa404580a58556 0x29416b4047808e 0x4a441385b7029a) (w 0x4c0148095008e 0xbdc29e40298116 0x28404940478bda 0x22c02080290026))))) (q (q (q (q (w 0x72411b409585ae 0xe6c04e8c250496 0x56c36f84a30fce 0x15bc1e686f5044a) (w 0x5442008c0917a2 0x1ce43c387810206 0x6fc05482e50b6e 0xca4048409d803a)) (q (w 0xaac48986370f06 0x22c172865d013a 0x4c16b801d037e 0xd12048c029012a) (w 0x7419e83f1008e 0x1e1c3c082e50b6e 0x11e00e81bf0e72 0x6fc03b821d0f05))) (q (q (w 0x9f402382ab003a 0x4c04a809106e6 0x11e01482d70116 0x23f203bcc6710a5) (w 0x7413280771362 0xae465040778b5a 0xbb4147845a8123 0xb8c2ce8be311be)) (q (w 0x13aa04acae90b8a 0x307404a806b0792 0x107403b84890122 0x99409486150bda) (w 0x1f92035c5ad003a 0xb3406a40779362 0x137c59180e10baa 0x10bc03b83630766)))) (q (q (q (w 0xe24171834080ef 0x76404984890032 0x10742e282b900ee 0x135c30985ed15d2) (w 0x74132812900d6 0x4c01485ad05ae 0xf22035c08b008e 0xe940fb82ed19ae)) (q (w 0x1ac1b9827d0906 0x74023812904ca 0x35c023c02905ae 0x111c036802880d7) (w 0x1ce43c3879b008e 0x30c023406b80d6 0x7d4014806b162e 0xc641224029808e))) (q (q (w 0x5ac21e8138808f 0xe9430582d1070a 0xdfc1d1406b8696 0xa5c02c40778592) (w 0x12ac37e821915ee 0x260c0e685b700f2 0x7342db87910e02 0x4c04980c30f0e)) (w 0xb3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1062975417483559014),(1,2089298664070815554711518296719364),(2,1108016365116571774),(3,139101174423721),(4,14698373267),(5,116556756058177),(6,128657491853445),(7,8389353557),(8,1112506767919538279),(9,1867876),(10,128657491853459),(11,128657491853475),(12,1153043564894748832),(14,5704785945),(15,2751774725),(17,6778683433),(18,9076816006639986196519),(19,382846103252606981),(20,15302393982),(21,74357387415906546045231206),(22,35727302755265820937677144802618015773),(24,55530773651492),(25,990879889287643164),(26,128106527785063),(27,24483551959483569500528649),(28,8523522113),(30,60480052191273),(31,13423403111),(32,138549807751292),(33,9445840982102460817534),(34,14362927207),(35,9445602263282448801918),(36,22542404427781),(42,10847144922639006769169),(44,68913420860520630508027928),(45,17181605972),(47,2810193379058675078589014717768770968502632533),(48,1153032018478948505),(49,1153027620029792439),(51,756693258285949060),(52,574464631308560197744541761668),(53,609134811496397596393246539805),(54,562996137339396102),(55,8744815164408538407014),(56,250093812170479054772102021124),(57,90067814630125091353280541),(58,56628808704041),(59,1153050709974827110),(61,1153052359444062334),(63,38084889943005963294580760),(65,1580788759987879942),(66,15369789542),(67,8449433037409784758374),(68,172884213408900694457424730875060306444294),(70,15772442726),(71,9076870068534930620518),(73,1253404),(75,11678236816),(77,1040449),(79,140750441865342),(81,106115422830718),(82,959372286028488768),(83,869295895366516764),(87,125908377215078),(88,1153027619828342929),(93,4686035991409321271351),(94,8560307181928007909478),(97,1744924),(99,8228103643618199396478),(100,117661972979867),(102,1204252),(108,1089564),(109,16980336833),(111,138554371817669),(113,31132976098837046600343558),(115,147018765920054129874801847500164043055108),(117,20937734512989414723542169513846390809),(121,9445872482560706568376),(123,1135024216435138684),(125,74357719587920756698562662),(128,633897239834439900610678063230),(130,968384432145981542),(131,314473646569704693076458676246),(133,69825297080375),(138,125907034890342),(139,1139541013222342803),(140,37555072413775955084939704092934979686),(141,954868686333665334),(143,117654053101635),(144,7969822190145161552008),(145,7121285486749557244006),(146,117112149827753),(147,2150123604822501335320604474130436),(148,17249050750),(149,626461740068122968796972417052),(150,9076870068534930358374),(152,869297544097824796),(153,102814740275228),(154,120409073868828),(155,68725181620284),(157,1071984267951915110),(159,172880391391568124506847047286924408569860),(160,382851050518061083),(161,1139539363417997398),(162,14295015465),(163,314469414296372427937391181830),(164,69826908086334),(165,8523849835),(166,68726725189661),(167,10403029020),(169,67404698560750064560054336),(170,486444291267928105),(171,14294720537),(174,69822679605275),(175,69822679736361),(176,9297996782744185086015),(177,68727664902173),(178,12027736550504518656017),(180,160624244433294611387716967714889582845956),(183,70125113998062017867710609),(184,981889732530290717),(185,9076870065234516426854),(187,14295228541),(188,445890451997155354),(190,30238650376217),(192,8523849831),(194,131407344418919),(195,6778691657),(196,963886881375977558),(198,954873085051469896),(199,1153043564894724256),(202,12953329823),(203,1139539363417817152),(204,12953329692),(206,563005484463063069),(207,1115152966898530887810996612748424208424419332),(208,905329640255856742),(209,12953329817),(210,1153043563149746302),(211,4077257088502414569080298731397145),(214,135255299866726),(215,11678261276),(216,1153056757490606263),(217,56628808589347),(218,729666712316157980),(219,17181941788),(220,125909316288644),(221,1107991623957405862),(222,463924643527991334),(223,10201563160),(226,954868685393428505),(227,311998672595297419729609916440),(232,531470389923471398),(233,311998672558318362088148508678),(238,1031448572972048517),(242,2393487760056462351299445629517828),(243,120960709206118),(244,69825900912675),(245,139103926198356),(248,534854781291855232991612780689),(249,10847144907794660253730),(250,16980287614),(252,14295515201),(253,92919941062758),(255,100616656707686),(256,100616522457190),(257,100617059360870),(258,100067035119783),(259,819750800968704103),(260,128108474212454),(261,16577388646),(263,117112149655684),(266,2324537473809044938760),(269,128106594902118),(276,68726255427652),(277,76169447903176942663934025),(278,542281212896936340338020401180),(279,563009332753956893),(282,69826169815099),(284,8338770590665645785251),(285,8449509606301105332326),(286,609136625364445078293096095826),(288,7896161326729886113815),(292,1135023667216056444),(294,9445732885817342918856),(295,74357498213433237096063031),(296,544759813944153051127484956824),(297,522470543092505875709088456759),(298,128108473950310),(300,1017933926604660838),(306,16979787800),(307,101709120864280),(308,120960709206212),(315,138551351525437),(317,1044961021927170211),(318,14967038078),(319,571991241563529251),(320,4501537032622934810643),(324,423386197419933721),(325,463909248217538583),(332,140750441922729),(333,572016533216993353),(334,16980287681),(337,1031448573240746153),(339,16577650790),(343,572025880072536126),(349,5192920850440774525467582748672102),(352,69825901027369),(353,360328107062009881),(355,837769594772832323),(356,16576921702),(363,14228652116),(364,1139536613565079654),(368,101552757562481948473139225),(376,14228119617),(377,990910679572824196),(378,125908309712980),(380,125907571351654),(382,1031445275242807497),(383,69822679621663),(384,3691323427),(385,9445840979905383219303),(387,262474119626695481120495026180),(388,117110874611776),(391,71939498883188589514219622),(392,4228112409),(396,106115691405438),(397,14564368585),(398,990910679237263455),(399,106115691372670),(400,106115691307134),(401,106115691053182),(402,842273747377504358),(404,105015911309438),(409,125908242702482),(410,623986464710698409397213519913),(411,7047494005754975993983),(413,2361390423512235319318),(415,17249050817),(417,118211795402878),(421,17248559230),(429,89070240825411),(433,16577388670),(434,108312768168068),(435,109412279795844),(436,116009349562500),(437,623986464120407088894239891529),(440,140753462026366),(441,16577650814),(445,131403384602726),(447,131407411134566),(448,97926681079912863791128601),(449,9335106463470901149897),(450,14966579326),(452,1153052361390276734),(454,8707894644217726034088),(455,954875284611965060),(456,1026926279431553061),(457,262470491963644306756775067654),(461,179227241021511),(462,179227241136199),(463,118210990497894),(464,14362935495),(465,1153056760510529662),(466,1153056759436787838),(468,1783494180170465346),(469,463918595072901142),(470,70122383470058209267867673),(474,7969961829224621981798),(475,1004359347591594057),(476,574473397570495104068541816964),(477,1031442525658071142),(478,131407344418943),(480,1941614),(482,1031441426146426982),(483,609138438753606899682188968038),(484,16980353052),(486,1824016129241743426),(487,105563988426780),(489,15906668763),(490,9076816015442857935035),(491,1031445275377049801),(493,120407396073604),(494,129203489095812),(496,8634067138275356352716),(498,40134926131225),(500,9076870063034755113086),(501,7896071189864206508040),(502,16980353237),(503,463918595274227734),(505,14564368537),(506,7933045818124619472919),(509,954846693685231645),(510,38387121397909620588224518),(516,1067482317256614032),(517,117106377965669),(519,7416419872882147139734),(520,1135000025904070780),(521,32644797307509454141587462),(522,106115691405456),(523,954868686333870134),(524,117110270664806),(529,1513254010118275088),(530,14027432137),(531,125907034644564),(532,14027399313),(533,8412580057465192259648),(536,1062975419631042662),(538,8412670161898903371805),(540,76169410870062912071499861),(545,135255098613907),(549,9297978760649094578279),(552,1153060608197263424),(555,8560320698775278100644),(556,121509726716101),(558,1067482317256614014),(559,118211795796094),(563,14227611673),(564,124259244089446),(566,16980353229),(567,116558434132033),(568,138552760303640),(570,131407546187980),(571,7969961824275611672678),(572,138549337989244),(574,14564384981),(576,14564384969),(577,14564384921),(578,1153056758967025790),(579,14832804045),(580,14564270233),(584,5704917069),(590,9076793500193768792262),(592,135255098646747),(604,32039965719555534158839836),(606,125908779966665),(607,16980353243),(615,14967087265),(617,139101174481049),(622,9740205152634352631824),(628,69218936178212807294337126),(629,1153042465383121056),(631,1153043565163249824),(635,8389361693),(639,1024110),(642,6789226047682825085001),(644,531485786106380338),(646,8523653167),(650,17181941973),(657,69827176546398),(660,1062975420436652134),(661,14905446649199623692322),(662,855784545454309478),(665,1062977070777794662),(666,8781695138458540515430),(668,135255635476684),(671,572024778345955356),(672,5704925261),(682,131407344443495),(684,9445732883617312940177),(691,8523849757),(692,8781618563517892575334),(693,869069574690450234974570872898),(696,94019519832167),(699,125908175741030),(703,7896035226495378194534),(707,869297544702009446),(708,140754468815076),(709,1153060608130441318),(710,135255702519910),(711,2751668229),(717,7248355345),(721,7969898772232433442952),(722,609136625364764877852272533606),(725,1031442526262190243),(727,22065331425905233539309572),(734,68726255222843),(737,74355948511321450781786215),(746,100616656568422),(747,13503584176538450182190),(748,1031432078150107238),(751,105563317854232),(759,9335106463470297022591),(785,104465886945382),(789,9076870068531105128550),(791,71939646556238516089069670),(799,7181492283),(802,8117522257818525302825),(807,574464024742419781414476505113),(809,1022438076189417574),(816,7382630477),(817,121509256028245),(826,11879645343),(833,9076667383459067797540),(835,314468810017979611402234626054),(839,22542404493329),(840,14351864145614343290884),(842,14499438098204019703812),(843,14647012050793696116740),(844,163424709428498568361369796612),(845,1783450743219552262),(846,1806001730732261442),(847,15089733908562725355524),(848,1841997538375368710),(849,163424709612943488351884935172),(851,3252489),(856,140754467610709),(858,1765436344710070278),(859,14499618279578013556770),(861,8389304349),(863,25692736069540179337207812),(872,135250803048580),(874,3252519),(876,262468981027640645361804222489),(877,3219755),(878,1837526928123854914),(880,1769972933713297474),(885,89070240825351),(888,3252549),(892,1751958535203815490),(897,16980476117),(903,92364614205468),(904,1062975419295498403),(909,77378373727303969975492752),(911,900808995714924616),(912,756693807639068712),(921,131403519107230),(922,963859390498111574),(923,864780198695960640),(925,128657491853511),(935,14456693229382109350876470473903882244),(936,819744202422255670),(938,141303285129407),(945,729666712316706840),(946,19344510362924130330869766),(947,990910679573217442),(948,215421515808933400127878594564),(949,125908377215145),(951,4501537032622733484087),(952,572004985391734809),(964,1134996176338190460),(966,68726255427657),(967,163424709612943490551042342916),(972,14610114065644726231046),(980,423386199433338905),(982,30529029805961730265759748),(983,314473947251642101741538902022),(988,68726255067165),(998,69827377668125),(1012,262470491963644302907209203716),(1022,837758600931737658),(1030,1463728159052103746),(1047,8523849820),(1053,463910897484898329),(1073,963874786412527767),(1079,35666521794946491247411209),(1104,105564458917952),(1107,56631425949743),(1108,4353823461296977666073),(1109,391858252256043033),(1113,1053962173263970376),(1118,13221142610),(1129,35738154672153),(1135,35738154672145),(1140,141304223744064),(1144,5839167556),(1146,138550947848221),(1149,135255299866787),(1151,1024080),(1156,69822948237350),(1161,68727664844860),(1168,4362338333),(1173,9076667381809868628118),(1174,1053968221517553861),(1184,129757943210147),(1185,1134990673343651864),(1192,69822948237334),(1198,69827377856572),(1201,59380540940324),(1205,69823350931511),(1207,8560320698775009304709),(1212,12953354393),(1215,1053962173935091798),(1219,827472),(1220,100063477383175),(1225,67627213692964),(1228,40134926082070),(1232,40134322102289),(1235,135255098581139),(1237,40134926139417),(1244,486444290798067748),(1251,40134926172185),(1252,1031448573240443021),(1253,4362559543),(1254,15369511081),(1255,6174728277),(1258,12282306724),(1265,391847256133091353),(1268,8255144021),(1271,1112510068736827588),(1272,16980344941),(1275,30238247641096),(1277,47832447000584),(1278,572025880072405054),(1283,531472590490353686),(1285,563000536661000252),(1295,9298154428528259072029),(1308,130307900031163),(1309,69827377856604),(1325,70126147164364328548991108),(1337,184725336031248),(1338,14831771733),(1340,1507365),(1343,55531042054180),(1347,6174711827),(1349,382836206641291283),(1354,69827176489022),(1360,1053962173263822902),(1362,117658348617879),(1363,9076761955752708718744),(1365,9076626847204601176072),(1369,204807),(1373,139103993372892),(1375,572022027821768727),(1376,8523702373),(1377,69827176489054),(1378,108309143937125),(1379,869295894964731967),(1381,1053962173263708200),(1382,391847256401567769),(1384,130307900006554),(1387,69826907693103),(1388,2751750152),(1394,1058448727910678691),(1395,6376087637),(1396,901221),(1400,17181941965),(1402,696387),(1404,1576312102154051614),(1407,141304224292990),(1408,16980344942),(1409,50033483800605),(1416,8389492795),(1418,118210252169369),(1419,4362313753),(1421,12953510052),(1425,51682885672982),(1427,22541934731281),(1429,1135035763589218428),(1432,531457195313979417),(1434,10847144912193109434376),(1438,55530236485657),(1443,7248027665),(1444,101552757562464904969060361),(1445,68727664713805),(1449,1024059),(1450,328801260268757017),(1459,68723839049753),(1463,68726725247061),(1464,4501537032622934777875),(1473,819744202421616668),(1478,14499438109751106387972),(1481,255041340828938943801141018628),(1500,314470320990737138909272211462),(1509,74356907868128918665347224),(1511,8389140542),(1512,68725584339004),(1516,1044936279962468485),(1518,8389484604),(1521,35738154885167),(1526,3800421139085892444185),(1531,4353895523839958917142),(1532,7247896585),(1534,8560320698774942449828),(1538,59380406312996),(1539,59380406591556),(1542,15369437347),(1548,1044961018638000213),(1550,117655663714311),(1559,69827377799233),(1560,828762398336139292),(1577,140754468823269),(1582,9076667383459068715158),(1587,59380406591561),(1590,55531041751045),(1596,12953395363),(1599,8523669605),(1600,105563989155904),(1604,531454995149824019),(1606,125905155538984),(1621,40134926172165),(1623,954856040809250900),(1639,4161200135),(1640,6913040425),(1641,69827377504311),(1643,4362584093),(1664,4501537032623069241394),(1676,138549337751580),(1692,335879),(1695,40134926188569),(1697,7248584771),(1700,24483552076567813023670276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2482383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7341a5819d00b5 0x1640098029028a 0xba42de87c080b3 0x1dfc0d18093008e) (w 0xa41a5801300b2 0x211c03f887e80b3 0x1f6400981bf0126 0x1640df80d700b2)) (q (w 0x4c3dc809280b3 0xc7c158835280f3 0xd2c0d180790f7e 0x27a03cc0590052) (w 0x1e43c0807f8696 0x21fa03cc0590052 0x216a045c0d71646 0xfcc244887f0456))) (q (q (w 0x6426f808a8123 0x38404b80b50122 0x2c5462e825d1112 0xd5c1b186750376) (w 0xd2c18f82b10346 0x16403c81bf0fea 0x1d240e940198052 0x2c4419c83190ff6)) (q (w 0x2ba42e283a30b6e 0x16dc1a589630592 0x4c00c8029039a 0x118c2fc840a80b3) (w 0x3b430a87a90f9e 0x1e626f827d0fa2 0x2c443e083190349 0xa41a580790b6e)))) (q (q (q (w 0x27c3df40798026 0xa41a5805900f2 0xd0c43f40598032 0xa4c0e78c6d01c2) (w 0x9e44f1888903ca 0xc64191880f0132 0x1e630a884705da 0x2cf42a285fd01cd)) (q (w 0x22240e685ad0b1e 0x4c42384df04fa 0x22e00c80590fb2 0x171422582c90749) (w 0xd2c3fa80790712 0x73434140798fb2 0x1e418f83630fb2 0x6402c808b0026))) (q (q (w 0x65439940198052 0x6202cc35306a2 0x1e0a03cc029056a 0x1e4058408b96a6) (w 0xa419180190696 0x2461b9848480f3 0xa6204ac0b10645 0xa400c834b00f2)) (q (w 0xdc40aa87d08033 0x12a44e785bf0b26 0x196402d8af10b5a 0xd2c00985150cae) (w 0x50a03cc0190052 0x2bc423a409d939e 0xad403c409f8cae 0x133c32c40a18052))))) (q (q (q (q (w 0xd2c1a980590712 0x1e41a580b10646 0x6601480190142 0x2fda014c0cd0369) (w 0x3641ee405981da 0x171427f4079819a 0xc0a050c2c90086 0x26243d640a98936)) (q (w 0x2ae60285450be2 0x1fa4363812f1515 0x94c1fa40b38d3a 0x2d6182810b12a2) (w 0x3160e189d50721 0x3da068c63d0edd 0x30bc00940d5856a 0x9ac1de40e78032))) (q (q (w 0x3de29a806f017a 0x86c19f80190cae 0xaa4030843481f3 0x97c19b40fd867e) (w 0xadc26983590cea 0x18ba081c33f0346 0x27f433484df0b8a 0x3cc269410b8c62)) (q (w 0x40e19f82b70206 0x6400985210469 0x2fe40108d48821b 0x6463f80128043) (w 0x110402e83688223 0xe7c08281190786 0x82089c21b0902 0x261c10c85490062)))) (q (q (q (w 0x642d6802307fa 0x1d42010c013039a 0x31e43f580cf01ba 0x26c45087c28063) (w 0x147408941198032 0x15242a2899306da 0x6430780130b5a 0xdb402e83c2823b)) (q (w 0x2f2c603844106d2 0x16b42408105054e 0x17610d8013050a 0x193c097c6650bc9) (w 0x69c02e881f0f52 0x205c2d681110436 0x4640df809b0f86 0x17600980190c1e))) (q (q (w 0x4e61348ac503cd 0xe0c1de86070259 0xbcc0fd823915ca 0x196c1e9830901ba) (w 0x4443fc821b0ca6 0xfb409c881f0ee2 0x6fc02e82d70636 0x205c00985ad0232)) (q (w 0x6404d88270f86 0x16b4062896280bb 0x31600c809b0026 0x15a4046826d0779) (w 0x2a9c046c21b017a 0x31431181ff0416 0x6404d87c30556 0x205c02e87df0232)))))) (q (q (q (q (q (w 0x1c7a02ec0190136 0x32c069871b081e 0xcfc0588c790346 0x31b403840bd856a) (w 0x70c6038b030a8a 0x201c05c8283019a 0x78c5ec40718e6a 0xeb440380711212)) (q (w 0x31e42d6821b01f2 0x333c15a80b1082a 0xa6417680190026 0x1eb2038c33f0b16) (w 0x2c0c2a28c6d07c6 0x163406681c30e76 0x31615384410506 0x4fc06c82dd04fd))) (q (q (w 0x5cc06283670036 0x214c0f180e5054e 0x2b34484895115ae 0x4442c580710ffe) (w 0x2f40df82c7199e 0xa6420a82ed013e 0x16b463c82b50162 0xa1400c860f0026)) (q (w 0x6e02e833f01b6 0x2b4451c81710791 0x162432c8657134e 0xa9c1cf80b50f82) (w 0x162c00c80db0c1e 0x1ac43e84071867e 0x6c3e4811100e2 0x16a00dc05d067e)))) (q (q (q (w 0xcfc00d8071853a 0x12a402f401b80ba 0x222460389cf06da 0x48423c8411005a) (w 0x24c244806501a6 0x111c15a85ad0346 0xad453c811c805b 0x1ea409783ac80bf)) (q (w 0x44410d805f1112 0x4c2d6802d037e 0x216c3ec805d0032 0x35443f402d8036) (w 0x6c3ec802d0163 0x5e4140401b80ba 0xdf41bc81270fd2 0x43413f8b03180e))) (q (q (w 0x3cc3ee863d05ba 0x1f84618803105da 0xcfc00382990e8a 0x6430780130b5a) (w 0x1e02e82b50036 0x216c3fa81110341 0x1e00d805d000e 0x3f403180610255)) (q (w 0x1efc14e833f0552 0x6c00387c90fb2 0x204c010400780ba 0x6404d80070e9a) (w 0xbc18781e08037 0x40c58d8061013e 0x82016c019067e 0x8340168775108e))))) (q (q (q (q (w 0x6c009800719a2 0xb601d83fc8037 0x6fc01182111a86 0x16b400381cd0036) (w 0x61c003c0190026 0x16b414d401b8026 0x3222017c0190026 0x1a6c34a86d503e6)) (q (w 0x143400940318d6a 0x134018405d8032 0x207c0d589fb00a6 0x30c09c817d0e6e) (w 0x204c3ef80dd019e 0x6c16b83ed0e9a 0x22840df805d005e 0x26c3e185ad104e))) (q (q (w 0x643078013000e 0x1f0c00d82d7014a 0x1c200dc0190136 0x1c00985ad18ce) (w 0x2c2017c01b067e 0x6c01787d918ce 0x6e00380130b5a 0x6c0e68a7f0045)) (q (w 0x1f0a003c013000e 0xed200dc00701ce 0x207c24081130c12 0x105c08380e101da) (w 0x2a92017c5df0c1e 0x17540ff8327011a 0xdb4088802f0c46 0x244c13b805d0452)))) (q (q (q (w 0xb5c178814d102e 0x18c432180130b5a 0x4642058019000e 0x6400386310026) (w 0xbc4215401b8036 0x102c003801905ae 0x1c31880130036 0x244c009401b8032)) (q (w 0xbe00c80070c62 0x1c01782e90125 0x1c656080b280c7 0x236138826f0261) (w 0x52433580990d0d 0xd3a04fc2ed082a 0x17c3c9809f011a 0x17431887390f06))) (q (q (w 0xb7c15a81990222 0x64307802f05d2 0x724038405f800e 0x1c607480e50156) (w 0xdf402f81071566 0x12c46a1805d0452 0x6840538a3b0956 0xbc17482df0222)) (q (w 0x18c430780130b5a 0xad419c8019000e 0x1f940388106805f 0x1ffc02e837d0b0e) (w 0x12c416f81110452 0x53451d89130956 0xbc3ab882b0f16 0x1c19c86310c1e))))))) (q (q (q (q (q (q (w 0xbe00c80130b5a 0x1204085808d158d 0x41a02fc1990436 0x201402e805f0482) (w 0x68432582e905be 0xbc42887910222 0xce4318860f056a 0x6400985ad000e)) (q (w 0x41c03887be805f 0x1f1400d83390552 0x18c448982df029a 0x12ac114837d00ba) (w 0x183c51d87410962 0x4c2d68019000e 0x39453c80aa80bf 0x53419c87bf020e))) (q (q (w 0x12ac114837d00ba 0x18c43078a3b0962 0x1c3e7877f00be 0xbc00c80130b5a) (w 0x168a038c01b00c6 0x80c1a78097015a 0x48c189892b01fe 0x1204153839f00e2)) (q (w 0x1f040a681990f92 0x444318891305be 0x1dfc02f822906da 0x6c031802f0f9e) (w 0x6400985ad000e 0x25c19287be80e3 0x281c04c80e101da 0x1bcc383839b0846)))) (q (q (q (w 0x19d42f68ac10dc2 0x1c43e8809f069e 0x1f04088805d00be 0x66425584b105be) (w 0x1dfc0a68a3b1226 0xbc3e287410f9e 0x18c430780130b5a 0x18c00d8019000e)) (q (w 0x18c42058012805f 0xbe0178019000e 0x319c0668caf0505 0x4c2d6891305d2) (w 0xbc00c80070c62 0x4c205801b056a 0x6e00c80070c62 0x244c174878d0e1d))) (q (q (w 0x18c4009802f0036 0x82003c019000e 0x16b40038d430e72 0x84200dc0630026) (w 0x350c0e68023005a 0x4c2d68019000e 0x1e444dc801a8033 0x7342d680630032)) (q (w 0x1c0a28013000e 0x7e439b40078026 0x1e3c02980308027 0x3bc3a7401982fa) (w 0x8606e82f28037 0x8e3a68813028d 0xb6307853f020d 0x10544fe84290639))))) (q (q (q (q (w 0x574545402f85da 0x29a018c7e90166 0x14e3ef8781056e 0x1b4c35a80511669) (w 0x29c15a87be80a3 0x13e02783b080bb 0x11a202fc53b000d 0xaea031c007010a)) (q (w 0x9540ed85510716 0x1c600380af010a 0x1f02035c31900d5 0x1c4035864b0c6e) (w 0xb241a585b105d2 0x1c04280c30ace 0xec5a3876480e3 0xc3401b8217042a))) (q (q (w 0xee26f8288806f 0x1192046c05713f5 0xe6c0258169086e 0x12e0768999021e) (w 0x2d4c2c785af0ffd 0x214164806b015e 0x2d4c3ee409f800e 0xb24035809f014b)) (q (w 0x1c404280c30ace 0x334c3df4071800e 0x16840b1409f8f86 0x27c0ed80010186) (w 0x207a04fc0070c62 0x2364b58817011a 0x18c0468b670fbd 0x27c06182e9015e)))) (q (q (q (w 0x1702046c00700e2 0x1544047838b06fe 0x21412a81db0002 0x79a047c0070592) (w 0x15441d0838b08b2 0x21412a81db011e 0x1f0a047c007015e 0x23e174808f11a6)) (q (w 0x205c02b806307d5 0x234c00387df015e 0x23406182e9011e 0x11643b3407180e2) (w 0xe2c22b81fb08aa 0xad42a883c500d2 0x21412a896f03b6 0x72c2d74069800e))) (q (q (w 0x1f6406187f5138e 0x42403480af10b6 0x55c4134069800e 0x1a034c07100d2) (w 0x12a427b4071939a 0x1e0c03580c2811b 0xb2404285b11622 0x1a40bb80d7000e)) (q (w 0x1e1439c806c811f 0x1a404780d7088e 0x3232034c06908e2 0x23e58d8007019e) (w 0x1a04fc579000d 0x76c00340a7870e 0x2b629780068157 0x1a057c531000d)))))) (q (q (q (q (q (w 0x153c00340b18aa6 0x2d62a680068167 0x1a062c5bb000d 0x77c00340d583ae) (w 0x39e0ea800681cb 0x1a079c551000d 0x25bc00340f98b72 0x3fe02f852a81fb)) (q (w 0xe02084c05f0d6d 0x2aec003410b80be 0x4466068006821b 0x1a089c9c9000d) (w 0xf5c00341199832 0x4864968006823b 0x1a091ca5b000d 0x323400341279282))) (q (q (w 0x4b65fe80068257 0x1a097c76b000d 0xccc00341318e22 0x4f62ec80068273) (w 0x1a09fc3bb000d 0x824003414389d2 0x51e2188006828b 0x1a0a6c533000d)) (q (w 0x40034085810a 0x54612a80068003 0x1a0aac2d9000d 0x21c003415b83ba) (w 0x58e25e8006810f 0x1a0b4c2f5000d 0x314c003416b871a 0x5c6294800682db)))) (q (q (q (w 0x1a0bac1ad000d 0x45c003417991f6 0x5ee17c8006822f 0x1a015c02b000d) (w 0xa8c003418785fa 0x64e21380068323 0x1a0cac05f060d 0x454003419b88a2)) (q (w 0x67613d8006822b 0x1a0d0c23b000d 0x16ac00340fb81f6 0x6a615d8006834f) (w 0x1a02fc05f033d 0xee4003419f8aee 0x1e0dc8006835b 0x6d60bd820f033d))) (q (q (w 0x2aac02b8b530ffd 0x30c042806b0116 0x35c10582a9011e 0xc7c0dd8201036a) (w 0x1ae034820b02ee 0x6740bd80cf0f11 0x15c555408b828a 0x22c42d84710373)) (q (w 0x1ac04782a90416 0x6740da406b80d2 0x33c009408b828a 0x962047c0dd0027) (w 0xaac015419d810a 0x218c296402b8416 0x3ec1bd823f0652 0x5c090848704d2))))) (q (q (q (q (w 0x3540e0819d0416 0x3ea0cec201010a 0x82c0ce837f08d2 0x5dc04780850402) (w 0x55c3cd40fb81ae 0x1ac07d80d7104e 0x18c41b406980d2 0x1e1c1b0835f1156)) (q (w 0x2d543e240638fc2 0x31e4067836480d7 0x10ec23e825081f7 0x5dc086812082ef) (w 0xf82090c3ed04d2 0x58c18d815501f2 0x193a0b8c3ed02e2 0xe84429881705f6))) (q (q (w 0x6ac0268018833b 0x30c009830b021e 0x207c3a680ed0c9e 0x3f407d819d02ae) (w 0x2141068151027a 0x660b883a10c1e 0x99400c82bd0505 0x1a414e81710242)) (q (w 0x640ab87de8033 0x66034829d04ca 0x6406a80e50025 0x1a2009c069053a) (w 0x4e031801303ea 0x4c20c816b033d 0x3e412c85388033 0x82c0428019018a)))) (q (q (q (w 0x20ac015806a8033 0x1e1c1ae835f0116 0x4c00c801300d2 0x31407c85388027) (w 0x4e06b80128033 0x13606280f90bdd 0x196c08680c50a71 0xe7c2d2814680c7)) (q (w 0x1a61538085028a 0x1ae042814501ed 0x1c82000c0ab0001 0x22e08880cb01a6) (w 0x1a2062c2f1104d 0x14d41ea406b80d6 0x23c4037888881ef 0x3cc1b683ff0b82))) (q (q (w 0x1be0a280850166 0x4fa07cc6630299 0xc6405183d5040a 0x28e1648013010a) (w 0x3541bf80df01e5 0x2140a1853500d2 0x10fc0ba4069828a 0xc2c19d40df854e)) (q (w 0x3b43d483ad09ca 0x22418582ae81f7 0x3a408340899772 0x2d2c19c80890102) (w 0x166c51d84ab0c62 0xddc02740818b62 0x3e00787e8809f 0x207a03bc32300ed)))))))) (q (q (q (q (q (q (q (w 0x177c1e780fb020a 0x5444ae82e51142 0x4c16b80010b42 0x5440098085025a) (w 0x4c038811b0156 0x3a603882d68113 0x168407484b51475 0x22604480130002)) (q (w 0x22400980710189 0x123c01b89fc8113 0x23fc0a583e70972 0x2c41985b1105e) (w 0x4c0af81690f22 0x2e00987cf0c1e 0x53c0bd81ad016d 0x10a4017c02f068e))) (q (q (w 0x102451c8ad1025a 0x28ec3e084a90506 0x3cc1ff85c10176 0x66430780850166) (w 0xde3e280130b62 0xdc05bc0cd0255 0x2b44017812c806f 0x4c14184091472)) (q (w 0xbe04280b30332 0x170401780930c89 0x21405980f307fe 0xbe0cc860f0026) (w 0x78c09d80cd06cd 0x70c06a80e50422 0x13fc20e85c5005e 0xdc51d84a911fe)))) (q (q (q (w 0x27ea017c00b0b62 0x20447880ed10de 0x1f1430780930efe 0xc201bc7c90e82) (w 0xc6180858f1566 0x1e2c00783931955 0x3fc5b880310e72 0x183c4bc8af5079a)) (q (w 0x12ac5a986311696 0x3e0a58301105e 0xc638f89c70ec5 0x35407280cd0126) (w 0x51401b800f0386 0x1f0a005c00b005e 0x4441e7400f85e2 0x4c049846f057a))) (q (q (w 0x2d22005c0890016 0x1b5c0288b3500fa 0x1be41e686e10e0a 0x52c27f84ab0ba2) (w 0x14c5a5882f11fe 0x4c3f586310672 0x46c3df87e10e8a 0x159c04480130016)) (q (w 0x27ec0b2805e8017 0x1a7c37b89ab07ca 0x1bc42d805713ee 0x163c0af88470eea) (w 0xbe009887f0602 0x70c34786a30059 0x57c2c78301005e 0xce43fa87d9108e))))) (q (q (q (q (w 0xb6009887f037e 0x26640278ad90d45 0xe74035885b00ae 0x1a8437b804b1112) (w 0xb40af8b2702fa 0x211c3ba860f037e 0x1fd43ec801310fe 0xadc0888478805b)) (q (w 0x2c062802d005f 0x1702005c0130112 0xad40d4816f00ee 0x2ac07983ff0696) (w 0xb60008151010a 0x17041bf862b00f1 0x2ac07983ff0592 0xde0008151010a))) (q (q (w 0xdc25a82e91415 0x21405580f306da 0x2c01682d702a2 0x29d432240378026) (w 0x2c4405187c1100e 0xd2c02d85b100d2 0x1922025c1990026 0x107c4fb86970752)) (q (w 0xc0402b858f0952 0x1d243c1864511fe 0x1ffc3ee87c10ff6 0x12c2d88b530142) (w 0x1aec009834b0332 0x12e009834b00b6 0x444014c029079d 0xdc02582bd009f)))) (q (q (q (w 0x12c16b86bb0016 0xde01b80130016 0xd2c02d86bb0125 0x24c01b404b8026) (w 0xdc02582d70d76 0x92201bc0130016 0xb6009802d0082 0x169444483951151)) (q (w 0x2140a2806f00d2 0x21fc3fa86150592 0x2441ea404b8026 0xb2400980850632) (w 0xdec0b940538696 0xb0c1aa839504ea 0x1a6404c84210646 0x78c029880f1662))) (q (q (w 0x216c02b89f7042e 0xb2404281990096 0x18542c7834b108e 0x14e01687d90fea) (w 0x14c2d7804b10b5 0xb43ec88470b1e 0xbc3cd404b8fea 0x14242eb404b8096)) (q (w 0x185426e8a73050e 0x169c1d785ec80a7 0x113c14686dd042e 0x2e3454380bf095a) (w 0x14c01381410d2e 0x1b6c385873100e6 0x1e6435a86a10d4e 0x335c46f8be302fe)))))) (q (q (q (q (q (w 0x10b404982e31242 0x744e583010c16 0x1f6402588270492 0x1dd442387f5005a) (w 0x2c164803710fe 0x6da005c013010a 0x181c315402d867e 0x39c11c8755045a)) (q (w 0x2409a83db05a2 0x43432c865b0bde 0x56c0aa81510792 0x163c02f4037810a) (w 0x57c0be8b270602 0x1bac016810304ca 0x3400a801706b6 0x2bc40b68acb1542))) (q (q (w 0x6200ac0db067e 0x16c32b80150592 0x4c19f807101b6 0x5ec1fd8036802b) (w 0x4c0428009025a 0x402680ab02a2 0x1dc41538188806f 0x99401b87f9049e)) (q (w 0xe40a880851142 0x54009811b05ae 0x12fc00c40378016 0x110c08b404b8cb2) (w 0xb24094804a80a7 0x60058001006e 0xf6c06a88bd01e5 0x3e408640098012)))) (q (q (q (w 0x21400485ef009a 0x2600982d7085e 0x42435a81cb0091 0x5240778abf032a) (w 0x1fe4182895101a2 0xc0440f842f0012 0x5140aa817b00d6 0x46c0af874d0c1e)) (q (w 0x4c16b80390f86 0x3c40ae81668013 0x2ee4343830d05fe 0x17b42cd85c9083e) (w 0x196c4f8881f0782 0x204c24684bf01be 0x4c16b80390e9a 0x354640403782be))) (q (q (w 0x6fc069838f0162 0x11b41e480270b5e 0x21401b804d0cb6 0x1f0c409811b0c86) (w 0xb5c01c8009102e 0x2c0008013002a 0x4a402586568003 0x600580010592)) (q (w 0x21a004c1c50efd 0x62a005c1a100ca 0xf3436586d700aa 0x2f4409b81590df2) (w 0x5619e834517ba 0x44406680d90da1 0x2a9a013c20b0552 0x7fc01582ab027e))))) (q (q (q (q (w 0x1f4211402b8416 0x1be4370870500a2 0x23fc2f2814b0ba2 0x2d2c2d884390956) (w 0x1d344098285074e 0xac007863108de 0x9c16b82490bbe 0xf9401140378026)) (q (w 0x20bc2d8859b0956 0x3c01b818d1696 0x9242ef86310056 0x4c237802705ae) (w 0x3da007c0930002 0x1fe427f83290b8a 0x4105808516a6 0x71a011c1450026))) (q (q (w 0xb5c011801d0f0e 0x4007807f0492 0xf1c1f440238026 0x85c2e287f903c6) (w 0x1e1402b84ff16a6 0x240c6820b010a 0x9e000802b0026 0x744a187870029)) (q (w 0x24011818d004e 0xac03f82d70492 0x3c00082850026 0x11dc3c4400f8126) (w 0x5609f84810402 0x1a4437c8233048d 0x3cc37685a10386 0x15041b6810b016a)))) (q (q (q (w 0x2142c7823d11e2 0x1e6c3ec88470eea 0x21fc2178145074e 0x304495401d8026) (w 0x1e2405c801d11ea 0x5ec00a857f1112 0x159c01582a90416 0x540dc885a802b)) (q (w 0xaa42b3879b0fb2 0x92200ac02b0416 0x4c00a82d70f9a 0x16c2d8822e802b) (w 0x5400982e90696 0x8e35d82d6803b 0x4007801d0026 0x5ec0608788803b))) (q (q (w 0xaa414f82010542 0x216a013c20b063e 0xa8407080271332 0x1e6c3ec82a9063e) (w 0xac00a801d0492 0x3c000820b0026 0x1f340098168802b 0x80407a86d0803b)) (q (w 0x7418f81bb18ba 0x8c069820b005e 0x4443c4401d8026 0x7406982ad0196) (w 0x3e000800f002a 0x4e2005c00b0055 0x5605a80f300a6 0x76009844f05ad))))))) (q (q (q (q (q (q (w 0xab406581390505 0x541b6801c8047 0x4541058085028a 0x4007819f085a) (w 0x85c1d08024802b 0x18c32d80df0782 0x240c680570792 0x82c042809304ca)) (q (w 0x760058013022a 0x70c5dc83c10161 0x2c9c22689c7095a 0x113c1b6836f07ca) (w 0x1284245824c804b 0x2bc432a801901be 0x204c3a680250252 0x994004818d08ce))) (q (q (w 0x5400e800b0416 0x45416b819f085a 0x3c04280130002 0xdfc1b88188804f) (w 0x9c2548197139e 0x204c3a680250252 0x994004818d08ce 0x10b408a82d7010a)) (q (w 0x3c009801d033e 0x8c000800b002a 0x3462000c001033e 0x2004c2a90222) (w 0x1ea43e8400b8302 0xc640d284df04fa 0x2c443e0800b0696 0x16c4038877f0f9e)))) (q (q (q (w 0x2c6a007c0c300ba 0x3c3ec4013816e 0x2e0a007c01300e2 0x1fb459187690356) (w 0x47c04b80e30132 0xe1460e813304b6 0xb44167835509be 0x10c18c81a506e6)) (q (w 0x41a586110332 0x1d2407187dc8027 0x42c780130ff6 0x1e4c00d8b228027) (w 0x85c1b984df17f2 0x10c18c81a5003e 0x1e043c181ef0602 0x16c00987870e72))) (q (q (w 0x17142e785cd0696 0x30c2d88b530bca 0x1fa009c001001e 0x4e00080130302) (w 0x211c3ba80e30fe9 0x21fc00480158002 0x30c00780130f36 0xd8c2e140098126)) (q (w 0xdb4079400f8002 0x156419183a48027 0xc6c1a5827d06e6 0x474254882f0037) (w 0x8e2b38008803b 0x1ec1d18321040d 0x42cb85930382 0xefc03384ea804b))))) (q (q (q (q (w 0x9c2128016804f 0x4e406e8131004a 0x27bc0108609087a 0xc6c0b180a7030e) (w 0x234010c34b025e 0x2400e80450046 0x1aec004401d8002 0x8c012c34b00b6)) (q (w 0x35c012401d803a 0x2be200ec01d0046 0x2b0c1888ae70ad6 0x8e0008611152a) (w 0x1e2406a83c10261 0x29c2e680dd019e 0x113a012c001003a 0x1c2400186f10216))) (q (q (w 0x163c2f28a730b66 0x1f6459385cd03d2 0xe9c012887f00e2 0x1e6c42387750012) (w 0xa52012c001003a 0x7bc076880f04f2 0xd8c05887f508ba 0x114c3c4860b01aa)) (q (w 0x2cac05680dd019e 0x22243ec8021090e 0x58c00d812f008a 0x743cd8611014e) (w 0x42a00dc001004a 0x2e4c2278541101a 0x163c58181b30c7e 0x6c40dd880f03c6)))) (q (q (q (w 0x1f6400a831f06c6 0xd2c00d887f00e2 0x241d3879b004a 0x400e88470eea) (w 0x2400e802e8013 0x198200ac29d0013 0x341fd401b8922 0x36c32b816d022e)) (q (w 0xb419f8af1002a 0xf7c054400d8012 0x1c404540158002 0x4040f88322803b) (w 0x4441b481030aaa 0x32c030816d06b2 0xadc06984d3017a 0x12240d18af101b6))) (q (q (w 0x241d3800d067e 0x60c4d040098002 0x2be41858082801b 0x42e68523152a) (w 0x17f41db83888043 0xa2c14881bd05da 0x430883970756 0x22242e281ef004b)) (q (w 0x442d844b0fb2 0x63c24e8a1e804f 0x9f41b9848309de 0x2403887c88057) (w 0xbe03887be805b 0xb0401bc0710fb1 0x1c456540398002 0xcfc57880db02da)))))) (q (q (q (q (q (w 0x400582c10072 0xf0419f86568073 0x173400580390fea 0xadc00e40398002) (w 0x32c0888750803b 0xdcc021404581a6 0x214a024c7830f26 0x1643e8403b8076)) (q (w 0xc640d2809109be 0x12e000834b00e2 0x184402580710f81 0xa0a016c001005a) (w 0xb4133877f0156 0xea016cb530672 0x1ffc18c81a506e2 0xee1a580090f16))) (q (q (w 0x94024883b0001 0x1d42e2834b0076 0xe4016803d03de 0xbe017802d8002) (w 0x10c5aa86050025 0x1f742e2855d0386 0x2d4c27f89c7042e 0x83402b80350696)) (q (w 0xb43f28781005e 0x4e00080390012 0x25414c402d806e 0x36c56582b50696) (w 0xd2c016816d15e2 0x38c02d402d8072 0x1dd4423833508be 0x4c0df834b007e)))) (q (q (q (w 0x4004802d0072 0x12a404e81ea805f 0x19640b68371006b 0xb401e85c5005e) (w 0xb600080390696 0x5b457880db1541 0x4c01687f515fe 0x7600e80138072)) (q (w 0x1ff2016c4470325 0x44414180e500ea 0x68c02382b70196 0x11c05280010696) (w 0xd2c009801d0346 0xac013402f8072 0x68c004803f0126 0x4c106802d005e))) (q (q (w 0x400e80390696 0x1c7c012897e804f 0x36c1b880cb0222 0x9c069816d15e2) (w 0x2401e81ef0b8a 0xd2c009801d056e 0xadc02280010072 0x5445940138026)) (q (w 0x216c32c816d15e2 0x44438f40158012 0x34c15480090196 0xaa40dc401d8026) (w 0x1fc00940258026 0x18b41b540278016 0x216c00982a9004a 0x1f640008009004e))))) (q (q (q (q (w 0x36c00c4025804e 0x45c01840198cae 0x5b456581c301ca 0x36c58d86570222) (w 0x24012833f15e2 0x6fc03880130552 0xfbc4444009804e 0x5407081e30122)) (q (w 0xd2c150829f0032 0xaa4004831f06c6 0x2600080270026 0x4c19f822b10fd) (w 0x9c004801d01ae 0x741158012802b 0x35c00a805b004e 0xf0432b40198012))) (q (q (w 0x42e680150032 0x134c115805a802b 0x7400a831f0696 0x4c013800901ae) (w 0x209c1e48b008013 0x400485cd0016 0x4c0ab84668027 0x42009c0090bbe)) (q (w 0x23c21d817902ee 0x4bc1f68703009a 0x40098567104e 0x69c40f40118012) (w 0xaac0928505011e 0x2409788170022 0xa1c68040118002 0x185c2b08a950046)))) (q (q (q (w 0x2c0200ac0010b9a 0x46400a89e90952 0x173400d83a7013e 0x229c3d740158002) (w 0x2fb400680210bee 0x204c0be8015031a 0x2c12480ab0e9a 0xb5c2ef80130036)) (q (w 0x2400085cd0022 0x2c4ea87de8017 0x1c0a005c0090156 0x3600085cd0782) (w 0x1c1c22684ad0dc1 0xe00084230006 0x34fc35f81ed0db1 0x169c001899907ca))) (q (q (w 0x163c2f585e50036 0x3416b81e9164e 0x1f0c2b382c1104e 0x204c3a685cd0016) (w 0x2400080130bbe 0x242ef8013162e 0x2e47481b68007 0x113c17681e303a1)) (q (w 0x17041b68a3915ca 0x27c0c8812701e6 0x405780ab0c22 0x5c0898032801b) (w 0x5e4002843f0596 0x2b940e08373030a 0x54c5f6821f0312 0x6bc006818d0246))))))))) (q (q (q (q (q (w 0x2dbc05782390952 0xb5c3ef802901b2 0x1fe406189d50506 0x2c41385b116a6) (w 0x43c280030156 0x31c00740058012 0xaf41b1832907d2 0x13fc3fc804f0b8a)) (q (w 0x14005882716a6 0x66a002c0090006 0x24001800b91d2 0x117c075881e801b) (w 0x1844409803f102e 0x23fa007c0010012 0xe9c09787c305c2 0x12dc3708707001e))) (q (q (w 0x19442fc86330c6a 0x209c17485b10c96 0x1e144098003001a 0x209a006c009000a) (w 0x3416b86bb0016 0xe0048003000a 0xa002c44700d9 0x1e1c002400b82ae)) (q (w 0xc00581bf0e72 0x2f3c0ac8412800b 0x1ce400085b1068a 0x1423386431286) (w 0x1416b86bb0006 0xc23381bf0012 0x1606b8003800a 0x2e00180091141)))) (q (q (q (w 0x36002800905ad 0xa007c009104d 0x243ef4011855a 0x5600487c28027) (w 0x200bc4b50019 0x1134006401983de 0x762e780008037 0x32010c5c70001)) (q (w 0x12b400640238866 0x962b88000801b 0xa002c0050191 0x34c0014027962a) (w 0xc0048c808053 0xb616080008057 0xa004c0090335 0x104001402f8126))) (q (q (w 0x622580008063 0xa019c4790005 0x5c27b40038196 0x3e007802f002f) (w 0x5c3ec80170061 0x3400d4031805e 0x1a5403980230dc2 0xc0435a801f0db6)) (q (w 0x1fd400e80210032 0x237c69c820d0002 0x5fc00b884705c6 0x3c01780311242) (w 0x9400282d48003 0x9c14f80070c16 0x44014800306c6 0x83404d82bf0002))))) (q (q (w 0xc40178cd705da 0x4440194001801e 0x335c00081610022 0x6007802f002e) (w 0x22001c00b0029 0xc000802d0252 0x44088802a8007 0xd2001c0030026)) (q (w 0xbb4048865902da 0xb8c0008129067a 0x1809b005e 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h22 h24 h28 h44 h48 h52 h56 h58 h60 h64 h74 h89 h90 h94 h122 h125 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482383 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4054,(R u1 Z5 1),(R u1 Z5 1)⟩,Z958,(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z314 7),Z4139,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u57 Z1254 57),Z2254,(R Z3263 u125 125)⟩,⟨Z540,Z1564,Z2465,Z3668⟩,⟨Z764,Z1735,(R (R Z2699 u120 120) u124 124),Z3943⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4072 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1016,(R u56 Z2030 56),(R u57 Z3015 57)⟩,⟨(R u7 Z341 7),(R Z1390 u89 89),(R u101 Z2313 101),Z3328⟩,⟨Z597,Z1588,(R u57 Z2493 57),Z3769⟩,⟨Z802,Z1813,Z2753,Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4092,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u22 Z1083 22),(R u121 Z2106 121),(R u57 Z3124 57)⟩,⟨(R u74 (R u65 Z415 65) 74),Z1463,Z2359,Z3425⟩,⟨Z656,(R (R (R Z1630 u24 24) u64 64) u160 160),Z2560,Z3899⟩,⟨(R Z859 u89 89),Z1867,(R (R Z2803 u86 86) u120 120),Z3983⟩⟩,⟨⟨⟨Z185,Z4115,Z185,Z185⟩,(R u71 Z1165 71),(R (R Z2191 u44 44) u171 171),Z3225⟩,⟨Z493,Z1510,Z2394,Z3601⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1677 1) 37),(R (R Z2616 u52 52) u179 179),Z3921⟩,⟨(R Z913 u86 86),(R u101 (R Z1904 u69 69) 101),(R Z2856 u120 120),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4058 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,Z968,Z1957,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z321 71),Z4145,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1353,Z2267,Z3306⟩,⟨Z546,Z1569,Z2473,Z3691⟩,⟨Z775,Z1754,(R u37 Z2712 37),Z3947⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4078,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1021,Z2055,(R u121 Z3039 121)⟩,⟨(R u71 Z364 71),(R u90 Z1421 90),Z2329,Z3359⟩,⟨Z609,Z1592,(R u57 Z2506 57),Z3820⟩,⟨Z806,Z1819,Z2758,Z3967⟩⟩,⟨⟨⟨Z153,Z4100,Z153,Z153⟩,(R (R (R u22 Z1099 22) u24 24) u150 150),Z2122,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z431 65),(R Z1473 u157 157),Z2366,Z3449⟩,⟨(R (R Z677 u10 10) u142 142),Z1638,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3907⟩,⟨(R u22 Z871 22),(R u37 Z1876 37),(R u56 Z2808 56),Z3987⟩⟩,⟨⟨⟨Z189,Z4121,Z189,Z189⟩,(R u71 Z1172 71),Z2198,(R (R Z3233 u64 64) u191 191)⟩,⟨Z499,(R u22 Z1520 22),(R Z2406 u48 48),Z3612⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1703 65) 101),Z2642,(R Z3925 u48 48)⟩,⟨Z921,(R u37 Z1908 37),(R (R (R u56 (R Z2883 u24 24) 56) u64 64) u184 184),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R (R Z992 u24 24) u28 28) u52 52) u148 148),(R u37 (R u7 Z1973 7) 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u71 Z330 71),(R Z4151 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1363 u28 28) u155 155),(R u37 Z2285 37),Z3317⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1579,Z2482,Z3746⟩,⟨Z788,Z1762,(R Z2722 u181 181),Z3951⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4084,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u22 Z1028 22),(R u57 Z2070 57),(R u57 Z3106 57)⟩,⟨(R u71 Z368 71),Z1426,Z2346,Z3380⟩,⟨Z628,Z1598,(R u121 Z2523 121),Z3825⟩,⟨(R u1 Z823 1),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u56 (R u22 Z2768 22) 56),Z3971⟩⟩,⟨⟨⟨Z158,Z4105,Z158,Z158⟩,(R u7 Z1143 7),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u90 (R u74 Z478 74) 90),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2371,Z3475⟩,⟨(R u74 Z685 74),(R Z1654 u94 94),(R Z2591 u122 122),Z3912⟩,⟨(R u22 Z883 22),(R u101 Z1890 101),(R u56 Z2815 56),Z3991⟩⟩,⟨⟨⟨(R u22 Z264 22),Z4129,(R u22 Z264 22),(R u22 Z264 22)⟩,Z1225,Z2217,Z3244⟩,⟨Z512,Z1555,Z2414,Z3635⟩,⟨(R u71 Z745 71),Z1724,Z2646,Z3929⟩,⟨Z935,(R u37 Z1914 37),(R u57 Z2920 57),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4068,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R (R Z996 u24 24) u28 28) u52 52) u148 148),(R u101 (R u71 Z1999 71) 101),(R u57 Z3011 57)⟩,⟨⟨Z334,Z4157,Z334,Z334⟩,Z1374,(R Z2299 u173 173),Z3322⟩,⟨(R u74 Z583 74),Z1583,Z2486,Z3755⟩,⟨Z798,Z1787,(R u101 Z2738 101),Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4088,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1060,(R u121 Z2093 121),(R u57 Z3116 57)⟩,⟨Z387,(R u90 Z1434 90),(R Z2351 u48 48),Z3386⟩,⟨(R Z647 u69 69),Z1606,Z2537,Z3895⟩,⟨(R u65 Z847 65),Z1859,Z2784,Z3975⟩⟩,⟨⟨⟨Z163,Z4109,Z163,Z163⟩,(R u7 Z1149 7),(R u74 Z2161 74),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨(R u90 (R u74 Z483 74) 90),Z1503,Z2375,Z3506⟩,⟨(R u7 Z713 7),(R Z1658 u94 94),Z2607,Z3916⟩,⟨(R u90 Z904 90),(R u101 Z1896 101),Z2843,Z3997⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),(R Z4133 u48 48),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R u57 Z1248 57),Z2221,(R Z3258 u125 125)⟩,⟨Z526,Z1559,Z2432,Z3661⟩,⟨(R u71 Z751 71),Z1729,Z2689,Z3937⟩,⟨Z945,(R u101 Z1934 101),(R u57 Z2924 57),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4055,(R u1 Z15 1),(R u1 Z15 1)⟩,Z961,(R u101 Z1939 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4140 u48 48),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2256,Z3293⟩,⟨Z541,Z1565,Z2469,Z3670⟩,⟨Z769,Z1749,Z2700,Z3944⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4073,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1017,(R Z2033 u48 48),(R u121 Z3036 121)⟩,⟨(R u7 Z343 7),(R Z1391 u89 89),(R u101 Z2317 101),Z3351⟩,⟨Z599,Z1589,(R u57 Z2497 57),Z3773⟩,⟨Z803,Z1814,(R u56 Z2754 56),Z3964⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4093,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u22 Z1094 22),(R u121 Z2109 121),Z3158⟩,⟨(R u74 (R u65 Z418 65) 74),(R Z1469 u157 157),Z2361,Z3427⟩,⟨Z661,(R (R (R (R Z1631 u24 24) u28 28) u64 64) u160 160),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3900⟩,⟨Z864,Z1868,(R (R Z2805 u86 86) u120 120),Z3984⟩⟩,⟨⟨⟨Z186,Z4117,Z186,Z186⟩,(R u71 Z1167 71),(R (R Z2193 u44 44) u171 171),Z3227⟩,⟨Z494,(R u22 Z1514 22),Z2398,Z3608⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1678 1) 37),(R (R Z2618 u52 52) u179 179),Z3922⟩,⟨Z917,Z1905,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4059,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,Z1958,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z322 71),Z4146,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1355,(R Z2273 u124 124),(R (R Z3312 u120 120) u124 124)⟩,⟨Z551,Z1571,Z2474,Z3696⟩,⟨(R Z780 u48 48),Z1755,(R u37 Z2714 37),Z3948⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4079,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1022,(R Z2060 u120 120),(R u121 Z3040 121)⟩,⟨(R u71 Z365 71),(R u90 Z1422 90),Z2335,Z3372⟩,⟨Z618,Z1594,Z2511,Z3821⟩,⟨Z811,Z1822,(R u56 Z2764 56),Z3968⟩⟩,⟨⟨⟨Z155,Z4101,Z155,Z155⟩,(R (R (R u22 Z1100 22) u24 24) u150 150),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u90 (R u74 Z469 74) 90),Z1487,Z2367,Z3469⟩,⟨(R (R Z678 u10 10) u142 142),Z1639,Z2580,Z3908⟩,⟨(R u22 Z876 22),(R u37 Z1885 37),(R u56 Z2810 56),Z3988⟩⟩,⟨⟨⟨Z191,Z4122,Z191,Z191⟩,(R u71 Z1174 71),Z2203,(R (R Z3234 u64 64) u191 191)⟩,⟨Z500,(R Z1523 u26 26),Z2409,Z3613⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1704 65) 101),Z2643,(R Z3926 u48 48)⟩,⟨Z922,(R u37 Z1909 37),(R (R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64) u184 184),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4065,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z993 u24 24) u52 52) u148 148),(R u37 (R u7 Z1974 7) 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u71 Z331 71),(R Z4152 u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1364 u28 28) u155 155),(R u37 Z2287 37),Z3318⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z1580,Z2483,Z3752⟩,⟨Z791,Z1763,(R u101 Z2729 101),Z3952⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u22 Z1030 22),(R u57 Z2074 57),(R u57 Z3110 57)⟩,⟨(R u71 Z369 71),Z1428,Z2347,Z3382⟩,⟨Z631,Z1603,(R u121 Z2525 121),Z3854⟩,⟨(R Z833 u145 145),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u56 (R u22 Z2769 22) 56),Z3972⟩⟩,⟨⟨⟨Z159,Z4106,Z159,Z159⟩,(R u7 Z1145 7),(R u74 Z2150 74),Z3198⟩,⟨(R u90 (R u74 Z480 74) 90),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2372,Z3500⟩,⟨(R Z702 u94 94),(R Z1655 u94 94),(R Z2592 u122 122),Z3913⟩,⟨(R u90 Z892 90),(R u101 Z1891 101),Z2817,(R Z3992 u48 48)⟩⟩,⟨⟨⟨(R u22 Z267 22),Z4130,(R u22 Z267 22),(R u22 Z267 22)⟩,(R (R Z1230 u86 86) u120 120),Z2218,Z3246⟩,⟨Z519,Z1556,Z2418,Z3644⟩,⟨(R u71 Z746 71),Z1725,Z2676,Z3930⟩,⟨Z940,(R u37 Z1915 37),(R u57 Z2921 57),Z4045⟩⟩⟩,⟨⟨⟨⟨Z35,Z4069,Z35,Z35⟩,Z1001,(R u101 (R u71 Z2000 71) 101),(R u57 Z3012 57)⟩,⟨⟨(R u7 Z335 7),Z4160,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1384,(R u101 Z2304 101),Z3323⟩,⟨(R u74 Z584 74),Z1584,Z2487,Z3756⟩,⟨Z799,Z1788,(R u101 Z2742 101),Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4089 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1067,(R u121 Z2096 121),(R u57 Z3117 57)⟩,⟨(R u1 Z398 1),Z1437,(R Z2353 u48 48),Z3388⟩,⟨(R Z651 u69 69),Z1609,Z2541,Z3896⟩,⟨(R u65 Z849 65),Z1861,Z2796,Z3978⟩⟩,⟨⟨⟨Z164,Z4112,Z164,Z164⟩,(R u71 Z1158 71),(R Z2164 u122 122),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u90 (R u74 Z485 74) 90),Z1504,Z2377,Z3519⟩,⟨(R u7 Z714 7),Z1659,Z2610,Z3918⟩,⟨(R u90 Z905 90),(R u101 Z1898 101),Z2847,Z3998⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),Z4134,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,(R u57 Z1250 57),Z2222,(R Z3259 u125 125)⟩,⟨Z529,Z1560,Z2434,Z3663⟩,⟨Z758,Z1730,(R (R Z2694 u120 120) u124 124),Z3938⟩,⟨Z947,(R u101 Z1935 101),(R u57 Z2925 57),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4056,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z964,(R u101 Z1940 101),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z319 71),Z4141,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1341,Z2260,Z3294⟩,⟨Z543,Z1566,Z2470,Z3689⟩,⟨Z770,Z1750,(R u37 Z2703 37),Z3945⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4074,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1018,Z2048,(R u121 Z3037 121)⟩,⟨(R u71 Z362 71),Z1392,(R u101 Z2320 101),Z3352⟩,⟨Z602,Z1590,(R u57 Z2499 57),Z3774⟩,⟨Z804,Z1817,(R u56 Z2755 56),Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4094,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R u22 Z1097 22) u24 24) u150 150),Z2112,Z3168⟩,⟨(R u74 (R u65 Z422 65) 74),(R Z1470 u157 157),Z2362,Z3443⟩,⟨Z668,(R (R (R (R Z1632 u24 24) u28 28) u64 64) u160 160),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3905⟩,⟨(R u22 Z865 22),Z1869,Z2806,Z3985⟩⟩,⟨⟨⟨Z187,(R Z4118 u48 48),Z187,Z187⟩,(R u71 Z1169 71),(R (R Z2194 u44 44) u171 171),Z3231⟩,⟨Z496,(R u22 Z1515 22),Z2401,Z3609⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1692 65) 101),(R (R Z2619 u52 52) u179 179),Z3923⟩,⟨Z918,(R u37 Z1906 37),(R (R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64) u184 184),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,(R u37 (R u7 Z1962 7) 37),Z2999⟩,⟨⟨(R u71 Z327 71),(R Z4147 u48 48),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1358,Z2276,(R (R Z3315 u120 120) u124 124)⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1572,Z2480,Z3742⟩,⟨(R Z782 u48 48),Z1758,(R u37 Z2716 37),Z3949⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1023,Z2064,(R u121 Z3041 121)⟩,⟨(R u71 Z366 71),(R u90 Z1423 90),Z2336,Z3373⟩,⟨(R Z621 u5 5),Z1595,(R u121 Z2516 121),Z3823⟩,⟨(R u1 Z814 1),Z1825,(R u56 (R u22 Z2766 22) 56),Z3969⟩⟩,⟨⟨⟨Z156,Z4102,Z156,Z156⟩,(R (R (R u22 Z1102 22) u24 24) u150 150),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u90 (R u74 Z472 74) 90),(R (R Z1494 u89 89) u94 94),Z2369,Z3470⟩,⟨(R u74 Z679 74),Z1651,(R Z2588 u122 122),Z3909⟩,⟨(R u22 Z877 22),(R u37 (R Z1888 u5 5) 37),(R u56 Z2811 56),Z3989⟩⟩,⟨⟨⟨Z247,Z4123,Z247,Z247⟩,(R u71 Z1175 71),Z2209,(R (R Z3235 u64 64) u191 191)⟩,⟨Z503,Z1553,Z2411,Z3632⟩,⟨(R u71 Z739 71),Z1712,Z2644,Z3927⟩,⟨Z924,(R u37 Z1910 37),(R (R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64) u184 184),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4066,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 (R u71 Z1988 71) 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u71 Z332 71),Z4153,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1365 u28 28) u155 155),(R u37 Z2290 37),Z3319⟩,⟨(R u74 Z575 74),Z1581,Z2484,Z3753⟩,⟨Z794,Z1765,(R u101 Z2732 101),(R Z3953 u48 48)⟩⟩,⟨⟨⟨Z88,Z4086,Z88,Z88⟩,(R u22 Z1032 22),(R u57 Z2076 57),(R u57 Z3111 57)⟩,⟨(R u71 Z370 71),(R u90 Z1431 90),Z2348,Z3384⟩,⟨Z635,Z1604,(R u121 Z2529 121),Z3866⟩,⟨(R u65 Z840 65),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2770,(R Z3973 u48 48)⟩⟩,⟨⟨⟨Z160,(R Z4107 u48 48),Z160,Z160⟩,(R u7 Z1146 7),(R u74 Z2152 74),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u74 Z481 74),(R (R Z1499 u89 89) u125 125),Z2373,Z3501⟩,⟨Z705,(R Z1656 u94 94),Z2594,Z3914⟩,⟨Z894,(R u101 Z1892 101),Z2821,Z3993⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4131,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z1231 u86 86) u120 120),Z2219,Z3247⟩,⟨Z522,Z1557,Z2420,Z3645⟩,⟨(R u71 Z748 71),Z1726,Z2677,Z3935⟩,⟨Z943,(R u101 Z1932 101),(R u57 Z2922 57),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4070,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1004,Z2011,(R u57 Z3013 57)⟩,⟨⟨(R u7 Z336 7),Z4161,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1388 u89 89),(R u101 Z2307 101),Z3324⟩,⟨(R u74 Z586 74),Z1585,Z2488,Z3757⟩,⟨Z800,Z1791,(R u101 Z2745 101),Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4090 u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1072 u69 69) u86 86),(R u121 Z2100 121),(R u57 Z3118 57)⟩,⟨(R u1 Z402 1),(R Z1445 u124 124),Z2356,Z3390⟩,⟨Z652,(R (R (R (R Z1628 u24 24) u28 28) u64 64) u160 160),Z2547,Z3897⟩,⟨(R u65 Z853 65),Z1865,(R (R Z2801 u86 86) u120 120),Z3979⟩⟩,⟨⟨⟨Z183,Z4113,Z183,Z183⟩,(R u71 Z1161 71),Z2170,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u90 (R u74 Z486 74) 90),(R u22 Z1508 22),Z2380,Z3521⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1666 1) 37),Z2613,Z3919⟩,⟨Z906,(R u101 Z1899 101),Z2850,Z4034⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4135,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u57 Z1251 57),Z2250,(R Z3260 u125 125)⟩,⟨Z535,Z1562,Z2463,Z3665⟩,⟨Z759,Z1732,(R (R Z2695 u120 120) u124 124),Z3939⟩,⟨Z948,(R u101 Z1936 101),(R u57 Z2926 57),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4057,(R u65 Z19 65),(R u65 Z19 65)⟩,Z966,(R u101 Z1941 101),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z320 71),Z4142,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1352,Z2262,Z3300⟩,⟨Z545,Z1568,Z2471,Z3690⟩,⟨Z772,Z1752,(R u37 Z2710 37),Z3946⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),Z4077,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z1020,Z2052,(R u121 Z3038 121)⟩,⟨(R u71 Z363 71),(R Z1393 u89 89),(R Z2325 u125 125),Z3353⟩,⟨Z605,Z1591,(R u57 Z2503 57),Z3818⟩,⟨Z805,Z1818,(R u56 (R u22 Z2757 22) 56),Z3966⟩⟩,⟨⟨⟨Z141,Z4099,Z141,Z141⟩,(R (R (R u22 Z1098 22) u24 24) u150 150),Z2117,Z3178⟩,⟨(R u65 Z424 65),(R Z1472 u157 157),Z2365,Z3446⟩,⟨(R (R Z675 u10 10) u142 142),Z1637,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3906⟩,⟨Z868,(R u37 Z1875 37),(R u56 Z2807 56),Z3986⟩⟩,⟨⟨⟨Z188,(R Z4119 u48 48),Z188,Z188⟩,(R u71 Z1171 71),(R (R Z2195 u44 44) u171 171),(R (R Z3232 u64 64) u191 191)⟩,⟨Z497,Z1516,(R Z2404 u48 48),Z3610⟩,⟨(R Z728 u143 143),(R u101 (R u65 Z1698 65) 101),Z2641,Z3924⟩,⟨Z919,(R u37 Z1907 37),(R (R u56 (R (R Z2882 u24 24) u52 52) 56) u184 184),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,Z973,(R u37 (R u7 Z1971 7) 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u71 Z328 71),(R Z4148 u48 48),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1362 u28 28) u155 155),(R u37 Z2278 37),(R (R Z3316 u120 120) u124 124)⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1577,Z2481,Z3745⟩,⟨Z787,Z1760,(R u37 Z2719 37),Z3950⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4082,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u22 Z1025 22),(R u57 Z2067 57),(R Z3050 u124 124)⟩,⟨(R u71 Z367 71),Z1425,Z2339,Z3375⟩,⟨(R Z623 u5 5),Z1597,(R u121 Z2519 121),Z3824⟩,⟨(R u1 Z817 1),Z1831,(R u56 Z2767 56),Z3970⟩⟩,⟨⟨⟨Z157,Z4104,Z157,Z157⟩,Z1129,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u90 (R u74 Z476 74) 90),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2370,Z3472⟩,⟨(R u74 Z683 74),(R Z1653 u94 94),(R Z2589 u122 122),Z3910⟩,⟨Z880,(R u101 Z1889 101),(R u56 Z2813 56),Z3990⟩⟩,⟨⟨⟨(R u22 Z261 22),Z4128,(R u22 Z261 22),(R u22 Z261 22)⟩,Z1213,Z2214,(R (R Z3236 u64 64) u191 191)⟩,⟨Z509,Z1554,Z2412,Z3633⟩,⟨(R u71 Z742 71),Z1723,Z2645,Z3928⟩,⟨Z926,(R u37 Z1913 37),(R u57 Z2919 57),(R Z4043 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4067,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R (R Z995 u24 24) u28 28) u52 52) u148 148),(R u101 (R u71 Z1997 71) 101),(R u57 Z3010 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4156,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1366 u28 28) u155 155),(R u37 Z2291 37),Z3321⟩,⟨(R u74 Z576 74),Z1582,Z2485,Z3754⟩,⟨Z797,Z1773,(R u101 Z2736 101),Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4087,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1049 u5 5),(R u57 Z2080 57),(R u57 Z3112 57)⟩,⟨Z386,(R u90 Z1432 90),Z2349,Z3385⟩,⟨Z644,Z1605,(R u121 Z2532 121),Z3868⟩,⟨(R u65 Z843 65),Z1852,(R u22 Z2771 22),Z3974⟩⟩,⟨⟨⟨Z161,Z4108,Z161,Z161⟩,(R u7 Z1148 7),(R u74 Z2158 74),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R u90 (R u74 Z482 74) 90),(R u22 Z1502 22),Z2374,Z3505⟩,⟨(R u7 Z710 7),Z1657,Z2606,Z3915⟩,⟨(R u90 Z899 90),(R u101 Z1895 101),Z2832,Z3994⟩⟩,⟨⟨⟨Z288,Z4132,Z288,Z288⟩,(R (R Z1234 u86 86) u120 120),Z2220,Z3257⟩,⟨Z525,Z1558,Z2430,Z3651⟩,⟨(R u71 Z749 71),Z1727,Z2683,Z3936⟩,⟨Z944,(R u101 Z1933 101),(R u57 Z2923 57),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4071,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1005,(R u56 Z2023 56),(R u57 Z3014 57)⟩,⟨⟨(R u7 Z339 7),Z4167,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1389 u89 89),(R u101 Z2311 101),Z3327⟩,⟨(R u74 Z588 74),Z1586,(R u57 Z2490 57),Z3767⟩,⟨Z801,Z1799,(R Z2748 u125 125),Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4091,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1073 u69 69) u86 86),(R u121 Z2102 121),(R u57 Z3123 57)⟩,⟨(R (R Z410 u10 10) u137 137),Z1447,Z2358,Z3424⟩,⟨Z654,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2551,Z3898⟩,⟨(R u65 Z856 65),Z1866,(R (R Z2802 u86 86) u120 120),Z3982⟩⟩,⟨⟨⟨Z184,Z4114,Z184,Z184⟩,(R u71 Z1163 71),Z2188,Z3211⟩,⟨(R u74 Z488 74),(R u22 Z1509 22),Z2382,Z3524⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1672 1) 37),(R (R Z2615 u52 52) u179 179),Z3920⟩,⟨(R u90 Z910 90),(R u101 Z1901 101),(R Z2855 u120 120),Z4035⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4138,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u57 Z1253 57),Z2251,(R Z3261 u125 125)⟩,⟨Z538,Z1563,Z2464,Z3666⟩,⟨Z761,Z1734,(R (R Z2698 u120 120) u124 124),Z3940⟩,⟨Z952,(R u101 Z1937 101),(R u57 Z2927 57),Z4053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
