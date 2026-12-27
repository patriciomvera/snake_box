import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15435874311) (lf 286725) (lf 286725)) (lf 99517413499013) (lf 40136872591368) (lf 16846282987)) (node (node (lf 9961593105864873607174) (lf 13893025846) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 102157552558725185994768402) (lf 1007699)) (node (node (lf 30238650343447) (lf 138551887888456) (lf 30238650343447) (lf 30238650343447)) (lf 135802505322663) (lf 16846151899) (lf 1153060609204256988)) (node (lf 10805829783) (lf 140200686117023) (lf 141302345474265) (lf 3309863))) (node (node (node (lf 4630585349) (lf 10201194520) (lf 4630585349) (lf 4630585349)) (lf 127005875298467) (lf 1925315) (lf 139104127639781)) (node (node (lf 5436088337) (lf 117660227125306) (lf 5436088337) (lf 5436088337)) (lf 11879686289) (lf 121510330785941) (lf 2056403)) (node (node (lf 6715326495144419672198) (lf 17046683727) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 102816351084699) (lf 8389402717) (lf 9445881518900173848766)) (node (lf 6509830169) (lf 141300197744817) (lf 7181492323) (lf 3211601))) (node (node (node (lf 1105927) (lf 109962706092076) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 15906611405) (lf 9298226494919463764140)) (node (node (lf 14161191059) (lf 126456722931776) (lf 14161191059) (lf 14161191059)) (lf 3959840787) (lf 51682885550102) (lf 16577781975)) (node (node (lf 119307280490633) (lf 126458870415456) (lf 119307280490633) (lf 119307280490633)) (lf 1024059) (lf 69825498701915) (lf 1157563658807279808)) (node (lf 1008911880453079184) (lf 1859779) (lf 15906676963) (lf 3342703))) (node (node (node (lf 110511187370117) (lf 12080242740) (lf 110511187370117) (lf 110511187370117)) (lf 130303739125925) (lf 12396576851988690042896) (lf 9372026984762366017742)) (node (node (lf 5704425477) (lf 15435874371) (lf 5704425477) (lf 5704425477)) (lf 1098977826827436180) (lf 119311307448473) (lf 16980599003)) (node (lf 270363) (lf 69823350956087) (lf 140202699612375) (lf 3162383)) (node (lf 55528894341157) (lf 8412670170696942895236) (lf 1974503) (lf 1597447)))) (node (node (node (node (lf 1335429) (lf 16912449543) (lf 1335429) (lf 1335429)) (lf 8412526040113556504708) (lf 14027399365) (lf 9224444023324234498218)) (node (node (lf 1695889) (lf 125356540198966) (lf 1695889) (lf 1695889)) (lf 16040583343) (lf 14698602707) (lf 679987)) (node (node (lf 47832447049751) (lf 14362001487) (lf 47832447049751) (lf 47832447049751)) (lf 1107989974220161174) (lf 9224371956933029675162) (lf 69827243532351)) (node (lf 12819095707) (lf 140200551866543) (lf 141302345474209) (lf 3350935))) (node (node (node (lf 4630814725) (lf 123155503644696) (lf 4630814725) (lf 4630814725)) (lf 11208532105) (lf 5436448837) (lf 132507057823949)) (node (node (lf 14026940557) (lf 16107651130) (lf 14026940557) (lf 14026940557)) (lf 132503030833297) (lf 9003002018649834406084) (lf 1728691)) (node (node (lf 144128933447761928) (lf 125358553464916) (lf 144128933447761928) (lf 144128933447761928)) (lf 1126004372998013082) (lf 123709890978005) (lf 141304359002305)) (node (lf 53328528744465) (lf 140750441922720) (lf 15772475619) (lf 3342675))) (node (node (node (lf 581639) (lf 123156845821996) (lf 581639) (lf 581639)) (lf 129204361715875) (lf 663631) (lf 61030076833839)) (node (node (lf 1220629) (lf 13422362691) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 9076798002144061571222) (lf 2056315)) (node (node (lf 972865490711134356) (lf 126459138850916) (lf 972865490711134356) (lf 972865490711134356)) (lf 532525) (lf 69825498701855) (lf 3219847)) (node (lf 11208532131) (lf 55531042054213) (lf 1892455) (lf 10200743943))) (node (node (node (lf 13490135177) (lf 123157382692916) (lf 13490135177) (lf 13490135177)) (lf 1062946280693907596) (lf 132506252353737) (lf 9372022478413690945710)) (node (node (lf 117108257235091) (lf 16912449603) (lf 117108257235091) (lf 117108257235091)) (lf 34638441930775) (lf 1008925627905540248) (lf 17114816699)) (node (lf 414348759649124364) (lf 69823216705583) (lf 9371950412022486253726) (lf 3293455)) (node (lf 10773348923200854310916) (lf 98530627489893313900199942) (lf 1974473) (lf 13422878792)))) (node (node (node (node (lf 1335443) (lf 94568200896536) (lf 1335443) (lf 1335443)) (lf 10846928735012479320070) (lf 12175328519692063703106) (lf 68726792429645)) (node (node (lf 1695903) (lf 139650191573046) (lf 1695903) (lf 1695903)) (lf 1369121227842879504) (lf 46734814781461) (lf 2007267)) (node (node (lf 87421443301523) (lf 15301640271) (lf 87421443301523) (lf 87421443301523)) (lf 31339772813337) (lf 6510321755) (lf 69827176415294)) (node (lf 14966841503) (lf 7084410014100092207262) (lf 9445746397716005191840) (lf 3227975))) (node (node (node (lf 13221568645) (lf 138548666662936) (lf 13221568645) (lf 13221568645)) (lf 1368201) (lf 7315497029) (lf 132507057627309)) (node (node (lf 7674638256168252833928) (lf 13087801408) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607889) (lf 9003002017000365523092) (lf 16980549813)) (node (node (lf 252219172996677640) (lf 139652204838996) (lf 252219172996677640) (lf 252219172996677640)) (lf 4362559533) (lf 139103322218709) (lf 141304224686305)) (node (lf 123705863954585) (lf 1597507) (lf 1876069) (lf 3318163))) (node (node (node (lf 1630343) (lf 138550008840236) (lf 1630343) (lf 1630343)) (lf 1053944579064430763) (lf 1712335) (lf 13503584176538449985582)) (node (node (lf 46732801122323) (lf 1695939) (lf 46732801122323) (lf 46732801122323)) (lf 12550824099) (lf 123709622509781) (lf 8389615675)) (node (node (lf 1269787) (lf 16108011622) (lf 1269787) (lf 1269787)) (lf 8389042221) (lf 105785658228184424664121374) (lf 3285391)) (node (lf 11476983971) (lf 55531042021381) (lf 60480052543526) (lf 12080021511))) (node (node (node (lf 9887797121270329483268) (lf 138550545711156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449485359) (lf 8265082710607389065360) (lf 17248952557)) (node (node (lf 117110136316053) (lf 13422420040) (lf 117110136316053) (lf 117110136316053)) (lf 279253966913945638) (lf 6241869907) (lf 2072701)) (node (lf 6375612447) (lf 106115691405495) (lf 53332622934048) (lf 3277079)) (node (lf 99517413499043) (lf 7896134315035445444742) (lf 8255283307) (lf 14227767303)))) (node (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (lf 15503515811) (lf 1925325) (lf 13429788191944845393964)) (node (node (lf 1140957193) (lf 109963645616186) (lf 1140957193) (lf 1140957193)) (lf 12953460911) (lf 46734747664404) (lf 2023651)) (node (node (lf 118208171548823) (lf 1966159) (lf 118208171548823) (lf 118208171548823)) (lf 4362543157) (lf 68725987057749) (lf 9445881521099734106334)) (node (lf 35736342749209) (lf 1581121) (lf 1859683) (lf 3260747))) (node (node (node (lf 11074183301) (lf 102266124582956) (lf 11074183301) (lf 11074183301)) (lf 1400875) (lf 15906513101) (lf 139104127393965)) (node (node (lf 5570224147) (lf 116561118134336) (lf 5570224147) (lf 5570224147)) (lf 3959873587) (lf 47834326425623) (lf 1135041811574325428)) (node (node (lf 88520954929289) (lf 16107880534) (lf 88520954929289) (lf 88520954929289)) (lf 483381) (lf 1135030266232520908) (lf 1157564759124345056)) (node (lf 123708011454617) (lf 811075) (lf 59380406698052) (lf 3211631))) (node (node (node (lf 9739988966106397196292) (lf 105565196386356) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315234853) (lf 1712209) (lf 140203907735783)) (node (node (lf 29138736029701) (lf 14362894422) (lf 29138736029701) (lf 29138736029701)) (lf 252230719546621972) (lf 123709622509721) (lf 8255266875)) (node (node (lf 120409073868947) (lf 17047617662) (lf 120409073868947) (lf 120409073868947)) (lf 35738356244535) (lf 123710025195679) (lf 3178761)) (node (lf 8338730055520019054755) (lf 125908377215173) (lf 9076870067985174806694) (lf 12482723847))) (node (node (node (lf 112159850864772) (lf 12214362166) (lf 112159850864772) (lf 112159850864772)) (lf 11879702695) (lf 6107603027) (lf 17248952529)) (node (node (lf 954862087049461892) (lf 123158724870216) (lf 954862087049461892) (lf 954862087049461892)) (lf 279253416822489110) (lf 14832853203) (lf 1153060609606975724)) (node (lf 6375596055) (lf 106115691372719) (lf 123710025212113) (lf 3309861)) (node (lf 15369347237) (lf 44535120453701) (lf 16040960235) (lf 15033171975))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436144742) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229502117) (lf 43985364615176) (lf 16040943787)) (node (node (lf 1187975) (lf 116560447045686) (lf 1187975) (lf 1187975)) (lf 16040452267) (lf 14430150867) (lf 1007667)) (node (node (lf 47830836387863) (lf 139651399532616) (lf 47830836387863) (lf 47830836387863)) (lf 135802505322647) (lf 14967070875) (lf 2089087)) (node (lf 12819112095) (lf 105015911309487) (lf 123709890961569) (lf 3326247))) (node (node (node (lf 4630618117) (lf 13892780056) (lf 4630618117) (lf 4630618117)) (lf 127005875364007) (lf 1925339) (lf 130307900350637)) (node (node (lf 5436219409) (lf 123157785346106) (lf 5436219409) (lf 5436219409)) (lf 16174686381) (lf 121510599237829) (lf 2056371)) (node (node (lf 7895918115861830975622) (lf 17047347326) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855786745484361882) (lf 68725718556749) (lf 9408965512754617893054)) (node (lf 6509830161) (lf 141300197744801) (lf 6913024035) (lf 3342673))) (node (node (node (lf 73735) (lf 13892943916) (lf 73735) (lf 73735)) (lf 102815948431523) (lf 14832738445) (lf 9298240007367613317292)) (node (node (lf 10403111059) (lf 16107700288) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 122610110881943) (lf 16577781943)) (node (node (lf 119307817394313) (lf 16107962464) (lf 119307817394313) (lf 119307817394313)) (lf 4362510381) (lf 53332690034719) (lf 3162371)) (node (lf 1335331) (lf 1613893) (lf 15369789637) (lf 3252619))) (node (node (node (lf 10268844169) (lf 13893009460) (lf 10268844169) (lf 10268844169)) (lf 792728653582860428) (lf 123709085556937) (lf 8855513644349823500462)) (node (node (lf 5704687637) (lf 15436636262) (lf 5704687637) (lf 5704687637)) (lf 1098977826827436180) (lf 123709622395033) (lf 16980598971)) (node (lf 270357) (lf 69823350956079) (lf 140202699579551) (lf 3211535)) (node (lf 55528357404677) (lf 8412670172895966150788) (lf 1892553) (lf 1105987)))) (node (node (node (node (lf 1597573) (lf 16912539772) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 14564335817) (lf 1941613)) (node (node (lf 1302663) (lf 126456051843126) (lf 1302663) (lf 1302663)) (lf 8781505959783715651750) (lf 14430134419) (lf 67076786634802)) (node (node (lf 84022336846697872777953286) (lf 14362992726) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1107986125593821334) (lf 1810525) (lf 69826438225983)) (node (lf 14966579355) (lf 140200551866527) (lf 123709622460577) (lf 3178821))) (node (node (node (lf 2508919334607006007301) (lf 125354526933016) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1368229) (lf 6241787981) (lf 132507057823917)) (node (node (lf 10805715081) (lf 138550948364346) (lf 10805715081) (lf 10805715081)) (lf 12953460881) (lf 8117540287063797563540) (lf 9224480056518695862450)) (node (node (lf 252219172996694036) (lf 126458065109076) (lf 252219172996694036) (lf 252219172996694036)) (lf 1126002723126591642) (lf 139103322218715) (lf 141304358904033)) (node (lf 53330676293657) (lf 1153027620231053472) (lf 15504007331) (lf 3162463))) (node (node (node (lf 1122439) (lf 125355869110316) (lf 1122439) (lf 1122439)) (lf 129205167055019) (lf 647239) (lf 69826438324271)) (node (node (lf 46730922074131) (lf 13423370312) (lf 46730922074131) (lf 46730922074131)) (lf 12550856883) (lf 9076770979996205891734) (lf 8523849851)) (node (node (lf 972861642219094152) (lf 16107995236) (lf 972861642219094152) (lf 972861642219094152)) (lf 8389140525) (lf 69825364451415) (lf 3227907)) (node (lf 11476967587) (lf 55530236715013) (lf 61029808365639) (lf 10201653272))) (node (node (node (lf 7379382255801213173892) (lf 125356405981236) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1062944631225090188) (lf 123709085524113) (lf 16175194349)) (node (node (lf 117110136283283) (lf 16913031292) (lf 117110136283283) (lf 117110136283283)) (lf 34638307680279) (lf 1008925627771322520) (lf 16846250171)) (node (lf 1302559) (lf 69823216705567) (lf 1843297) (lf 3326223)) (node (lf 11611185315) (lf 98531217785703672605851654) (lf 131956832239816) (lf 1695751)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 10847144907794593103878) (lf 1695949) (lf 68726792429613)) (node (node (lf 1695919) (lf 105565599039546) (lf 1695919) (lf 1695919)) (lf 11879702701) (lf 51132995510293) (lf 2007251)) (node (node (lf 100615582834835) (lf 15302516836) (lf 100615582834835) (lf 100615582834835)) (lf 3825655861) (lf 68725718605909) (lf 69826371108926)) (node (lf 8191210140627843104918) (lf 9371810785588751483038) (lf 9445746397716005126304) (lf 3162443))) (node (node (node (lf 10000375941) (lf 139648178307096) (lf 10000375941) (lf 10000375941)) (lf 1450149) (lf 7315628109) (lf 139104127590605)) (node (node (lf 1204243) (lf 109964048269376) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 9003002018649834291348) (lf 16443547861)) (node (node (lf 88520954929301) (lf 123159664394326) (lf 88520954929301) (lf 88520954929301)) (lf 532539) (lf 139103322218701) (lf 141304224686273)) (node (lf 123708011454623) (lf 565315) (lf 59930162520133) (lf 3342687))) (node (node (node (lf 1122313) (lf 139649520484396) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 1695943) (lf 132507192090855)) (node (node (lf 1677893637) (lf 14227767363) (lf 1677893637) (lf 1677893637)) (lf 12550824083) (lf 119311441764553) (lf 8523833451)) (node (node (lf 6107389979) (lf 138553901154406) (lf 6107389979) (lf 6107389979)) (lf 1024053) (lf 105785658223678075989245982) (lf 3293443)) (node (lf 15235080355) (lf 97926090784102505085681668) (lf 56631426072614) (lf 12080701492))) (node (node (node (lf 95117487743109) (lf 139650057355316) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 8855446076609906966672) (lf 16175177937)) (node (node (lf 117110136283269) (lf 13893173320) (lf 117110136283269) (lf 117110136283269)) (lf 279253966913945622) (lf 8255168603) (lf 68727664902236)) (node (lf 2080595991) (lf 106115691405487) (lf 53332622835744) (lf 3326231)) (node (lf 125906229436579) (lf 8486430125394151096454) (lf 7449960547) (lf 14228185172)))) (node (node (node (node (lf 872488965) (lf 10201096216) (lf 872488965) (lf 872488965)) (lf 12282355879) (lf 1794255) (lf 132507057873125)) (node (node (lf 2214731785) (lf 12482895930) (lf 2214731785) (lf 2214731785)) (lf 16174686383) (lf 414377900465750036) (lf 2023635)) (node (node (lf 118209782161559) (lf 1966287) (lf 118209782161559) (lf 118209782161559)) (lf 3825639449) (lf 6510321749) (lf 9445881521099734106302)) (node (lf 53328528793625) (lf 4362592313) (lf 6913040483) (lf 3293515))) (node (node (node (lf 13221666949) (lf 105564659515436) (lf 13221666949) (lf 13221666949)) (lf 58827026571307) (lf 14832738501) (lf 9298240007368016167116)) (node (node (lf 10134659219) (lf 117660629778496) (lf 10134659219) (lf 10134659219)) (lf 3691405347) (lf 51682885648454) (lf 17114783975)) (node (node (lf 119307817394327) (lf 138552827412566) (lf 119307817394327) (lf 119307817394327)) (lf 8389091381) (lf 1135028616763703500) (lf 1157564759124345024)) (node (lf 123708011454609) (lf 1614019) (lf 59380406698020) (lf 3244399))) (node (node (node (lf 9740205138888510980100) (lf 12080144436) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7315234829) (lf 53331750395977) (lf 140203907735727)) (node (node (lf 46730922074117) (lf 15033983072) (lf 46730922074117) (lf 46730922074117)) (lf 99517749035156) (lf 119311441666201) (lf 8255135803)) (node (node (lf 102265185853586) (lf 139654889193596) (lf 102265185853586) (lf 102265185853586)) (lf 69823350956091) (lf 140202833862871) (lf 3211529)) (node (lf 1351717) (lf 117111478853765) (lf 16175128805) (lf 12483354682))) (node (node (node (lf 112161729912964) (lf 13087719478) (lf 112161729912964) (lf 112161729912964)) (lf 12819243183) (lf 5704933395) (lf 17248952497)) (node (node (lf 1237015) (lf 125357748158536) (lf 1237015) (lf 1237015)) (lf 105015642841255) (lf 16846135515) (lf 1153060609606975708)) (node (lf 6375858207) (lf 106115691372703) (lf 123710025212065) (lf 3326245)) (node (lf 12148056197) (lf 44535120453641) (lf 15906726115) (lf 15033491552))))) (node (node (node (node (node (lf 1106053) (lf 1966087) (lf 1106053) (lf 1106053)) (lf 125905692565637) (lf 14564270279) (lf 15772442795)) (node (node (lf 1302673) (lf 117659958689846) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 14698586323) (lf 811091)) (node (node (lf 47832447000599) (lf 14227767375) (lf 47832447000599) (lf 47832447000599)) (lf 855784546461073558) (lf 14698569883) (lf 69827243663455)) (node (lf 14966595743) (lf 105015911309471) (lf 141302345474257) (lf 3244331))) (node (node (node (lf 2483200005) (lf 116558433779736) (lf 2483200005) (lf 2483200005)) (lf 8486322024707295297670) (lf 1053962173398220994) (lf 139104127639725)) (node (node (lf 9731940489) (lf 125356808634426) (lf 9731940489) (lf 9731940489)) (lf 106114751766673) (lf 121510599237781) (lf 1859795)) (node (node (lf 7896026205551422750854) (lf 117661971955796) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1126004372998078634) (lf 6241820749) (lf 141304359002353)) (node (lf 6510092321) (lf 106115624206496) (lf 15772459235) (lf 3227987))) (node (node (node (lf 188423) (lf 116559775957036) (lf 188423) (lf 188423)) (lf 129205167038635) (lf 15906480269) (lf 1957999)) (node (node (lf 14161240211) (lf 138551351017536) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 9076798002144061571270) (lf 16577650871)) (node (node (lf 720660063086346376) (lf 138553498501216) (lf 720660063086346376) (lf 720660063086346376)) (lf 532533) (lf 69825498701911) (lf 3187075)) (node (lf 2617548835) (lf 46734412161093) (lf 15906676901) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 116560312827956) (lf 110511187435657) (lf 110511187435657)) (lf 1062946280693907620) (lf 132506252353741) (lf 9372026984762365821102)) (node (node (lf 46732801122309) (lf 1966147) (lf 46732801122309) (lf 46732801122309)) (lf 134152566636692) (lf 1008925627905638600) (lf 17114816747)) (node (lf 761889) (lf 69823350956063) (lf 8265145767599913156766) (lf 3244303)) (node (lf 55528894275589) (lf 1630279) (lf 1974501) (lf 1597575)))) (node (node (node (node (lf 1204359) (lf 17046683655) (lf 1204359) (lf 1204359)) (lf 56628540137507) (lf 7969930299079227113608) (lf 68726792478821)) (node (node (lf 1433735) (lf 16107618358) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 8043744303020015894674) (lf 2023669)) (node (node (lf 84023517438318590189256710) (lf 15033172047) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1107989974220062870) (lf 53332555817045) (lf 69827176546398)) (node (lf 12819095703) (lf 140200551833775) (lf 9445746397716005191888) (lf 3227973))) (node (node (node (lf 10000343173) (lf 126454038577176) (lf 10000343173) (lf 10000343173)) (lf 11879637129) (lf 7315529805) (lf 139104396091597)) (node (node (lf 11879587985) (lf 139650460008506) (lf 11879587985) (lf 11879587985)) (lf 16174817457) (lf 9003002018649834406036) (lf 16980549861)) (node (node (lf 252215324504653832) (lf 16107864148) (lf 252215324504653832) (lf 252215324504653832)) (lf 9224227823600260169882) (lf 139103053766869) (lf 141304358904001)) (node (lf 53330676293649) (lf 1153027620231053472) (lf 15772442787) (lf 3211615))) (node (node (node (lf 1237127) (lf 126455380754476) (lf 1237127) (lf 1237127)) (lf 129205167022243) (lf 778319) (lf 69826438291503)) (node (node (lf 3556941843) (lf 1695811) (lf 3556941843) (lf 3556941843)) (lf 12282388643) (lf 9076798002144061472918) (lf 8389615723)) (node (node (lf 972865490711134344) (lf 138553766936676) (lf 972865490711134344) (lf 972865490711134344)) (lf 1024065) (lf 69825364418591) (lf 3252619)) (node (lf 12013838499) (lf 55531042086981) (lf 61029808136231) (lf 11543085063))) (node (node (node (lf 3020005381) (lf 126455917625396) (lf 3020005381) (lf 3020005381)) (lf 1062946280693858444) (lf 132506252353681) (lf 132507192107217)) (node (node (lf 99516071190661) (lf 17046683715) (lf 99516071190661) (lf 99516071190661)) (lf 30239992635415) (lf 1794139) (lf 16846119099)) (node (lf 2214846487) (lf 69823216672815) (lf 53332622934096) (lf 3211543)) (node (lf 12148056227) (lf 98531217821735768159698950) (lf 1925227) (lf 1105999)))) (node (node (node (node (lf 1597603) (lf 100065759117336) (lf 1597603) (lf 1597603)) (lf 11745419427) (lf 1679555) (lf 59930162339885)) (node (node (lf 927837191354318982) (lf 12482797626) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783085) (lf 50583239802948) (lf 2007219)) (node (node (lf 118207768879251) (lf 15435874383) (lf 118207768879251) (lf 118207768879251)) (lf 4362543159) (lf 6241869909) (lf 572024230268092478)) (node (lf 1318945) (lf 9371810785588483047582) (lf 9445746397715736690848) (lf 3195211))) (node (node (node (lf 11074117765) (lf 98967589650476) (lf 11074117765) (lf 11074117765)) (lf 1351817) (lf 3984911095072614285324) (lf 139104127590573)) (node (node (lf 1543675923) (lf 12885549120) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 1761367) (lf 16443547829)) (node (node (lf 84122774184073) (lf 125358687682646) (lf 84122774184073) (lf 84122774184073)) (lf 8389140539) (lf 139103053717709) (lf 141304224555201)) (node (lf 106113677861009) (lf 581699) (lf 59930162520101) (lf 3178861))) (node (node (node (lf 40133852209157) (lf 100067638165556) (lf 40133852209157) (lf 40133852209157)) (lf 1417261) (lf 1827023) (lf 140203907735787)) (node (node (lf 3556974613) (lf 14228676692) (lf 3556974613) (lf 3556974613)) (lf 1482805) (lf 119311441764505) (lf 8523833435)) (node (node (lf 102815008776339) (lf 139653412798566) (lf 102815008776339) (lf 102815008776339)) (lf 1024045) (lf 123710025195735) (lf 3326211)) (node (lf 12013887651) (lf 97926681079912863791333380) (lf 60480052314150) (lf 12214255623))) (node (node (node (lf 112711552868493) (lf 102266795671606) (lf 112711552868493) (lf 112711552868493)) (lf 7449600047) (lf 1728595) (lf 16175177905)) (node (node (lf 810731505810817156) (lf 116561655005256) (lf 810731505810817156) (lf 810731505810817156)) (lf 252231819058266134) (lf 4501428942933745877018) (lf 141304224719085)) (node (lf 6375596059) (lf 106115691405471) (lf 53332488618016) (lf 3178789)) (node (lf 12148121765) (lf 8486466157489704943750) (lf 8255299691) (lf 14362001415)))) (node (node (node (node (lf 1409359877) (lf 13087473688) (lf 1409359877) (lf 1409359877)) (lf 15503581351) (lf 1925327) (lf 139104396091627)) (node (node (lf 3288473609) (lf 13893058618) (lf 3288473609) (lf 3288473609)) (lf 132504104607919) (lf 50583239688212) (lf 2023603)) (node (node (lf 118209782145171) (lf 16912449615) (lf 118209782145171) (lf 118209782145171)) (lf 4362543129) (lf 68725987057741) (lf 9445881521099733975230)) (node (lf 53330676293663) (lf 4362592289) (lf 7181475939) (lf 3342667))) (node (node (node (lf 13221798021) (lf 11543273516) (lf 13221798021) (lf 13221798021)) (lf 10994520702001000833058) (lf 15906480325) (lf 9298240007368016167084)) (node (node (lf 10403094675) (lf 123158187999296) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 51682885648406) (lf 17114783959)) (node (node (lf 119307280507017) (lf 139652339056726) (lf 119307280507017) (lf 119307280507017)) (lf 483373) (lf 1826911) (lf 1157564759124213952)) (node (lf 864779649745617040) (lf 1630403) (lf 55531914428452) (lf 3285391))) (node (node (node (lf 9731907717) (lf 13087703092) (lf 9731907717) (lf 9731907717)) (lf 97318390292645) (lf 53331750395921) (lf 140203773485287)) (node (node (lf 46732801155093) (lf 15301640259) (lf 46732801155093) (lf 46732801155093)) (lf 134152566751396) (lf 123709622493385) (lf 17114833147)) (node (lf 119857371898002) (lf 35738356211759) (lf 123710025162911) (lf 3326217)) (node (lf 55528357404707) (lf 125908377182341) (lf 1892581) (lf 12885426183))) (node (node (node (lf 253969) (lf 109963377180726) (lf 253969) (lf 253969)) (lf 16040468655) (lf 6107619411) (lf 9445818464107209818288)) (node (node (lf 30238247673875) (lf 126457259802696) (lf 30238247673875) (lf 30238247673875)) (lf 105015642841239) (lf 14832853147) (lf 1153060609606910172)) (node (lf 3468267126628559306774) (lf 140200686117047) (lf 123710025179297) (lf 3211559)) (node (lf 15369412773) (lf 44535120437257) (lf 16846266603) (lf 15301640199))))) (node (node (node (node (node (lf 1204357) (lf 1966215) (lf 1204357) (lf 1204357)) (lf 125906229436549) (lf 13490512009) (lf 16846250155)) (node (node (lf 1433745) (lf 123157516910646) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 14295916691) (lf 811059)) (node (node (lf 47832446984211) (lf 14228774996) (lf 47832446984211) (lf 47832446984211)) (lf 1107989974220161190) (lf 16846119067) (lf 69827243663423)) (node (lf 10671579287) (lf 140200551866551) (lf 123709890896033) (lf 3178801))) (node (node (node (lf 4630683653) (lf 117657945423896) (lf 4630683653) (lf 4630683653)) (lf 11879637157) (lf 1679437) (lf 139104396091621)) (node (node (lf 10805715085) (lf 126456320278586) (lf 10805715085) (lf 10805715085)) (lf 132504104607917) (lf 121510330671253) (lf 1859763)) (node (node (lf 1253401) (lf 123159530176596) (lf 1253401) (lf 1253401)) (lf 1126004372998078618) (lf 8389369941) (lf 141304359002337)) (node (lf 35736342700049) (lf 140750441922736) (lf 15369789603) (lf 3277139))) (node (node (node (lf 319495) (lf 117659287601196) (lf 319495) (lf 319495)) (lf 102816082649251) (lf 1695823) (lf 69826438324327)) (node (node (lf 7748434236364146507923) (lf 139650862661696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170915) (lf 8191327264458147414166) (lf 1144050110474928310)) (node (node (lf 7969714099905612644488) (lf 139653010145376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8389140533) (lf 53332690001951) (lf 3195139)) (node (lf 3422855203) (lf 55530505183301) (lf 9003074083391570215076) (lf 3219847))) (node (node (node (lf 13490069641) (lf 117659824472116) (lf 13490069641) (lf 13490069641)) (lf 8707655931444491223180) (lf 123709085556881) (lf 9372026984762097385646)) (node (node (lf 99516071190675) (lf 1966275) (lf 99516071190675) (lf 99516071190675)) (lf 1499191) (lf 977398781112287384) (lf 17114816731)) (node (lf 761877) (lf 69823216705591) (lf 9371954918371161129118) (lf 3260687)) (node (lf 10773132750418740527108) (lf 56630687899719) (lf 1876169) (lf 13422362631)))) (node (node (node (node (lf 1335431) (lf 17046757502) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 876621) (lf 59930565189677)) (node (node (lf 1433759) (lf 138550679928886) (lf 1433759) (lf 1433759)) (lf 35737416605713) (lf 1744981) (lf 2056437)) (node (node (lf 84023517546408279781031942) (lf 15034081376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9076653868811560468630) (lf 68725987057755) (lf 69827176546366)) (node (lf 14966579351) (lf 140200551833759) (lf 8302034753247350751392) (lf 3211591))) (node (node (node (lf 11074084997) (lf 16107372568) (lf 11074084997) (lf 11074084997)) (lf 1450151) (lf 6241755205) (lf 139104396091565)) (node (node (lf 14027071633) (lf 12885450816) (lf 14027071633) (lf 14027071633)) (lf 16174686353) (lf 9002984002601856041108) (lf 16980549845)) (node (node (lf 252219172996694024) (lf 138552693194836) (lf 252219172996694024) (lf 252219172996694024)) (lf 4362559541) (lf 123709890928845) (lf 141304358772929)) (node (lf 106113677910169) (lf 140750441808032) (lf 8634112179769926238370) (lf 3244383))) (node (node (node (lf 1368199) (lf 16107536428) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 909391) (lf 13503516619794991923246)) (node (node (lf 5704425491) (lf 1597519) (lf 5704425491) (lf 5704425491)) (lf 12282388627) (lf 9076798001593970114710) (lf 8389615707)) (node (node (lf 972865490711117960) (lf 139653278580836) (lf 972865490711117960) (lf 972865490711117960)) (lf 434221) (lf 105784551419033653416149022) (lf 3260675)) (node (lf 15235063971) (lf 55530505150469) (lf 60480052543558) (lf 11543830572))) (node (node (node (lf 5167751181) (lf 16107601972) (lf 5167751181) (lf 5167751181)) (lf 3288719399) (lf 8855446076609906966728) (lf 17248952559)) (node (node (lf 117108257235077) (lf 17047249022) (lf 117108257235077) (lf 117108257235077)) (lf 34638307581975) (lf 6376104027) (lf 9372081034554964132026)) (node (lf 4228128799) (lf 69823216672799) (lf 436900847076114464) (lf 3227927)) (node (lf 15369281699) (lf 127008023060679) (lf 7449976939) (lf 1695879)))) (node (node (node (node (lf 873787397950718084) (lf 102264782405656) (lf 873787397950718084) (lf 873787397950718084)) (lf 12282290339) (lf 1794253) (lf 13429720636300764741676)) (node (node (lf 1187857) (lf 13087752250) (lf 1187857) (lf 1187857)) (lf 132503030849709) (lf 50583239802900) (lf 2056439)) (node (node (lf 100615985504407) (lf 15436734566) (lf 100615985504407) (lf 100615985504407)) (lf 3825655833) (lf 53332555767885) (lf 140204310388927)) (node (lf 2214846489) (lf 9371806279240076607646) (lf 9445746396616225063072) (lf 3244363))) (node (node (node (lf 13221601413) (lf 100067101294636) (lf 13221601413) (lf 13221601413)) (lf 96768164659336) (lf 14832771277) (lf 130307497500845)) (node (node (lf 5570207763) (lf 13893107776) (lf 5570207763) (lf 5570207763)) (lf 3959857203) (lf 52232641470487) (lf 16443416757)) (node (node (lf 119307280507029) (lf 126458199326806) (lf 119307280507029) (lf 119307280507029)) (lf 3959857197) (lf 1008927827197329612) (lf 141303419248833)) (node (lf 123705863905425) (lf 680003) (lf 59930162274341) (lf 3309933))) (node (node (node (lf 40133852274697) (lf 102266661453876) (lf 40133852274697) (lf 40133852274697)) (lf 3288703013) (lf 1958095) (lf 132507192090799)) (node (node (lf 5704458261) (lf 14362001475) (lf 5704458261) (lf 5704458261)) (lf 3557072917) (lf 123709622509769) (lf 8523833403)) (node (node (lf 120409073901723) (lf 16913399932) (lf 120409073901723) (lf 120409073901723)) (lf 1564735) (lf 140202833862875) (lf 3350935)) (node (lf 15235113123) (lf 117111747322053) (lf 15503777959) (lf 12214919222))) (node (node (node (lf 112711552835717) (lf 105565330604086) (lf 112711552835717) (lf 112711552835717)) (lf 11879702699) (lf 5839167571) (lf 132507057660081)) (node (node (lf 954846693886673028) (lf 117661166649416) (lf 954846693886673028) (lf 954846693886673028)) (lf 279253966913847318) (lf 14967087323) (lf 9445872513900345131228)) (node (lf 4228112407) (lf 140200686117051) (lf 123710025212121) (lf 3227941)) (node (lf 11611185285) (lf 1646665) (lf 4501501009324950700074) (lf 14362402902)))) (node (node (node (node (lf 2483101701) (lf 109961363914776) (lf 2483101701) (lf 2483101701)) (lf 15503646887) (lf 1794243) (lf 132507057873069)) (node (node (lf 5435957257) (lf 116560715481146) (lf 5435957257) (lf 5435957257)) (lf 12953460909) (lf 121510599237843) (lf 2056419)) (node (node (lf 118209782210711) (lf 16913129596) (lf 118209782210711) (lf 118209782210711)) (lf 1531963) (lf 6510321741) (lf 9445881521099197104318)) (node (lf 4362346521) (lf 292768064398032928) (lf 6778806307) (lf 3178833))) (node (node (node (lf 7231862348606289805445) (lf 13087637548) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96218878664867) (lf 13758931085) (lf 8855504637150434525356)) (node (node (lf 12013707411) (lf 125357211287616) (lf 12013707411) (lf 12013707411)) (lf 3959840803) (lf 47834259308566) (lf 17114783927)) (node (node (lf 88520954912905) (lf 125359358771296) (lf 88520954912905) (lf 88520954912905)) (lf 8389091373) (lf 53332690034775) (lf 1157564758318907584)) (node (lf 1008894837821472912) (lf 1728707) (lf 59380406452260) (lf 3309935))) (node (node (node (lf 10268778629) (lf 109963242962996) (lf 10268778629) (lf 10268778629)) (lf 130304007577771) (lf 53331750363153) (lf 140203773485231)) (node (node (lf 3556941829) (lf 15302418532) (lf 3556941829) (lf 3556941829)) (lf 134152566751380) (lf 123709622493337) (lf 16980599019)) (node (lf 119859250970779) (lf 35738356211743) (lf 140202833862815) (lf 3195149)) (node (lf 55528894275619) (lf 8412634141899923931268) (lf 16175128777) (lf 12886007872))) (node (node (node (lf 385055) (lf 12214460470) (lf 385055) (lf 385055)) (lf 11745452199) (lf 5839151123) (lf 1007715)) (node (node (lf 47830433718291) (lf 16107765832) (lf 47830433718291) (lf 47830433718291)) (lf 105015642742935) (lf 14967070931) (lf 1139548161054703836)) (node (lf 10805829787) (lf 140200686117039) (lf 123709890961617) (lf 3227943)) (node (lf 15369281669) (lf 43985364631620) (lf 15906726059) (lf 15301927012))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15143884a25906e286441d4a1382fe0c9c19581831425288e1c383089443086c1c18304943f1b7c50ec6e10849286e1bf8381012928661b88308942f086c04a4a1584860992509c281012928463588a0f83e20b72506c60b0a161bda505c6bf071e0c22504c43d08761bda503c6dd0ded28162f4880694070c544464a0187de1b0426549ff861227f634b832693f71cd41d749e593ca22ca4fcc9b5117d27de10b82cd061527d610a823693e70df435f871a93e30ad418982d893df098c132844500f127b61ba809493d7086c4efc9df06f227a634e830c93cf085c166830493cb17a446149e384f627860c1809493bf0de418249dd8bd2213a4edc299012927660f682dc93af0ddc19349d586aa0cf445549d3858e0b724e8c62f0df1051e0dc8146939f11dc24c49cd8d620b7a4e5c2c91393039c16f49c7853e07d411b49c5938a0a7c15188c2938b20ec156884e938726d442649c18d5a18d437c49bf89c203a40a549bd8a3612724ddc29f046d26e635186fe936f1ac416e48d591aa005a4dac59b0b7926ce3f98907012926c624380c692d7232c3f4896a912f225c3ed8016935f1c9c45e49ad8bd224b24d5c81f0bd220ba4d4c85f134f17a443749a589c6268e0dc814c93431ac435b892e933f062c0ae499d81e2266e34e82de93330d9c3884997810210443b187c70f292656183830b031a048a4c9c6dd0df1264624184ca931f0b2407582de931b0f74258498b8a3626260d28570930b0b7416f80eb12d525d637186aa92bf179447f48f185920b1c00b4755830e030c09047498a8a15c236cc483099117c624184c4896f06dc04a40a9896e240405486590fd223cc32d86450be221f44c286d9062e0c5440f88b3055a1d241c0875501291b664c284b7120202a432c85f110fa195432d864512ea1c7435e86d88e9326241d646d990fa23dc34e868d0fd223cc46586d9012a1d244af881e8ed711dc3a5c527092d1d2647e81051316082c3a488b3055a0eb43b5819500a604ba3a4c7490e96226415c835905e51d2e06487e911960c9c171815512d51d260cf812a8db323f443e88f7055e0e9c459898d0eaa207c082898b11ee041404b88f3119623c446487e7041e08344c78689057a12f43a48991025604b40d5802111f2126436c874b11e91d2600187430e8e1d143a487590ec6016c0408171025d1d5615780630ea9263e04b88f711e6232c47887e7024e0414179835f01021d843b187450e921d643a3898f132204ac0d588f90db211b42ca874b09cd264647988cb003a036c09788f5035623e43a586d8931f1fa446588c90fce016c001812d016603244b582e2931b0abc05587549317174434382f48eab23f43b5820b0ba2166c3aa49758cb21fa4479865b06ae0d34459838106ee025444c82b105720bc4105876b01560eba3b5c8fd046e07d442081db03fa23ec2cd89748eaf02043ab876a930b12dc4c28900931306bc0da8094930f14842b8498586a6217a4c1c1d1044925fe0d981bb012917c625b89010d7e17c438e49758c2616ea3dac26d04d2072c129474b8a5214bc21246d988da164a2f8c37d11660e1c19a8898896f25fc34686b10e3a217c25b887d06fa0e1c459832f113112de4bf868d0e3a1ac442f89750d5a23ec054865911fa0d5c35788f50d261fa447988cb07e6196c15a85f111ee12dc26745f1856a25d42cd83570de223243f3847705e60bc434581070212083c10686d90be21d2c3a6c0e305b11d2e0f081e50b6e000c24a874308661d143da86188db31fa447988f111921f9c2dd85b903ca0f3400187470e961d243a687630f2e020404b80950716226436c86db082125fe4bf80a8930319ac37b497f8cd61be24bec1cf0b5d25ee00180810e8e1f1c3b1497980061d343a5497586320c4c459837d10f91e1e2968535084912de07d82f281531e1c48080a910821c6435d88fd0d7a1a7434d868d096e25d437c4977810a021c1c8497591ee23cc465860b0c4e187431688fb084a166c2dd85b903b607841e1885f12ea23d423b86fb0a16125c06482e292eb14b425484b101e213a225bc7190f0e240434688f3119612dc30e862d084a14ac37d4973800610443a587c30f2d12de38c868d0f0e12da4b8c1b5075d25be211853a8f0f02a4420871f0f0e22cc1bb833f11311e1e054834b10811d562f288fa879f000c3ab875481531c7c38c80a90c5e2404346869d0d7e21f44b786bd11ee0d5c3f488cb069a22cc1bb889905720bcc082833b103e257c42f40a98e321a3438f80a907120dfc3c340a98e321aec47e868d0d3a1afc43e896f0e3e1af43f488f301520f3c04a838b07021e1e44c88b3066a12de37c89008523020414887610f8a1e1a1e7c87d11ee0d5c47888c90fce025c154867d08b211b447c86f9120212dc33f86d10d9a1b3c44c837711660bc41798965041e083408380810bca1d8c47d87490e8e1e5400184110c220f3c2dc44b785e6179447d859b0d1612dc290856c81531fa447982b9056a226442f838b012a0aa433e80a903ea09b24b7c31310be25b60fa82dc92d707b40fd801692d32264452889f079212524b3c1cb049e1086210801692cb04242a3835f12c712f434482f292c3144429f857092bb257418e8315063221ec40a885512bf1a7434682dd05be039c07681ed002d25763eb83150fbd) (ReplayFast.packedGroup 6 0x436022810c84fb115c13e4a6988aa29a2532c6af14c928461638a10931f1adc4c7406b809601aa238c45108e111ce228847288df11442374123809a048a092c04d024904860268120930709fc4c1466388ae198a112c04f0449159e22a8566891b0efc24643df87760f7a1f0c3bb07c1198622b86608ccb115c332466788ae199a4bec3c112f916be1e085ae8ad311542b4456588aa15921fac3bd07e919a622b866887e70ef41f94b0185062c02259c04b0965296622a8a588eab01343aa4b7d86fa1cb41d64b7b8b3617425bcc37d0e5e0eb25bbc477020a12f2194c32901011d1e3a3800296eb017411b4b73819227c25b8c6450ba12dbe28c86f296db146456749e3815a278a5b5c6cb0de50aa608e8308852f0aa414b809496d3090c1924b678dd60c923cac4110c9e1e543e387b8944b0b2c17386c5023628925b2c0630e42053c221803300f52d8e362811f06112d86351871c96bf13ec27b871c96bb110422182688c03180438e821b0d460c1a583c89d160d2d6e1658b598dd62d5e122832496ab076c1324b53886e110433e4b5181ba2b3a5a6c6eb0bf217fc5a6871a969f018c0a24b4d8d3a0c925a5c15d064d2d261bb871e968f15342a58996968b124424a4b43909617944274b418ada0fe425d4b3f8fee14f42634b37810e02141cb44cd8e5e2cda263c4c70d3613323b3c0fb02910ca63de876686470ca43518322967b13ec27e832696770d5c57c880f13da22b259cc313063620521f1c3bb07c52cde1bb83aa966b11dc24a45b38b661a2a248c685092216f250bc309060e045c50b4b3384360c1a598c03901f12cbe1ab86450e1d2cb627c84f709892cae1bd83790129276e15589da8c031afc38f871d08ae1a8c3008307043e198a594c2ff046d2c9e1c6838f01292c9623585949647046c0a64b2188ee2c7e1f384be963b239c2124b1b8bca1902390c06301611c7e39086970e3d2c662f484e6962f038c55b4b158bd222ca589c68d0e312c461be83a6961f11dc25f4b0d8c26252a585c31311192c2615583ae960f1f6c04a4b058bca230a581c6c50d552c06301824e95ff07ac121826295fb090c0ec4afb88fa14fc25d4af98d961c423a1c7c50e86000a3c6c7c30f192bde189887695eb03ec25f4a758d420efc34986fb0df213e453a4af38d2e1a34578c62d0ded2bbe26584cd0912159a571c29f074d12ce055802d027e01aa094c4b10956120c274402f95c602ac40784b310e604a446381af00d600b401782da825312cc4398129027e0b6c1a481f510a512ce25981af15db0d1446344b380a612ca3cec79d08212bae16282e295d30ad417a4ae78d3612a2571c06902512786296850891e30c2c184828513c108a6182830904521a341704129815606540298833101e23bc4918ae3019200b4098812906360c5c18e80fb046221cc44888c711e227ac182837b01292b8e516880f0156014c035802f15c612ce419819509652b96338873895c70b6c4394ae18d6e0b8435484ae89670c6c06a8130895712ac34984b295bf03ec0954add8792126256dc5a10b4625ca56cc519092d2b5e340849695671ad45594ad5820203f44bd4ad3856a0b62568c20b06152a961e48aa4959f0b643448496959b14f42674995842e2652565c10505e52b261f385d2958f0a9414a8094951b06842ba49858dba23bc407868f154e24c4351898515192876082812a8ec71d8c04047878dba248c36f88ef154e24c43c3868f14392b162cd85ce958703c416f4ac186ae0eb250eca1d12b12afe08a80c6957b17a44814abb843e0c1a553c6dd154e2a0a55cc22b06152ade23b8496956b1ccc4ac4ab383fa0b72558c20305c52abe21f85c6954f1b745538aad950e253a555c11d06152a9e1e48aa68f2f1e5c2084aa7954e2a34351868f05bd2a9e0648aa703b62a62554c5e112b12a9e54686a30d1e0b72552c59b0b712a8e35086971543046c2654a9f835604aa54ec0e31537146c54a4a998b7a1a1424c4a978792273a54ac3c909392a4e14f826c9523046c1844a8f81ba1262546c6dd10e61b8c545c33911592a2606e82d8950f17944ac4139827208da542c3c9150728b44814799842e0c1a3a8c4110ea21e62540c27f03a2094a53fc67f0b7509ae122826a896f06c425b42e582360c2a16dc2db0d2a0b9253ec045008e0bd253dc6cb144d29e619283230dda061c0ae4a1f943a1be421d8a1e94cb14b45324a7785960dc41934a75888217fc2124a73817a29c627e815c94df06d415583ac94db1ad4535c2c505b929a60c28a67815a0252532c4850961298e08b809494c31214254429b8536025252fc0ef095d1e4e158829d012909f6056827d01291d163a28793082129762cd85ba87e30fd42f183f0943b1bf437d861d0c5a287204ec09d01360e7a52dc5ef0be616e252cc18b0a06159a52bc47709790ffe200809f07fd2956341871094a724b4398892693f70d9c1794701837227ea37ec6fd0d1e1c02528c73113a129161208a44949f1a7c37f4a4d8d8a0c22525c729132529261f784ce948f1e542084a4587060c92521c331115529063588a3f85860b7a51ec6bf061128ee16289b694730e241c58094946f17a44a14a358e4e28ce2ad86bd0e3928c628c849c945f17a44464a2d8bd22562515c6e30dd2256a4f6c37313d928a639988a8944f)) (q (ReplayFast.packedGroup 6 0x317e1b0871098bb19142e74c5b854e0eaa62cc5450e19315e24e8be1078a265a62ac2a7075d314e2dc86850929314610387b08be717cc3454c4f86ce2f1a626c6290c362e72625c47b0931260e29e8af88caf195c33e416d82da05e42b842bf857e260a160c2c1189311ec3454c478b3a16e2622c6850ba5310e32a86e50e3131063cb859f12f130fe35a820305b930f619a833b10b130ee1b3870e8c2f185c61cc4110f6d30de23c84948c97192c3874a3d86fa28f261ac449089a15b2619c2c910b930c61db83b3092929f653e87d4985f244446e87fd132d30b624486aa98571ac437d4a498d8229225f1c3af17c60ea2614c6b51299309e48f80150016004c43d4c258a7a1c4246ac90711a92e8637086df1046002c5d04c238d5a189c37b4bb5983a2ed2610cbad0c5a230a60fc62f0c722c7260ec6270c662c7648d8b1c976b252c489862d002a002c5da4c1b90de189c4354c038c5e300a60cc4690b25305e42786271095305636f86e1175d304e07d830898230dbc1b687629743208c36f86e11741303e5f582b910f13036286857080870114021812e98171ca439a8946935f26bc4634c09980e25643988946980f1c9c3928942980b10ac214849c980718d44a54c01877e0f043554bff889211342b94bfd886212725fdc497085e12625fcc7350e66250a0b8c165092d054e23c81530a2a05c427a4bf782e2153a5fac3b7076612625f9cab5118e1c944614ab58e522ad25f8c6350d5a1bfa5f7c7ad0a9d13be0cc8179025505c623c84ef092d05be0b781710e212fb6227844d0e192fae1db83b90d150dae36b854906d5293e52785c697d3080416d4be78c161bda5f2c35b0e212f8e1bd879297c311e4286849686d70dac3884bdf8dbe188437f48d5801623525eec53d09792f6e1d783a906f62b1a5ecc94117af2f4c49b4bd581f60c3a5d6c8b717592f4e23b8bca8ea70d8c1b2875297a311843a2879e979f1b5c1ad8a26975f218c5d74bcd91020054005801310b92f2e06b8bc98a36125a5e3c6d7144d2f16008800901ed2f0e16182dc9783143428b879c977f1d4c3c883ea977b166c2e94bbb87922a625cec00b17392ee631786fc975315042a489969737241c5d48b9a976f210c427862d174f002c5d34bb580261f0a5d9c47b092d2ec643186fd0df6187431686e1175f0054009800b0fc12eb600a8013001620fa5cfc89d173d2eae04087bf0c9d283e1638a0e973f2e7c5d4c6fb0dfa1b7c370863900152e9e00980150f612e960ed82dc97471a942624ba1802a004c40e4b9f8df61bf436f86e10c722e7600a8013112d2e6e37d86fd0dbe1b8431c88d5802a23525ccc53d0ae12e5e199834910712e560c380c302492e4e34786a109591ece3ab87b28f4f0ec43d3897a97230b2c12181eb042e076434c830b060e045c1c1809500c60a8411b4b8f81d2044c08881451442018c04a4b8d86e22e2e14f83a496b30b4c5ac80129713121c16984ab095202f45c3c68f064d2e1626384c90d820fca5c1c6b30b4a1aaa55fc0e9157d2e06376815714ed2dfe220843d0961291e37688db064d284e374832493fb017405849d78dd2275a4f0c69d13f9260e2cf868a91df1acc2e3411185a6121c0888155018d23ae34786a1095d239e34a86a90961238e15a82f291bf0ad417848db82b2107a46cc9070486091400588d580261fca468c3bb09611d0e12082430f5202520f4c74312f21dd43cb861103d1233e45b8245001622dc1218245002620fa458c08b1425005e40380168ff71fec458487b901621ea40ec7cb103921763eb885c907f1f7c41f47e18fa61f823f9c7f311a91f1e3fb87c68f8b200c3e247c38ffe1f0a3dec80f0f791ec63e787b08f571fa43d548cb8dc227821f8c45307e110963f784248f4f1fb43d3478980821e221dec05107790ec63f183b08fcb013c4c143f588a60fd21f9c45307e51ea63f787a887db112c1f643eb88960faa1f4c44b07d10fb61da83ec87d70ed41f543e9876a0fa2212c7e50849005600a84248017002c21240138026109200bc8e7002d22c646d801690f723ac00b481d903a005a42ec87b002d20fe45880168fc3217400b47c791b2005a3e2c8e3002d1f0e46f80168f7b23bc00b47b1907e005a3d5c8cb002d1ea646880168f4f233c00b47898fc2005a20fc41f002d0ef61de801687630ec400b43bf877e005a20ac415002d0eee1dd801687830f0400b47838f121e0a3bdc7890ef51dce3c487728ebb1e243ae44118f621042040c7b10101000e3d880028e9f1ef43a744818f8612023bfc7c30efd1dde3e187768edf1f0c3b747918f861e423d2c7c7148d1d1e3e387468ebf1f1c3af47618f8a1d823cdc7c50f5512063d284808ed31ea424047658f4e1202208c79b082102063b480808ec31d8404047538eca0202001c75300051d3e3a7800295ab011456a4795889e1e5256dc3b915b5287e1dd8a1e9427024450949ff859627fa4aec39912b9278624289e084d7189413543f1877a0fc2522c2cb148928861658a2093f70ae44fd4211808e0842085c0450215084e023821289030edc2404651889e1942230c44908c10f561d983d48c9f113c3274553889a154a2a7c44d0a9d1546226855087a70ecc1e9405b8086016a02cc04300b10fb602483ec87d701241f543e980920fa2087c045021d) (ReplayFast.packedGroup 6 0x338635e8ce095431b145504abf89162afa5dbcc1d176d22c604288b095571b145554c1f8d8a352a5efc6ad17bd30763128c1e9817188460e49af981626ba60bcc03182d36263998bb8974f210c5d34b9d913a2e72088c0e90221175e02785d699f71bac67d4cd7858a335a1f8c05107e10fd602883f487e701441f94d878d2e1a6414082890c11359e491800b1acd361631789589b0709041924d8189ee15a26bfc60b154935f60ca81489af7166c1e485bc9af303240a54d7781da35d60fd82e09ae733b40924d71848a0caa017c02f038135be31286f89adb041464a4d6b87ce240a6b4c3cb03ca16f26b3c923002a004c3de4d1b86e60cac0e5824e948f05641698011000e108c5238d1b065535964f0832b1ac70dcc1274cab995612fa6b0c63504d92dd61558b749abf0dc416583069abb07dc5ba4d5b8d8a341a202c4cf080a132263cc5450a8231e26acc6c90dfd16961ee85c7149e169429685350015355e31086f89aab2cac5b180949aa70b2c10d8383060d354635484c49a9f0c6c18b88549a9b035c54d4995802226526a5c48b023a133a6a4c45f035a15d26a3c45f0ae535162cd8ac89a870f1c1e589729a8315145138681097534fe185818d060d34f6365870c9a771ba41c3871a9a4310646904d39859e048a69bc71b0e3206442b24d35890e34cc35482e09a6707b40fd83be9a6312bc256843b07bd34be026804f061534b610d838d060d265616689948f330b343cc4d2b81760c22622cc45097d34a66948871066e2142694c33b067e20d2683c0c31a0d349e159868a86c70d8c326870e9a4b146c2b84d2383da07ec3de49d9858e2762690c4230a6d347e37189e89a3b142c6154d1b8502093a68cc371074d345e2ff824e9a2b0dfc689c65b0e35344660887630a921c42687c54514ae0ba45134d0d859220fa685c45708aa1c62684c88d062221ba24dc3b70766126a50fc6ad0c4e287c37c869f0b8d341e0c3812284430b34110830a9a0b0524016814c8baf175c1f94d03859a0ef2680c0e301aa209267fc353068a2312555c2cf155527a61628326860b27a41824cfd87ce15142e7867f0e19299e0bf8a6699f71b8c3768c2699e30a0414281d8985b02440498396955f1b9c35e8c2c888b111455749d38d6a07cc4e94cc7884a004c00a83bf077a1f1c2ad86bd099e131426c8120991f1ab46474c8795ae1bca588c72d1621310624c86850b71144628885410ae12de63cb87650da61a2a514c20b046d119e66f83451126119c4518353115622645148a9d113d28a65148cf096c316746204a618d4212c2186c2ab05322cac04a811706191f6e08989be8e03046c36284d51321119e5b0834511261c0418d8817062621d416a85b114c21cd40dc889d0fb6321c5bc83ad16560dec2334a618e020c6c40b84d909c6137c450889919ce227a233c063029e053417f80bb023608dc01c80f90d5e14c42cb859108d6119c2b483df14c1321e44e87db05560a645958095022e33bc4f3814900be08b444b80bf06091c063808b6186a622aa380c70116c2205a380c34511261c041a788388e030a7c3804b61868a224c39a80d519f607840ef81e510722d8444f8c87113a1f6444a889b0a1614cc2958497093a2e7423d8479079a331a643c345190e224a67dc2d919e21a1c344889f0b76125c67cc60b19ef142c37e4cf582c6059c2ba4a638d86298a679c65513e533c61a78b61107133be08b814c99db053c0c0814a99d709c413785d099d3229c2f088a899cf038c54b4ce58d5a1bea643c735177222a25b0c6af190d09f61be86bf07520e9c5b0827c99c706540954ce18ab61cac38c409b813e026c2b94c4d913a313266fc5e91151337625982e099b70ff42dc4cd987ce13022a8c7ad0aa1335e16382c9112d335634484be99a704145904cd1819204c2667c18f0249317629e8c5c96c306040c28b60999b330c2dc4ccb86c633261b28996998f17b44b94cc58342261a661c67f0de53306100889695c303c45704cbf878616e25b0cb61061132f626584c5031e02ec0904cbb898e132c57786a903222d8a65cc1f5136d2b461598ad099631b4c6584cb788ee12ea65aca5505e132ce24184a899631b544cb4caf81f6131a656c053051a08da655c6850b9d32a62d486aa994f14b42564ca587b6297a651c10515961a2425e4ca187ce173a64fc6e1193b14b437d4b9f973e20e264dc6a10df125a623b848f12d1326607580f3112d321e64c8b9f0c4a321a64cc6f90dfa1b7c6434c97858e2652643c89d0a5a321a64ac1a10255323e44e8c950dc21b7c6478b9d0a661bf264ac6fb0df214ac6474c9383f607b444b4c9183f6108262ecc5d0e31323e44e86210c662e72646c0fb0a7a2e12645c6a9095932263c38c22990f14d45ce4c8583fa0b6a641c4e1095d32061a3833510ad31f623b847b0ba61d1c3c783e884ff09fc63e4c7f83ca0b625b4c2d116d131f60e8824e85370abc14d4c7b83ea29aa50cc03901ed1d7e1658a1880e301c43af876298f30fa463bc7910f2d31d60c0812098e712a4638c4ad172700ec1ef48eb91d610ec5c94c6f8d061c3a531cb2b060e0c241118a6298db0b0c1854c6b88fa11fc4b9497b859a0b3c1dd40ff820603fc4bd4c6985760af43a34c678d6e03c45754c658ab617c2631c6910d4a12ba630c65f0e35))) (q (q (ReplayFast.packedGroup 6 0x560358014956301ac59549e380d6278a548c06b164d28e60358a38943701ac50d4a7580d62cea50bc06b142d0a5e035829691e301ac4784a1980d62bba504c06b14e91e4e0358792896f01ac25b497f80d625fa4f6c06b13d90256035809493d329642644923895200ec256491f895212b45048b928a03140435546538b521bac329491b87460c2248bc50b0dfd10ae2b8842b0ae5244e07d890f85960c2a485c2c31565241e36282cb152123ce18b8aca916f00f41ef489d81c6125a440cadf098d218e0fd841a8ef304145a3400380061de40f3484387ce12ea3f7c6b515611d0e68d83268cf7059c0b1857088af0c1c6ad830488ab151452b417182c605c2229c6e30dfd114624383be883b15144c5441b81da0b6a209c0fb0981094e16182e08127044c18540898d8a2a42035c25308a2247c044806a81231ac45e140899236106c20e8413068a0d24199886310862e7435886e314a101ae48d8451123e094c03588b7011219ec43186b10122248c36e87250df10246440839901260244381839500d6243c18a86b11236115c22986ff012211544f48a7309e307d4575445586662272229c45308aa1a8434b86c90dc6289c44e890b09e227ea22bc45508ae0d5c1b089230e4a1c7a33dc34504a50226044834510c5022648d891f0cf60224491467b8d7e2d22044c2c3123e243c2298455011222745e7890b183e28644db40898d62243c035891b0fde114c048808908aa1b8c37c86ff0cf6142c0d285710a8a242c60f8a1915d6099413680330e8522de129834910851fae5d185d888a30d34129c06b1236114422b88b70bca17842f482ad1226245c479867d0e6e1ccc4878253123d0b5e06481db05b5094e16b890704a61faa3d4c1f7006609b2129c6b70f52263c4ec82528f531adc4c782db13b207ec3d44b1f83ea0b6a16bc51907922a544da80c905ae076c16d8862897312e42e94b1b89aa17c250cc1f104021ea2466c6b11786286451f48238d6e28fa278c0fb099d01ae48d806b083630746c584f10c56244c2f089170c1629740ed834d116e36fc3f5c35310c513c648d806b0c56244c20d8c1d1b160a8c30584f10fd6218c411841b083a104c19d8dc51739208e151820b11020c4c46f8357069a0e9c45b47eb8bd223cc2f089170456024c55289070d6e2f0c4ec822489e319c448d406b923619c4278884300d6182c48d841d08262c6c45b82ad0bca244c32085e10456245c3f588230d620b7435188cc9637246c0358b1b0bca244a58dc843083a104c2d886410732178448b87eb163d13c6421891b09e210742098b1a89e3246c2f0891700d6106c20e8bb50fd613c458f4b498dba1c946854b1f913a0cc445b44f18bc2245c3058733055a13c4358882289e3166c46686a30d2e1b7458f84f110c52c7e6dd83a705ba0b7c61681fb061602ec3d448cd8b36111c43183a7119a1a741618d0b185923366d882dc8fd7182c2238863058a26dc0f687ea9047111c43147eb8dc6166c2788863058a1ac419589b703f61ea405e82de89e307842dd41d58e060e52035c91b0836024c20e806b183a2edc5da824f03aa072c6e1860b088e26dc431425195960414128444783c22972128c689163d01ae48d841d08262c6c48f891b00d636f4128834d116d094e07987a884a3182c130825f0c5619c42e48dc11b8a22043f289130b3623343f584471692248c36585e91b7e23cc43182b50d16297455285b91ad21bcc0ef82d7078e0944278819504a6208c09580fd020a12043a78b789693115422b8b489b8f0af407e82f49b8b0d3468c88b69b8319c412f82610486370468c88b706320c74431882305b6039c07687a89b83098444087e5062a0c4c6e088b69b7b245c2f0891a84a3142c22884550b260942129c1b904a31484487406b923e024c20e825304a200240e581d104be36f445b806b1b87178448b406b8c5601aa6e0c8631b7f0b6c4e385e90ce212cc62a406b9226182c20d8089082608dc2f4867111e60f7c03583af037204fc0a1853909562a944834dbd866a22726ddc6b113b136e614486669b6f34fc6a980949b6b1a0c1784db38dd61ba4332421984322bf26d8c1db0b7536be15a8aca9b5b18e431280149b571be422086fa937326e41714b57858a2d5a065c0cb1765298653086fe94270ddc5094da988ea125a6d3cc790b9d36963518d149b470f744734da18a7a0d5c57c4c4187923102334c5e10cd1367e15683a49b3b239c1714c33858e30ca13ac71104ea1c326cdc0810f7d36660fd885c9b2f0ebc1d482b11435365612082629b2707ec16d4b678bfe2d9a6c8cd3f060e076414083928ddf3004210841f0ddd363e314861b184d2bf616885ab03d62bf26c6c4830be232f40c78d31000e04826c5c6310c3e309a329c2450c3e194c3044d658f0e3576357852d0ded31f61db8c7c992f1a5c6ae4b8f801a2e3a63cc3b518f1315e0078c969723003c5c84a47801a291a321c6e90dca1b9c5ce463d8c7a1064321449b8936315a63ec68518f9357634e8d649a870ecc6a14b478622238a07fc04501fd1b6e2268b4682a71b6c0a947a78f121e9a5d4c44d175131e62268c788b4b1ab42d24c978022325a635c3b718d523c669788f0805f02ac0174995801e2652527c6ad149d291e3768a469a970a846ae4d158e5a3452696c6bf1a59) (ReplayFast.packedGroup 6 0x2ef4340820b185a1c42482cc9105861b1426a84db061222e41f988b306ae146c6128497092a03241e488bf03fa1ad4170419d86d2067407d804d0236044c09b890509c2392c22a82db1c9f07b40fd87f29c970b6c65dc1ed03f61f1a482c2c309ca1adc17081ed03f61f1c2a28e4a833b0da4482819d1976151471a8e3b869a24ea71ac6b1147e276407380ed0f8d32ee2708cbb131638ea65dc6b1147e276407380ed13161fca482c369033a0b0c44ece3909c91c361058d44833b0b0c64886c509aa136c4fb8d2f06120fcc0ce853d099e307c3498d33077e0fe607682e0833b0d5c1fc892b11ea234c3f88905033a1484388892f0dae38d444f43f987f21c4436586d712a638d445343f98e221c4c36b844f0e1a38d444c87d9112a0fe2386c713089e2be4474880912020fe628d819c86d332441fc885906d214f42a288bb0d8a046c26a84db11720fcc267847511390da61fc8c9111820da407d811b11760dac45c84e119b222ca1b5ca5711750da61fc8859192223041b488bb06d622e427088b307ce126e25d86810d0a1c4465d85d286d7388c45d436989aa22e464888c10fba22d426d88b31c9e0d5c48388930dae0dac1b4870d0c8e146c07181a30935393e64884db07e61b14612889d8a3622726a0cd410a8a38aa726c5e510dd35066a08c2e9c930cbc43343f987f2392427089ac9c930fe472685451c9238aa726cc91185e0fe47248d41868a33263e8885b10c2217c43383e7034a33f4323864d1a822bec0d1842b1991392e468850b1311392626a8e47868a2192468c3bf11a1390e37f86710e7d38261678e089a4b06546924e3d8bd224e21fcce3d07f1371668d8dc5060938f626d841d1c550fe624784e502361b1464883f90192390c1658e3d06b639161a288569c87123c64883f90192139408d86c506120d5c71ec3f3184a2f22718c6e31c61309623a8681184a133a1fccc91091e139408d86c507e60fe435482cf059a0b2c267853d0a3638f2720c70f06c6191c5d443f9891e139408d86c50616085c1058c9107e638246e7805f028a06544788097014e30bc1fc8e3f868a217a617c34510d90fe628d85710aea14f42a0854908b6133c23a849507860fe41e4803f0ba617540ff85a10c9a30ba71ece3f1c7a2f9444c4e3f914e2f9636b8be49c7b30c42b88c35032a051402f8789112e0d6c0ce4e3b858638dc71cc6b7158538de1a6892e9c6b1ac416182df05ba04dc63681c91c4938ce28c8af9073a15c246bc3b5076e235c2a284ba833b35242b8856d0e221c4c0ce845b0c9a32c2718c6ad0dfe1bec313873e9c5f11544234e2d808a01242604e2b868a219a3b7c62d175d1d4e3b787529c1f0ccc6ed88569b9f0d143f04c918d86373c1618d2f043e31b4183811b022604dc2f08e2b07e20a243328e0f03da3242707c6c3043e31b409b811b0586383a715c6910b5635d41e04e2987820a241f84e2781ce03b441f4e258d620b0c69786e3147e039c0768c009c47146c58b49139176151410f86c31a8e1a0436b84bd1226224a6e7cdcf068a387a57ec21f0d860d24199883510ae2bf4165890f1a5e01ac0898d4b0fc1388623388a49c3f17844374d478a8a087c3618a270e1a0d5c32283070d4e0fc20d1c1a31a8d38762a28cb6977f112c5df4e1b876a350446b4e19808a012458787f498ef15145138d41166a15b436986d507d610a463b4e178df61bfc70ac62f0e7d384e2b384ce84431b0c1104e1187922d1454a4c81833a15c261ecc81187a21c2707c2e10bc61adc2724e0d8dc61be2705c2750f2a1c32704c48b023a031c52c8c1e9c0f1adc17081fb1a6127a6167848b023a27a40634d91843e0b0c2d581ed1b2132a636f8ca89c0b03ac0798c009c07077c3a34e018bc220ba6ffc40107fe01626fec5351bd537ee08d84d50e0234146814deb801600546f54a5f8a1615c24efc6b314bd088e6f7822313bd297e1ee8a5e9bf3087c1864df78ac61c72477c6e70ac21c8a102c3dd040a23ba6fac4cf0dc2159a6f9c21f060937c6031814c9bdf06d40d780949bdb046c3af4deb802620726f4c149029e046403180949bcf002c00980150f852e460058b909bcb34bc5488a169bc7021c0e04de186ae19146efc53d0e3d377602f8d050296278c01c82369bb308c40a645d98dba1c9c38c43f187e2176261ec2d51bb230f41a388929bb337644624ddb868a375a13ec7290dba09f26ecc32f1155375e19c88929bab17944a44dd38bc224e26e8c8c11b9f17844614dcd8e4a1bea6e5c5351b8137261c382cb061d371610d80949a070b3c6814dc38016004c00a87c69b83004c00580150ff536fe230856c9b7b004c00a800b0f8936de32c8ce094470b2c5114db18e4e1cac4ab44ab87b612aa6cbc6e91b2d36b600a87aa9b2f0b2c3554c21918618746104d8d8e4a308a6adc04d00a2132a6aac3f3098909f613e89f29a37013402783049a1717e42124cc7819204aa65dc20b185b0d5c1824be38a6a2eb25edc4831b1a132a035c06b1b6d276e03589da974701ac6d64b9380d6365a533c06b14cd169603585a4861b01ac1864a1f80d6287a5c8c06b198d2e3e0358d5496b301ac65d4a6380d6298a14dc06b05352d260358be2967701ac5ed400b80d6002a009c06b00252cae0358b58964f01ac5c74ac780d62b1a577c06b1721)) (q (ReplayFast.packedGroup 6 0x1b0417b82f304161a0c52a870f0a7a19143f54e1b94ba26d41e68c39987218626a8c69d1aa1372e2968dca9b5303245d54d91808a011c17b4d41806e0f7a63bce3111892eae16289cc96b3076c2de4975858a25d2554c6250026002c3d54a7d8c6a383251bc4b51c363874513844b07d61b4c36a8c770f1e145c3d249c9858e0b24354869d1866335c1de86d7099e14f462f49b998be295438986d314fa113c5d5491790960f2442049138d161c1c2e84767922e15c2203c36106b621d21b5c6b113710676698803d095d00be1b5819d005e0f945768872805f0dac017893080d7101c1f940619af6253a017c36b118e251c407819d146e21cc16181a50a36018402f806300d200bc481806b0ae214f44e4893d08ee0f9c24b8b0f01921d9a030c36b15520dac51b8873033a39b44a3851b00c224f423b89130192125a489c36b146e21cc0ce8e6d1a460b6a030c6c500c101ae4aa86c3043e01ac6368d91122528de1b58aec93931b1408d8c91099203246d4491382261ef21f2c2c308a239b46bc436b939222f41b5819d07ca396c48943e593920f9445e49c986d60b0c0ce8a370096017c031845113921b0c72d821f142e31b469f806b022602546c88e2888a301a402f804b01e21adc17081ed03fa114469849c9946e0dac1618b590d1a2724362868d00d2017c0298d411c9639941618e3b1cc627643e24e3b924a23dc65d8e2505c1350636280690bca250c49c85451cee262c4954b59946e018c1b582c3033a2d64073811311e205225acc19d146e01a41f98b5900a60dac6a08e3b1c97250449388f9126624fc1f383c9080138ee0348e3b0a8a10744958e5f11e938ee02f87c713ee04d47254d41858607f435a82e1026a08c46364a3786d60b0c0ce8e6d1af228dc3618e670bc617844a182c30d86087c72d8c6d01f60c1c73685dd1af2350449288f7197624d411b89e3029e38960648a9a9af303c435b814b05c235dc02681ed1a660eec2574a379af228dc36285e9128617a471e841d125928de6bc819d06d639b403085e9128638f4496854514ae2f3c51b80fb1152255c4fb8e2480c3046c0308b5913ee395a6bcc19d06d639b41618e510d1a35e469282dc9af31b146bc8e79127135e671d85450bca398c4a4892b1af223f2731ce610a8a39ba71dc6c51c76179449a4e5187e606741b58e6d16b2398c4a0892711f224cc1f38b0f01f6052c4fb8e509cc706741f98b591cce0dac731890b129638ec73cc9511cef398447f4e3b926e166c71d4e6d81ce044c0a54e638bca398c4a48937125623f42a28d798792295c4e780fb1af1398e2f28e630b3638ec2a28e6d1cdf262c47a4e6d9cde039c73b81171a8a0a6c7364e778e1a31b2737cced02960a6c0898d451cdb082c11b81db1af6393a71dc2c3124a23dc1e485bd03b62a6c71d80c90d620b82731ce6312692f9e07480ef002d0dae5f3836a9bbb0d1445e4be797ce3774734ccff10b137765f38d469ba733fc66449bf937e03bc1de4d47868a33261a6887097cf06745f387df07ca332448943e591820f9445d89058a8a397c4f243e5918206743628b5907e61b1408d819d00d20534482820b16b20f942f38bbd117d35062a284bd0d02351a5f3c19d17ce1b0c7338cc9043e1b0c6e985451a8e2f3c34084bd01f637cc4fb830b121e377416788969993087c361811b16b22aac6f989f71bba0ef25f3cbe70d5a1abc3468695033a39ac7378c2f0b36046c5ac830b07ca082c2e94be79a8239a436283f50d2e06747368545068a21b4664859b034a01a42b9857108b2142c20685e907861cfc5f385b89cdb39dc7344d419cd239b43628d409cef1b147154e758096052a739ca5709820f9c47a4e718bca1cfa734ce69068a269a737ce2b0a8a0d144c58864920b243c48283049cdb179c735c34510d539a60ce83f316b23502664c545199221b2733c04d009e022c0468d1b121e0e4a732c9351292398e47d8e618a8a397e1f3849a9cbb2f3c44c449b8826126a5acc11b16b12f8e2968be29cb70b0c361811b19222d641108e5981ce395e07683bc9ca714142464e1588ee2d0459a4d03885625844cb40618d8a046c5ac8c9102960fcc0308d0299231b1408d814b029202ac4784c0d86921bec37f8e1510692f9637186af0d5528b636286a90596132442b853d17c923b62a08c0c87f31aa46818aa0833b06746488955118e0fe47298873058628b449e8947124223b448184e507ce1adc07882e103b607d40fe8853129e166c57d8d450b9e16f452e8273078e183c3d28e558f721942729c19d15d902d623f80b5097d38ce0f5823705260a8404a43f9928e1b1408d84d509b627dc49883f31bc60b0c4c5853d183e133c3de8d230d260fe26f1c34510e528de2a28e32920b060c6f18392913b086c11b419d833a2414161889d0236044c09b8d2505c21adc51b84e4913b06746488905146e2272692c1ed03f61fea44ec2c307e6227436289f71a4a039c728c0ed0ff534967048d930ff524160ce836b917a0d1443443698e8e1df4108419d86d20b0c0ce890501f6046c0898137117615141b588b90d6e0b84616c1ed03f620fa482c19d192223041b489051176151461684e1117211dc6928bc981922f22692c4e1117201a42a28d25028930b645d82c3116613941f386b701e20b840fe88bf0976) (ReplayFast.packedGroup 6 0xd941b081ab01962ffc2b885750a8a035c0958131021e027c3a9427184e20a423d0c0430a3606ac18e88ed1cee30c44e485751cfa035c4de8c0502620ff423087a10f3e1e943b086d30c953a0e54788691cff0a3c18e8e41835636fe06b8d598a3631de4de8131004239c25d9c5e910bd20862f2886a851f0a3c0178a8f10260c5440a82c3197236fa40dc62d0df90a3e017882f151e204c35888291c820a3c1ab836106b6205440b82c31a3e0b7405e8e62851f1ac43e4881b10420a3c28585e5105635642f0882c851f03243e4881b10421bc473e849718ee1a0441587111c220a3c5d9881e9c8300bc7204e6383da07ec40e4d598de22974147860b1ab21c42720c8130f4607d46dfc349102131de06484970d021c443e4881b0bb620b47208c05034a15d24f4c6c513d11e8e16d88128eaf1d5c5d487a31b7d2a3e1a288bd117200bc7318a8f1032146c45e80dd1cfd2d4631c8bac951f0d1445c88c3005e22f4731881901ba2d4416c8689056e2a3c4498c77117e3a061e48b149cff127401481a11ce312742ba8131013e30141fe846100b61d743d14e6386362062728c6e30df5390e04d812e9b4f1bec6d58da69c0f189412282649b4f2cf429b4bd584fe2f526bcc6390dfd26e64dc870e995b04c4656839e9767178c416441b876e0ecc4698a8f103501f635b841a805f00bc463807d069a256a03ec02f00fa21cc576c6b1083727644e58d2308361ef203ecaed005f00bc03e88bd069a251203ec02f117a2ecc03e88689a6b349416d407d80fa0ccc451407d8d6201f25d9c02f1bb922d616480e705c11df64e587fa80fb0b144ec89cb1aee1fea017c07d176600bc35b8a36805f2ecc42c8cff176601f401788771a6a381c45a836711261b8c3be8ca78d5e1214653477d8d5e1df46d348b5976635e445d802f10ee0c4c2a288df144e1c4c34084bb0b9a23042f188b49c0f01f42708bb3116b22cc5d9802f1af222ec03e86af10ee22d41b388930dc60d3c41d8e170a5a1df629a877c916b0c4c2a287dd115e22d446f88e3144e1c4c08486810da61b5413984bb07ce068c681845d02ca15b26d3c6af0df61bfc39f862d0ef935e603e8bb31a6a01f4357848309aa12b429a8bb30a5a00bc3be4d3581d203bc728883e8ed30f3c3b44c818c4a09141358265054201e23becbad0dbe0d3c6ed883b119e189437c873f0546099413481eb03ee01e43be883e976701f45d98c8101e233c635b834d05b6263c4ec81fb10f532d635b8d3499032ecc6a34c718bd2255a61cc353111d114607884511af2121c5e04c0d88a235e25e0c2e103fa381a5d9c02f00fa0d143578bb301e20b6c16f81f5058a2e5a5d9c6af0fa6383c1a486e3106a30342968535175e18941228e0d0e7e0a8c134826503d607dc2108079022230e45954861979e215a3c2cc7119651df60438085072a2caa0d6ce430df501f603e81ad1c6e22e20d6c07d005e06b22b9c68f0d2a1a441218b69065633c40c48394835b06b42b988c513ca0d4c42c8a370d6a22fc1aa883b03ea16de71282da8ae708f41a2851b062a0d342b988710d1207d40b68496847b0d341a48850835b21dc1a6888e82db032416d407d80fa22e43788e791c8d01f60b68bc91c4605b473181ad06ce0db418982b50fba22bc45a8127069e20ec28d80e3176627c44de8be1092e00a434086851ce222fc0ef83cd0b6e01f41e789790e8e0bd43ce87850efa08f4109874d8c8e17da0d6ce230626238c46f87dd115e22d409381ad0a36038c5d989f1137a00a403e41ad86260ad40e2874c82db398c0b68315035a146c2b9c3611cee36441a48572835b1ac45e0416d9cc60c54017834510b606b4433816d0a3621822b9c36113920bc40d2839f0ae615d2430c3151392095443087d106c206941cf89b90aea1c3c2b98db4835b0d842a281ad196905b618a816c9393152464049b9873e15d41388da68ae709bc6d341ad86c239dc6c885450ae627244b28e1d0e2606b41f38273137139f60d6839f014615d273dc0e518fd39e64d08c4b93b2272c3f98e4f08352f2642c86b1146f27644e58863107d27261b08545146e38743898a550b9a0bc20b6c02f02da1ac45e480fb13b2312c0fd89c905be039c1a487b098970b7416d80ed13912f26358836105e62f06159868917920b7a0b6c349106901fe0688c4a80fb0f3c3a787470ee2043403f807d02da34443698bc09ce31ab431a8ddb1ce2383273bc44f089a1c4a2eec5e50bba2542737c84d0bc2213a731c02f1cde20dc7318855197207d420d8c329b2b0a4c6ca4e6f805e0d2443b4e658d620b144ec89cd1aee039c42e4d9983da3662731c34510ed13d623e84f4991b32343884e518d5e0d3c6ed883b0dc60b4470b82430a5a2f925f5c8e90d962faa5f2c3251ca20caa3e0c5ab05a22f922b9c545062a0d8462f86830d021b4c36a82f112ca12ec389857304e6173422ec64f0f2a1f0422e87568fd728041f787ea9cb7214419a88389873021c1ca442d885a30e272bc47708f604325d9c0d1176539460c4815c97d303b45f44e4b8232131a71dc61d11a938c630e8bb698ef142c28c8c769c3709bc1388c6f05e1369e0518290942b07c450a428f8b3615044da83c9079a369c3878e410c8e386c0d6828f073d369e36987051b4d1fae07d87ea9c5307cc10387c48fd7)))) (q (q (q (ReplayFast.packedGroup 6 0x1afc6f24bff858a30fa5e0c3991c1d2e7e3628dec8eaf30d43ab43cb97fe340a015c3cb00551176227845c94fb34bc5cf491f8d6e2f022a6c6af123d126e53e849a896f1cc42a644498e6212da216c4490859320620c8c8096c30ee45b04afd868a2bf26cbc6b71c09363e0078e329b171b0c6fc4b938e5a2e4a5dfc049177d32962708ca492eb1ac44ba4d418dba3732693c6bf1b2d2d3e0da8b4e94fb1ab453e4c3d873230f2660c5311b9523be35e88ee98671afc6e44a238d7e288a592c62f1b152b463138d8e887f10fc6a04abb858630ca554c063046d0b0635882c114752a8e0878812942328444db89cb19812a7e026811f012928be63482f2945b067c06b812a94070d344ab49cf90a207d410c82db01da039c43d49378d860c1a172c6c505c906663178e0c81970664065487f8c662e9a24dc6e309351cee009800b1b591c163708bb68db721045d18aa88ccb14cc31c86fc880f0d5c20386e3058a347c19286fb0df236ac27e85ff1799153637186f90df636ac30e852b1bd512de3178a510dfa14cc5d0449b8df21bec6d586210a560d245d343938a562eba12cc20115d501b618e8152805701b40f180550055054e12c81530bc2280a160c9cb0899054e12c839b07260b040a9831515750b0618a888a82a7054c2f28a0282a7054c2a68315145d054e1fb83f3069a126c18a86b100461f5443f8879111239942cd83c910ea1b5c160870f0e2235ec55286470a7a076c33284b709b2354465c82e1106e03240ee81e30c2a054c4b9466588ee349c4e7454d862a21f225bc3151109126e18a888e872709641b1c315102909661c9836304b11236031814e86c70c6470f425987260c644d4839304b21b1454f8477063221b442d87d107360f9c72f849b10de0d8c38786470bca21ac1e48aa5092a10cc246425987260c6412c885f0632269a12cc319072621b43e9825900460fdc1f986650a9a2a7c08d8aa1154628b44fb86930916300425b830a8ccb0c641c982590046136454f854d88ee0f9c24d8b0f10de03ec3328820893719fc2a6849a8ccb166c5de8ad10d1512de10d84b71a0912361ff86da872709640118703091e0e641618705126e0ca472c86c3043e399c183830b1a7e044c71a83f1051212dc1c980950bc219946d98423091a15a435586b10e7623fc2718b249cb323f42f48950926f177416180230e06123c1cc8329069a24dc361821f1cce0c1c1858d3f022638d41f882890bc20e4c3328db30846123435586b112ad24de1618801122a23844a4893712a60f2435889ce9c6b1a4434f85ab1aee30024e7c477139e125406480e1019e149428a82e116c22d62382c34d0e0a31b2638c1ed10f50ca616184d90d8a046c648832913ee3962636c2c30ee232e463685e90692213a636c34910810f3629283cd09291dc663889008e1b1a643044705869a172416182590736008c381839907ee0fcc1948ab302150ca616184d90d8a046c6488aa11cce27dc07680e7077d042e16182e71c321dc423b8e5f07ce12fc07d8329021619fc2a6c7050b9d042e2a6854b07ce11dc25f8e770e1e0d8c323810a86531a343588c6d0e1a2532085c3e71aee042c71a82e08217076c0f68d7b11ba1f0c0598329021538d606480e7152e27643e147719c6a24ea194c76d0ee21e9419483c507fd081e0f98207002d39fe23b884284b338044178b4b069a20c418c8813058620bc65c881116ba0f244da825915493806700882c96bb17a440f4b4b8bca20aa55dc31910a92a7e18c8866935709fc486c4230dd62d2a3fcc15d011e093a2a7c6c3157511360fa81ed03f61ec220ec2571a360b0c16e82db0d1a1a3c0768309060e0c9c192811703a2107c0ae42578586044c4e581a78d1a0c22011c34900461c0c1cc848f151e21a4017882910920d342a789448197069c3b140238e060e642478a8f005e032c20e88130fa2113412b841d0e060e642478a8f005e204c226834d10e20d5c1ad836110ae215437182cb064e05440d580d70a3605a44de80230ff11e8e3ac805a889b0c74409441d819610743d1831d1219095e06b844d0356095c1cf490d8356010c1cf825701ae11360d5851b15ae11323d1c3990e0600bc20e834d019624341cc8703005e1f2406581db091e2a3c0d2851b069211343d180c915ad243641881db062a28ec40a810f172d10761a680cb0e060e64017841c8ff306ac738441d86c20d6c1ab81db083a22ac0488406883b1fe451d841d10611fe63d08a3b063a205a3d0c31d10610a3e0b6849c81971c0c1cc848f051e2a3c48680cb063a1e8401787f88f430c74017883110221e8419a88168f4331ec35a882b0a3238444d540cb805e0a3c06587a0883b223c54f841d12752a7e16186c506121e6407d811d153e21ec0648d928197272428d80ca8ff30d2c41847a18f422722226c711089a1fe23d0c1ab0f4127261a68830819706ac02180ca93731834379490d90e2146443785e90bca217c708886a8ff327244dc47b596ba110c5a982830f690a3e73f828f1d06153c1a488488a9f0c7419988a30dc6067c06b812b02621fe448686b11c2e142c24b8ad7156e1a2423c810f110e0d840808c5f05e20274387854f04e61eca602c1fb03da005a5cfcd3f053608da476c6c5182604aa3a9c2c90f610d9637d86e3173d043e1618cb88197) (ReplayFast.packedGroup 6 0xe7443787251a82297c38e460380860d5c0d388ed154e219c51a88690d7a0e741998857069221bc192872511362cf4392871d0e3614f43018571175e142c40d4043869a0d5c021869d058a0ccc6d8404391da010c3d98349021e211a3d9c35711da010c0d38dc080870ccc1ab834d0086228435e8d7080870d5c47681a7069a304c1ce8d1f02a2010c3fa890912661ecc442404391da069c1ab834d1826347c1ce8151091e2a9c6d3872500861ac40d38aa706ae34746da89190f670d741af8bcb01ae146c4c58479026205a42a980990f65370655386b11b6536c64508d719b8222a2609caa7146a35c419988a091db304c1a6893b10e20e741ab833301ae22ac1628db1128a3a14476888e9d0b146c06b834d123a20240d3835d06be3a140984db1869a0ccc1ab8db09d0b2f844c585750aa6027c3d94e6b858636ca72dc359111d369e3588da69c63180c141866298270d344388e310d7e28b41618357182538c61a6888f1c0b041451647a38f461c726e9c479092d372651a86bd1b562d7c29b4db5946a1af46038db5128534760d38aa7146a1af444688870e4a06ac38e8d1d173135c6162893b0e4e1ac46d586f90df60c942ff8d709b83337c45588570e4a1ac438e871b0ac219546d58b9c9b6b1c7438d8dab0ac219546e04db199be36c4519893b10ce24e43588dab0df2350430e8d718a56370a66fc6dd0dd222aa664c18b0a061592647c2cb1b91293608e8a4c933f140c4cf4bfb95be288a5fac1f505c5280e35f87988f4714f45bb427196c216f20d3c31d0046280c0cf834901ae28b40d386b106b61b8c138884f0e621bec37c852b1c6109c6358831d0262010c528810f123222341b08101073e0274148827104de36d21adc333172e22a43988a510cca1b7c3708b9c834f0d341a4885106b6253448e833311560c7451680fb01ae2fd40cf81310086280c0d3839f013a09c434086d30daa12645fd874507920f443d14271863a1c3c1388710834f0b141ab8361111e069c63d4c3f842a076261bc1db14b92cbe0f682e295fb09cc38744ef8dd63a12138c4ef04e1290e3758d709423076c4da4a0380460d141a480d71782351c43788350dc61cc43178a511136199434886950a1614ac5d78ad7048a0c94597860886b70d6c2f28a02936f396c25bc34b14850d6e2d88023091e049c356835b068a21bc0fe8333069222a460b884f15d6114c61f85330a56002c00980f686b71cc424d8333191d042e08588251c6e0d141a48175058221920a9c5e911e9042e085894b1ba60d24425834d129a39ac39886b117722944332852b0dbe379a085c10b06b60ca40a98dd3068a0d240ba84b70e620b0441a889b0cca142c2958baf17660f24664828d092a12747448490896f0b04437410b82160ca43818399069a0d244288333115612dc2b9c34510e112de0fa82db01da039c63d857310f511262898c36880f30ac70286fc8653374c705882f08922722085c9b71cd60e643818dd3080e12dc4db894b06b61bc419485e1129217a408588fa936f12dc203835b1ba626dc1a28a1117661cc40a983c919920a345e0834915fa226c41a886d0a6614ac6bd8e89175d28461a482c1142133261cf816302ca12724dbc407096e26dc636c34510dd26de16183490d62213c4db820113963a1a25bc4071ba6382c4178449896e112440b83311021101e1a2840697df17a448044079992280c636834d0bc2254a1c9c00d000a20721adc39306ae2fbc1b08883104a0d6c44f82571c8d0e4e5f783611ba60e4c4468731080e0d1442a47d98bd221f2203c3610d62101a1c9cbef06b60d5c74887d9072622945acc46710ad0e4e1ab835b17de3a443ec82cb0dc60d5c6e9834506920c944378835048a1cc4332839311372ee441a47d98d62095c747889b0fb2229244dc25719bd1f663ec889b058622644b483c9152e149428a80c9019e03845b08b5905c1095e68d86b11756347c12b89d901da236c6d6811702b93a465f7835b1ba6205c41784b71c170d144094dd38e060e64017802310492fbe1cc8e911ba52fb65f687a517de382a748c34d06c20d5c497888f058631b42a789529d1f205c4508e8d85860222745c2f105e6083c1068ad49d13076c7034ca38a8a328a743c01703e2213a52fc53d14bd3a162ff832a9d071b7c6604e7785722b2a733c27f061d399626787550a112e0e3758b8299ab041466a4c8d8dae32344fd4e53931e03cc43d4cd599aa2b2a71ac70b0ba138ce07980eb002d387e21f83df087a099a255c0ef0955383e01e83ba9c0b18b45d04df980d2017c6984ded81e603ac40e4de581ce1f12636c9c9140637941a688ab06b617946364de5940617941a68c6d06ae107412b8c7183f631c2636c0230e060e64194810b18d9012602480470ba5373630885b89b9724ec08d88309b931b0c10f830e981f225436b8c0e9b67293436282dd05be276468d811d00723002302c60503ae16ba6d6c6e3058a0c9468f86b11b5a0b7416f89d91a3600e405e84209b5b043c13f830498df31bc5654d03818a394a640c6ad0d6221aa1b5c60b03b60daa0bac33306922f0440b883903ea32e416d80ed19ad05ce0ba817314aa0bca61fc26b00663202508c333172e2f0416186b1142100ae069802a89371ab424d44b78d6212da224c6b10891114635b8450986b)) (q (ReplayFast.packedGroup 6 0x32c4c184ce83932f7440182c301122ac40da86c502360c2c648814d1a0a039c03287c507e60724550869317852f7646082d517ba0d340654bdd91822f74495801b1d2a20b25eec8c105861adc74c82e1019203cc07880eb0f8a20b410b819f17b9382630e8950995b18b44a84bdd905a0c7409580fb060a0d5c65649e99c122f744f44e9983da07ec4c787c49d2f07ec3e24e9585863a4e16e89cb1aef35dc748c1ed0f892aa61668217155230d2747c2db01da1f12746c20103e21f12744c35312a53a1639889509cf7085c22b4bdf97be0f74532800a9ceb186c314800a9cd71ccc37c4de1862e0f9c6f04cc3998616ea4dfc06909aa1b1408d870113ee26fc0a54e65856e1b5c3454dcd891604542654d6986fa3a324cec68d133931ae1d783a7036a27b20bbc68b1ad211fc23e8c6b1a863732086c2f505e205dc086491f859203ac48f4ae78d1a2b9a63ac133017631d2630c6e518c1390619c883896a32d4441d49af935e30aa702c425002a002c00983bb077e12a2646c367191930ee36b8c3a9bfb1c6c14086088da31b443454cd98a7a33626f1c0d51ad92d463128b50930328e44c0871d03160c9a6f0c10519aa32ac6f084c09b9302f419349b98d9a26e26e0c6eb0d5536fe2a284c09b6f0ccc40b4937859624da1aec6bf06b9360e347869506e6360a6dac52d1bf936ce3998a1e9b5b189c4174d8f81ae35b2104c2090d5e363c73442099b5a36cc6c78b050072082400880f49b67363c42c803901d220fc0f58db1869e20ea5d1c6fd0df61b845d14dad9b1e216401c81eb107e02f405f8cff1bb61b8c19582610dfe14b429a88ce9b4f105c211863e9b371bac5f24d8f81d630b26c6c4bd097604245df4d858d6e03ac5754a99842e363a249c6bf0e361a8c209830e81a30f2454c80d101ca124c7084a4d858629326bfc6b718162f0a6b9cd73029535d60268e749ae3179440349c39386212a4dbc9b7118a20ec19f88929aab0b0c6ba41238302048a68ec6e70a11344e07884df029d338e0e481cd060d33860bc88e299a706dc6f7802e991f0b0c18347eb8906134c3f54c81885e16e263bc44f1b361942196c01103ae267c19643b5876a0edc25f4c65857230a61ac88f298330ccc44f4c139c1a1bec2968c1c9817263c2264bfb8d461c8a154c2cf05512f7626983f297a708ac5554a2b8dba363228bc613088d069e2688c6480370c740d3801b1bc6006c0d38517066622b228bc517034e006c72089468a2f069c00d834d12b61ac41a48853145629444ac401b863a006c5e0801b172e069c28b8aa70d6217645abc333115128d6087883891370cbc454401b9136069c28b8aa7003631b41658387064e1afc392871d133e030c184489b834e145c553801b070e049c021c6b105960c9c6d98d071b59006e0cf801b16ae2edc28b8c6d0e4a18bc37e850b01ae0d1463b886880372d5c1a28517034e2a9c5db872717a619941a486f110de006c44d84b5146a3384295804297a71bec37c852b18392ede1a4834510692d5e5db85170d62069c5538bd316ae17640648d5912852f4e1a48dbf10912ede28b86b1034e2a9c39386fb0df214ac1a487a2972339ec7384b578d6213c228bc517145b0d34476c3331155145e0cf80d717f60d3406b819f0a2e35644a24517869a223c516834d12ae0414476893a8927145c286849304e12b36349868d00a2133c3fb4abd8bd218ea48ec47515990a0e1c4832505061c8a3d1cc1d176e187442745d98e4a27421cdc20d0005017602e81f7007d036e2758d548197254c358886c80e3252435a886c8037283423b868f0d1a006c3588855020a01c4436865917ba1762038ccd31765006e3958477111e04143d1807101b6006c4a9865917ba1c6200dc105101623a448e880900362b2c17b8a2f19a60ae4107875b1156032c51c839b025d01c6082872b091e049c5bb853d156e142c671807094bf32046148870941b219c358893a91fb17a447e4981812a28e4689496d81ae1daa36dc8410c721b6a499c66b0e31248660f815a880b133c20283f2921317841f948ed8dd236dc4a98ce10c8a23b434385d105da28b2476c8e9123a035c0cf801b17de0e74098480d89121584732442798162ed430e894a8723060c1c8438b87923104506849c80870e2c021439d80ae0154745439b812e016a1afcd7f12690d761c3830681330b0c4b640719832139c2c840438caa2e4200dc01b0086069c1a6895b01ae2564038850b0a363024644894f152e2af2038c7b30037069c1a6804312b623b40d3834d0086256c00d83491211006e02181a71bc6069c1ab8043069a256c55389330ad61bfc49e8e6b0086069c285839d07360d344ad8921101a0d5c247889106b20d741af88ad1a3e0b1459e81510a6e035c1a48169084e04c404c801b00e124ce37f89470a5614cc19983491ace22b45ab88529213361442948ed8d62378a3fac50b1301010e1a2831d00861fd4199885711da0b2c702885491db1fd41a4883501ae0ccc42b804308ee12d40d388ed154e0d5c0938325064e09141208d07145a2f2c55b810510d2142c42a872711361afc64786630e351fd602188ed17a61ac40d38aa70fea0d2451681051092043c44347f58e4e1bec28587b381ae2ada301cdc90df5010e021835711da069c55386030d2a219c51a88690d7a) (ReplayFast.packedGroup 6 0xce43d880990fa524ae34b868d0e6627423b3c4ef0ece230619c87d2914f3624403486d8df61ccc40347678fae001455d8d2e89df1f5c046808b01062c1c277804d009e243a277c7d7009a013c0458083011a2c1c619800f000a003436186c509de0dc441f8767109b0d3440547678d2e1a34407800f001a001441f87f700e221343fd8545034a0d143e98a3b03b621b43ff8a5d0c161d9a436c00f001a001441f8bff06921f3a426c64b0a621bec39888068c97003c002800d0fe6006c08588070e62126a277cd1b0fad032e662880a80e3032c46084ef12822f7403880cb118213bc3258940905b31ac1d482ab13d91e6e374871b0e3a1e6c580832506460b4c4cf479b80220b440e4c99f064d01c642681c909de250474284ef128214c435780711ca2229a038c071067221b20e4c92b039220b400d88c109de35a20e4c82d003623044a884ef128201c44368803055a07241d7897f06e61e6a4e9c0690236259c4f58dee93331afc36e837d0e521c72253c6e3171a29146f744a38946129c0a7466788462f9435386091b72199c191808f14e1260e1b882cb064904ee6f7813b13d526064f88e031821259e26d8b2292ab0ebc1d482a513d913be277895092a71ca44f9494985a20dc473d8a76922b0b4410b835d005e0dc44f381170266276c1d248fd8d5e114a470c3a9075e0ac44f6488b8dd21a54346898089df23f4038886d0f36200c06588c1055a13bc635882d00e221b46ea83531a9a254c495807110da1b8c35786fb0df20d3c29687a2909b254c038835310d9200601c81448f8b0ab43968b7d0d7e29bc6f78da518691e6e19c88a68f17120c26a84ac89df032c460807110da1ccc74440cb985e01c6277878b12a61b8c16a80cb00e2230416288010f3614b429a8dbd069221341228be501d62fd23cdc2d50f16032c4a984ef0f361b8c03888c1069221343e28e16900301c4460880106922132400c78b12a613bc371807111821e6c495802312aa0b5406587c58bb225423cdc4ef0f16254c37182d5019601c44608349109a29444a8478b80e20d344604433886615d2287c725140d13be03888c10666229a20ec6cf0a1e1bca14ec6d713310976043808f037d065e1628a12827f04040cb812a81130ddc374872f146501c6044888b053a0c5c09f894904ba24ac14e8089111601c44a081a1122a23844008d8f07a901c64a8813f12920b540388737083a254c1a088a706aa35da20ec6270df21bf4299879a87fb25fc5c9425d93a6263c714841c827f0a7409f835705aa0ff44a980cb04ba21343c5892b09de250439a86650f3630ac37c852b0c4a36f23cdc6e10dbe36f2277c0d70342146c044888b062e04c424b80530d120bc410589c684bb0ff44a9825d09de0ff43cd895289df0ff44a9825d07fa254c27786e3067a229a277c2d507fa032c4a986f91c120ff44a9825505aa032c37c8dab053a16c46de863f0a5a24ac06b838b11f90dd61628bab14760dd453984ef0e851e6e61586fd0dc21b7c6568dbc87fb0ff4748892a8f17263c35b8e8d141e10764c182da87fb0a7406b8527093a0f2472c429d85aa200c416841d01960ff414e8c6b1579192e0dc829d075d0ff66b4813f0746200c1fe8955172625421fec2d5083a032c36586b7125604fc1d0882d07fa2dbc3058613068221344538b1f142a03b46f2441d905a272c4ec88630f890ff616a894900e2107209fc2d5027e252403883fd105a10764e58bd887fb04fc748892b083a0654044888b122a23844008e9712822f5c25a83d58a360c5c06b8131025626f45f08ad70ae2259c1fe809f0202008421483d50f161e6c3b087450aa60db43254e97900625fc5ee89f585320e9a09fc29d027e20b4748892b083a0654044888b100627d44bf894101ae146c18b8e95893a3a4e1e88e7093eb0e9c09f841d011e021c5ee81be827f107404482d5100637bc14c8e93109a04fc0fd81ed0f8a272c1aa80ca827f0b6c07680e7027e27d43e24e93836a07d458f80ed027e27bc3f289c69d23263c35b89d90f8a07ec747c0f305b535de5ff884c9ad325045eec73712a12f6671489d31d1d259e28d8a8c883b0e9414ec2ad12a10976399895084af097413b824e81130b0c5ee829d114e0dc4044868f0d2e29ac51f830919c600e405d87c481132f7414e88a706e20224161880314ee0c9412b821b042e259c34683091a0e044c74b841c92cf29ac51f809903f602f44b3425797ba0a744538a7706e20b0c6af830508ae1a340898d770839010e12b86e300850a761a082c305aa032c16e8a3f00720a744c78e9097a71cd42988c2a853b0a744168bdd05860b541a080cb12a60b7451f8039100602244958dbb0f8a02ec4f58bd317b21cd4648c3af07520dec4ed4bd3900625fc5ec429d86820b0c16a80cb1d2507261d383a9053a25fa044c6c51ad20aa464886c517ba35a41548c8f05aa2f4c06586b50d621a4c34781c901120b0c401879904361f1416d803301b62af61a088a681b71b141848a9f16c6276c1d281bb0f320aa453b8a79121a05744cf824f082e036c55e826c9ad32f741b888a705aa2f4c1a080ca97a72f4c51f4c9199c63a5a5e9cbc313b200e45e987c4930703cc3e241c9904603cc07587c50d6e2762044cbdd1ad22554161808906ae1b1408d82d50392136c1f98e950d26))) (q (q (ReplayFast.packedGroup 6 0x1ec2341cb99099d19ee027804b137504a63d3880b0d5e1a0c1cc81290fa6007406584d50fee003c002800d0ff602340458083069e0ce43d88b0713e61b8c33d854517e6304a3d3c12906a61f4a364c5e114a11a0e007800d000a20fc094812d868a1f4a094c0cb0116020c025804d01e204a40e0814482530014006800f019603c435b801d09aa1fdc3fd84ef133a0b7c3518cd70682202c62787bd143214b435b8a190e52292c29a8d0b1a6d032e065800f000a003436487f70d120e4c00e87fb0252134c5e587f2825313bc065800f000a003409487bd0d921fdc35e82b50fa60e4c00e87fb00a2013427584830d6e133c29e81a1130e15c4405850b128104a627780cb057a0aec34486830d921fdc0078393062e0074002800d0ff604a413a871106de0bac0d487a701a602340458083025a015401087e90932134c4d941298116020c04684ef01961b243fb800f07260c5c00e8005001a1fec028804d0a7a15243e789b30906134c26787e90d8201c409481a109de0af415d8683001e0014006812b02620bac02a80570e1e19343d341298d921fdc00e8083011a022c3e789b309a61fa4028853d009a120c26786c100e22b340078005001a1fec2a4854109de032c15a87d305660e4c06480d30fc6142c09483c313360b8a3f1c4ef057a0aec34187e30fda01040078005001a31a40d0857508be116c3d38c1112e6192438747cf801e13bc06582b50fa60e4c00e848f09d6006c43640cb819623ac00e439d801e001400687bd154e2862065c0cb0fa61b243fb801d09a61fbc2778005073a2644403862f0c3a18b431387cf084a1ffc1ef81e116e629924c8c6af0d921fdc24184ef001e001400687fb05ce0234045808300a2013440389910a1614b429a857102ba109429e83390dbe133c58386f90d7a278439983949323022c028804d0a1e1bfc34b8df4873b032c1ce49658d7a133a1cec7d306a6202a065c39d0d6e1b243fb87ef001e0e4c4b2899101961a7416e40cb8d6e120c0078005001a1fec0458051009a032a4c8c965001e001400687fb07261adc36487f70906022c028804d1322032e267853d0ace201c6a080ca9337076c4da88029323076c00686970d8201c40fe844d0ffe297430586130dfe202a4b2c00f000a00343fd86b70d921fdc00e848300a2013428584a50ae214f44cd84ce873b1adc36487f7003a120c007800d011a022c0418051009a108c1ce8a71094a14b427b880b099e0d041a6869d160e1f7c5fa8c96873b105c36487f7001e00140068965107e26441ce480383fa1ffa1cec00f09de0e4c18b87ef0d921fdc00e84d30fd2281427787e30fda0e744014a05801e001435b86c90fee007426984ef07260c5c09880c9025235c41ef4991882e13bc1738051001e0014006836106b21ef4321880d8d7a20324b2c08b010606fc00784ef07260c5c20b86c90fee007426987e90fde1f8c3f68965019204c440382ad074a0d5c2f0839d00e1259600286b7025232141ef486d8fbe013c025800d10da08dc2f48c0491d72814275486d855a201a401c8030bc2201a3f7c005001a003c3fd81a107251b2600e84b5140a13a22d9c7d306cb271c3d841a98352390a137ca5d005216e200ec00f000a00343fd84ef00a201341b2839310da09bc00e86a30d421a5c36484cb0fee25944c887bd130a1ba4373880b112e109437982b906760cfc47587d30f621fcc3f78477166a16cc3ff499180a21a84026869709961fdc4b284ef011a022c0418545189e2ddc58389b30dda23ac212496589de003c002800d0dca1bac4078c4f112d09be43684ef001e0d941c98317000a00343fd8051009a09bc0648d6d09dd0076436800f06ca0e4c002800d0ff60144026801d04df1fdc263853d034215c200ec86d09de003c1b28393062e001400687fb011a022c04187e30fda01040828a33136629140d58965025604bc2ba801d013e264417b8a2f073e09bc3b1499189de0234045808306ae0d64583834d1016329c4c84a59862e378a522c00f06ca0e4c2778317000a00343fd87df148a378c3e940d981b231fa522c00f06ca0e4c4368005001a1fec522880f03421d22522c083011a022c51989b30d6e003c002800d148a202c16f8cd7067e2c7c3d84a5187ce01c2522c6b7194e292c50c85350ecd28ce0078365072613bc18b8005001a363c3fd4a198e5230aa436c00f06ca0e4c002800d0ff621b43fb816714652646045800d02ba035468f87d290db0144026886d0d1a1a4c265486d8a16003c002800d0ff626443f9801b0a321f7c4058a191ab61a5c436499180a20134263853d09de02340458083132232cc35e83c3101e296414e8b07148a2be4388880b100e19fc229860b0c4e16e43ff4a4586ae2782519c4ef062e35b250cc08b00a2013434d86a11432274639486fa83370c5c080819b02550d96007800d000a0d943f987fb009601340a68d75032a032428d8051009a2adc59f857086cb25443e98365005e27444f9c4ef009e012c0078005001a27c41a781db13761ec21b2c7d3001e0014006834506720d4c1a783650fbe202c66f87b10a6a14b435787291ade10924e8c0c91ae90d961a2833906a60d3c3ef880b0e521abc1b2495181e235d24a0cd41100d1f5e0788c848ecf109430e880689df1f5c3b3868d09de003c002800d067a) (ReplayFast.packedGroup 6 0x134c262466381aa325232ec6a305b9190e002841f082a10840d3881d068a1f84078833317562e7224dc00510ba2aec35f8c0087fb373c0028399034e2074381802f078210541dd841f08421ac4333810b0b62005c21387310b8e126c1018b96834f0d3443d831d07fa0e6433181a70c861ef20d3c00500361fcc35787bd024e0efc1e0866511a20c7c4ba8d270192069c35e885d0ff635b43e34643800a006c3f986af077e0f0420a841f084233041998349173a335c3d889751a4e1af442e8bf50f8e03246b643fd8732197433186430a160ff2321c00500361fcc3578415083e10841998349173a1e8c22943fd800a006c3f986af08420ef466081ab0ae21d2419983490a7a1f1c66b87b117ea03242528880834f001440e801b0fe6069c06487bd077e0f0420a841f08422e74321831d01ea067c35b8d971a4e1af442e8a1d0f8d069e3de83fd0d0620fc1de869d103a006c3f981a70f8e0acc07a8c2915750ff600286a30d3a1ef400b8d1507f91a0e66b80f48cf7276c1d546678ad6137c6608e048ccb225c36e866514320ccc41f46658dba2744331c7e1068a20fa330c6c51542046c26c8e128927377c249465d869a21ea32cccf90939194e0ed8ad28b93172433340db8b92036a325c5c913d118162e486048bd717247184071926e01c22f1c7eb00e117862e489c2880b172420245df939e01c22a7c54f00e1176e3e0807080d717240354221844201c22e2cca900e116be6c580708b5737cc0384223844601c21f8c3f100e116a632980708a2729240384219843201c2277ca6300e110965008070843b087403843ef87de01c21fac65d00e10fce2d58070843f087c038439d8d7601c21c9c6c100e10d962f1807086b71b0c038429d8bbe01c2135c5c90fc908962e486628393172411241478b921982096c65900e104a62e4897c819717242d7408d8b5201c2045c5c907e902262e485ea810717241f9404f8bc201c2025c5db00e101062e486c6803b0b144eb400f8d621be2006c6b11495001600280410259001602784ef00821f4c00e8083001e001400687df00960d4c1a789f110161ec40ed87350cca01e413584250a56229a028c29f075501362898dd280970324046808b0106012c02680e301aa26cc3e584df028d013e0078005001a225c46080418106023404580411366007402787cb09be2542027c01d0106023404580411366013c277831500a21fdc0828c65160e001466b884d07321adc27782e7011a022c007800d0a621b8c7288727072a2434192824f033e331c5fa404f80a21fdc041808d011601044d986b7003a13bc025800f000a00343ef808907260c5c082804f10161cd42988bd31ca2032c3c3404f8fbe0014006800f0096013c1aa8364811306e46894051810602340458041136600742778051009a003424184d11ab6131c34b86bd0a7a267c40780890fbe2f4c405829d160e29d44f04089803a020c046808b008226cc26884831ab61af4407800d00a20134263899f0a7a13bc173839918be0e5436586d71016347c5834041803a13bc046808b01060144026848f00821fdc044801b0f961364263853d0ab6203c1b0829d15f22c1c325880a81131f7c007801d00821fdc1ad8393011a022c0418005009a00340948b0719ae022440780d70b8a1a3c566839d06ae07222e2c01d00821fdc1ad8129000a335c247800d01ee0b7a1cec051009a1a343588c250e96202a1adc04b009a13644d14129809e012c0078005001a0cf41b24041891e00740078005001a010441f812910161ac41ce864b06b50e76094880b0d62003c0068005003a1ef455387270df21bec6d5852b0ecd04a6007800d000a01041a6883e808304a43e580410ffe1ad400e81b9009601340a280c908ee13bc173808d0116125c3b5850b10160e7439a87031ca20e5c1d4412988ee0074277800f000a003418b810501ae25b424b880b0a161cd4358839d1ca2032e4fd889680830074025804d037205144d280c9152e1fa200ec683001e003400281290fe613bc00e87d301c627c41a7867a803b13bc341800f001a001409487f30ff6013c025801d0d2a1a7435186a919ae0d0440580cb0fee313c02087bd073a1ca452584411a4214dc27b8719138e19ac31f40cb801e003400287f309de014402684cf0a7a0a743de839d1496158422085368083003c002800d0ff60d04405868302521fcc28d84ef156e313c06487bd05b61714525401d801e001400687fb019604a43f9851b003a010444b834110161ac416f82dd01922adc3fb84db0fd22a6c4014041801e001400687fb02521fcc28d80cb003a01040648ab70fee136c3f48a9b0ffe16ce0fe8a6c8083003c002800d0ff6032c2d981290fe6146c02587ed008201340a282db05be2eac0ca81db0d6a202c2ba85710ffe10a429e83d1159a2adc29f80cf16c216ec309844c8d07003c006800502521fcc3fd851b0196022c041804b009a20fc01781c1131614f4341849701920512341c051009a11d423b89650fed16ce007800d000a04a43f987fb0a36032c028804d0b6620fc0178b350fee1af424a891d131516ce007800d000a04a43f987fb0a36032c028804b009a16cc4058b350fee26f424a80c901c611d43e986b105be051434e81950d0516ce007800d000a013c025835306aa16ca33dc1db0cf6)) (q (ReplayFast.packedGroup 6 0x16c435285990d5e24dc72887f90dc6246c305886f00ce005c06580b303a60cac53b8327111a0d5c4be8939157e20bc2f188df11fe16e46b18919100a307427688cb0a7a03543888ad3038a1b4c6a141d3802e1f9405e866680cf16c40e781d303ae0fcc19286c7074208dc03380888b4f252c60184270b4e291c00b40718506256445488c300622504038894b182e255448d8ab280e31abc49b87f90dc6246c2d88071105e25ec437897f12da24e42a2891d111a328c082898106da0dbc26081a9087a0f7c1fb8bbe923b1abc3718983123a072c5e149818a8a15ac651810506da0dbc26084bd03522efc23a83f709d212a24bfc91b12a3182c4a8497b8d5e20bc371891b123223944bd825512fe0d5c3638371012e223415a8daf01b224e4745896c92f71abc49b87f9105e16c4371860b109e18fc0f0843d14ba25b449c854512f622341b88a7713060d6c6838e6692f72b4c08280c9097a11d425840718d5e24dc3fc86e31236182c4b2886f12f624e44c0888d06e2260c253897f04fe078452e80709303182c4be8357069e25fe48d86e3064e213c3d18b690fc925ee241897b0d5525f640288e50a8a238c08488df144e1c4c33f86810daa1b4c13984bb0b9a11743ca8c810ad925ee26a839315ce166c65f49658d5e2b0a4a0c91b12b2182c21185fd0bf617fc5b3835712821abc21387a30ff22594417897b158621ba4bdc1e114ba25b449c8a7f144d25964c1888d062e1fe43578983111a259443781e1194624e452e896d89060e4c355496593062234651893909061aac1c98951974a29724a0c9570bfe17f42118941131e1b024a0cbe512370b44169801684c3142c5b54037869e1e8a018c031006e108c00382610f46366c16289548ff31abc4a18bf90a62394201bc0311186256401b826184c21cd6341886e84c3002400382c51c661adc1718207040218f201bc6e30d5e24dc7288983111a00dc1ab86c7074209845d5886f06260d3c46f884f0416352a130c033007203cc131825f90de03fe1a7884e806f1b8c4c186af126e39445fc83250d52248c01b80ef128220bc0d08510806f1b8c19286a9064624dc35784b116fe0f7401e8037163a18fc0ab87e304c500c60048959118617fc13086e30d5e24dc7288bf90e6a25441658a77123a21bc3fc8b1d1702121449180ff17be12c431f803700620f6c120825f094e11bc2748095105e02c436281a10636035456f891a81ff0dc416585ff00320024305891911ca0324077882f03420c6c09580fb12ca300c1208095012e153c22b875f14ba166c10586c503be174449c864d01fd25964f5824e8ff317fc0048007082e18e43fc49518bfe00240038951082e18e43d1824f011e0a040ae8d1f12ab0d3c43749518bfe24dc3578b1d090a248c276888d1ca21cd45fc80190c16246440288e512822f7c258894b0c7e0f0c01e803707b6090412f8aeb11fe11bc43785b90cfe167c4aa882f01aa25424aac84d0e421b1c5c5495186260684095813101fa015c4c08ad515fa237a4a0c88d0032182c48c880511ca032407780f3105e21bc68481a1069e305c4f88d6d0cc604c40ef893901fa134c47f805713022b5446f82730e1e19fc3698d430b7124de29a852d1639247671986c38d6e0b7a2f5c6c7012a22c41d242618012001c2f5868310de0b1471982e3040e098431e45eb8642255a141c8c3115213342f5872912ae1b0c141801d0d8100160028c90905b00144164915800a274a253c005094d04ee002813a91d700144aa48e1800a245246dc00511c1222e002888a8f8b00143e240db800a036a468c00519a523060028c8c914f00147074881800a31aa436c005196909f6002827c8b5f00142d7484d800a37ba407c0051bd1088e0028222901700146cb46ef800a1bba403c0051725200e0028a66861b001418647ff800a34ca3fbc005171d1fbe002897a89df0014277429b800a0a6a3f6c00518011fae0028b488fd3001459d47e5800a236a3f1c005158d0eee00283ba878300141e0441f800a107a210c00508410efe00283be882b001420a47df800a2e123e9c00515611f3e00289e28f97001454847c1800a28e23d3c00514351e4e0028a16852f001414b4767800a1e4a393c00514d11b1e00289ec812b001404a42838bfe255c3638727000e0a0a393c005002e236c05e80c500260c845bf46c792ae090c1aa884e8507255c14180f30d810a0e4ab828306431adc36042838012267c19085ff06ee1ba4363869b090a0a0c0ae824f1162097c1d246c796fe2c7431d8b3d13191b0e3948957032e1b061a9886e8cf700144ed45eb91860ddc37485eb14260c8c34e82d3133e1c72333cb7f163917ae46183770dd2199c38f871d0bd60e72333c8c306ee13343338b4d0a062c74220843d0cf62e244cf467b800a230c1bb866703161b042be867a8d83230c1bb86670a0614f44a18cc90d7a1e6c60e825f12ae0eac35dc195130d199e1bb8b4d0dd22784193801d0cce1a544378e510d070d4c4ab466788822d7c58e44cd91860ddc374866710de0b145b384cd1432110459e8b1c899b0b140cb86bb0d06097c12084cc8d77255c0cb82c5125a182c4a185190d0609840b68c868d072acc31e466791860ddc1a9834f12ae213c3948ae2899b00144bf84cc87f30fe408d8d0482df15240b785708ccb) (q (ReplayFast.packedGroup 6 0xff21dac68705da2b22113c4ff0a01089628285070d55065e408801b107505b60cb843102da065e1be8377068221d20b6c16d032e112c23b84b50a320b0c35f8a3d1a5a323c10b80fb0416386452b83b515b2125429e853f0192009c51f82db0d1e07ec1138723074a191411281950ba217b421085750b4602cc214897288631cb415683a682db05b42478885032e223c39486b10dba180a0cbc34110ea1ba400e819704d60d5441b8b1f138e2da405e802d10b905b61618a3d1a5a05b4155867b053e2a7c0c3818f108e00744cc88a1067e24ea0b6c2c31566112c46786bf191e082c1d3872911a21464618894b1272166c4dc8a4d0ba6301404483f707d21e3c0b6804d190e127421887a491a3255c467c2ad1621232e0fe88b48f0b120c3c2466588ca14bc2c643ef87de1992057c591015e163245ec6bd0ab6310a451c5330df921a6298858d08d2189c336854d0d361c623c5c6b101e21e2c65385670a611df62ad87188e8314c437d43d583420f52068c44b01a10da602383688e7f060c4c844db89b61df2103c1b5040d1ce604388d089571384255402f8e6600ba2b5c56b0e711cf62b5873c89cb15ac27244eb8ad613aa0dfc56b037d07062b581c08a7315ac29c45378ad614da274c56b09d11cde2b5873e8b2b15ac3a044718ad611c2239c56b08e511be2b5846e8acf15ac2b345658ad61592011c5950045163e2c780228b27164c01145918b22008a2c6c58d0045165e2cb8022836f06dc01141bb8376008a0d8c1b1004506ce0d980228aab1554011452b8a56008a2c4c589004514a629480228b07160c01141b98372008a2bec57d00451346268802289b3136401144d789ae008a271c4e3004516162c280228b0f161c011457f8afe008a2c5c58b004511b6236802288d711ac011446988d2008a2bdc57b004515e62bc80228abb1574011455f8abe008a2acc5590045155e2ab80228ab7156c011446588ca008a297c52f004514ce299802288c7118c011472b8e56008a2bbc57700451cc639b80228b03160401144df89be008a298c53100451cbe39880228c971cbc01144dd89ba008a017c7250e6200ba227c73311f1112e48c804f0896166c48885e51231112e225844f0b9d06b622d851d0ae900be01780231092201c1a288c51032231c54786af035a142c29a852d17c603546ed834f034220ec5a88749119e383445d873f0b52192c43b8ad303b60a8c70341ad868a201c4628a8f0d5e06b41a28807118a1b8c6ed464b8596366c52180bd0c95212618d83191031201e3788cfe825304a455742598d6e03cc12c47fb8e5a201a0e9c2a10526025209cc84d043604e44f5402383a6228c1a0802283a721244be88bd053e008c37887fb0012074c0f5824305a2284c13289ef014e2b941d747fb92fa22f4424829f00461bc44c68869163e0b143fd80c91566249c49f8527128e0ebc1d2837711961ce24a3c97d117a212414f898d10d20b140fa8a6b0d1e360c2f5808500461fec493852715662c7c37880a704da098c305824516d6251c00e8377017a0e9c0ae8671082e18ea4c8c18102fe27fa4c6c353004526060898a2292ff1adc07882e081270b3c049497d869a008a4b6c35b1abd21264248355004525161638b2e8da30ae4368448d836a12324a1c5b90b36013a403c807074e06d43d348f9855a2202361c2c50d8523364d5898284530b0c4f58b4f109a1f4c1148144905306bc3b3477d87de373212ec12d0e31008e12e802310d2251435889d913961df469a42f7820a0c741b08cd518de0bdc2e6804e884b134c212425d928a008c43486b113b2097445e88290036249c01187fb10d109764a2802310d21ac46dd87fb124e25b43be894317f20ab41d783a704ba060c04a85e5127e233416482dd03b6250c0278d7b11f123364a2802310d236ec4b6877d0ff6233407b8d2516ea0724027477d928a008c43486b101da1df24bdc6251502098a4b6c02310d2251435882df05b60b2469247fb931e1fec6928e8e92cb182c52e804e92831b8c68c837114ee0ea414c88028047008c1a788488f271f4c3c9491d909a0532443c73315e1008e0118945068a22f4443894291c326fc0418700910f1abc399862f1b123a0c37c402380463772333ccf7159d008e3338927004625144a182ad11c2221c68c8339114523e62f488f891c303744f881db143e24fc0f088491b12142c465c49d0bd20f2447c47e384ee200a333c0231052199c4a147c5855a1fac1d3837910991a963e983ac8ccf0ab419c8881114518f61be87c48bc71ab46ab4023928a008c5fc88bc87430e8433d85a7822e0c12011c927128a008c60440e5822e025203fc07f01ca2d8213cc0f10f1502b61d48279030202b404a44a791d622040d787e286430b441238c3e840f0aac39041d3853e2bfa018c2831152019c4ab8321006101c6008824317c900c64ab803112361b0416e898f040e3a1c12a863c80cf22a446182830062250448d89590dc61abc3fc856b00ce129c437831306362234417837114ee2e7c2a780711272005c2a28e5f03a6179c47f4071818a01c2253c965123a20bc18b888c83a71abc189831b111a20bc1b884a711c21e6431f869b16fd01c6008898f03a621bc53b8b0a80cf22a446186af050600c44a0895900e2169c033897f07e6263c00b40678b4e) (ReplayFast.packedGroup 6 0x2842b643eb8a8a289c38986810da612ec1f5879112e527be39881b9075927b607580f3082927a62858d490a61274e017819893232fe44e9496d855a25b439883a692db1cc44c845eb843e25b2152c2a500e609b2052c5c70bba1a9c13580a50bd5278e03e887293b700bc39b49d3932225724e7c6c50fa62ccc3fb46a58e621a9203ec07d12621adc4c789d91a463a3c3de407d80fa2ab24d7cd6d07a901f6542807d1066006c06b849d0a16149c28d895b154e26ba4b3c73118a90ffe1f3859b079239fc5878d450b9e0ffc0bc827314b631da478c96702361ce447849bb8e72025203ec07d15051fae30a860f0fd501f603e8aed12b526ae1e485b9188216fc62386850b3e00940678495079e1454292876080fb01f44988a87129e0f244d588530c26310416b85be935701f44988b1f019224fe293849c919709cc63b48b1892a127423c847b01c212443f5c1dd114508a6073811304511c3635a88ca8afb1abc29886f68a030a6c33e4331913e00741978864803b007449642f78fd6346439f876684ef1b1c192401d8bca00720a9c55704b90076496801d009d04be295853311a904a60c181be805709ec13b870d18c100764968153125a04bc45c802b1cf20ab4440889f003a0cfc422402b87ee0bdc4928129010624a400e884500561a3434989a10c2629740ed833109d632f416d4331803a21144948129005626843098a5d03b61a4c346812f117224b41fb82f7124a0ab404183af05b632f463a857d099d00ae09788b9125a00ac198892f127e1b7c37089ab0a0a2352198c929003a0cc4422402b92520074422802b0663184c52e81db14d6276a015c1291106209418b8929025e22e449682ad003a211446983af074e0d5c45881830056227c0df82b9047b025c44d412f8252220c17b892507ee020c494859b125a007442283150a02209411e892f134226ec198850b025e24fc37c81ab0c16336c2ba4501803a274c422412f904a1be449f89ab09d606ac27b8caf025d0cc63718330847b1bc411e4129803a211428088b906960bdc49282c3125e26844e789310f0e04a24c4c53d1312156a4ebc6c50a5613dc2448b2d099e046c2754129925a0b7437c89ab0c3a04a24e7c9a1125e140445c82c305ee24941fb8083125224b408589bb024e0b740ed8a5d0c161be436f89cf09d6251a4e7c6c5165a1c0c35086df099613144a3811f0acd140617b89250d8a0fdc041892d139e26845e18a3f0f8a14042758e4f0176030426549cf803a0d5442242f79252166c17b89cf12621afc4eb88b906fa278c64749d785ee273c1618929003a275c42249e384162b224ebc9311a8a082c1ae83318662227a4e7c01d108a273c1a488b8939f0bdc7308501925a1fac280895c85ef24b400e88451106273c49882f711720ab44eb88251cf222044edc33f113d275e1f383f7062e041466a8cab0e1639ca17bc2f70215273e441801d108a378441289cf1172274e1a58e7893a3041c25f49cf925a0ab43fd49bf986e08da458c01d125e26843718e0d06ea30aa12bc2c5074e0ea433d88b102fe1a3c375832314d6276412b499b87021e9c33d81bb075d26463e981bb000925761d383a9036619ea475c3810cf518ee1368265014e062e0c18990803b007444f818b068224ba0c5c18b0d621be437e86df0dc2235400e892d05461ed20c5c18b125e18bc496419f882e108c31d418b9336007600e8931031622e40cf892d054e23ac4be852116d523ae0c588b9125a0a9c30581f515c623ac13680a70d8d067e49789a1033224b20c5c92d069a24bc4d08198803b0074374818b0e3a1afc35e892512ba067c45c495d83162b8a0cfc8830d1a25740fa8c4b15d62094064819f1439062e374892d03160ddc4df418b925e26842ec401d803a062a14bc2970cf9007600e89be9387039c58f49bf869a22e200ec18b003a2b8a312c1b3037602520c5c92f1342189427b8b9a803b062c00e8da11261062e0c58503137e2c7a312c92f0dc618924dfc0bd02b9189649789a10df236ac31288d4937724bc4dd834510ca268437d49bb925e1b844d586fc9367111461149ab8c5a38ea49fc92d14a61be437d8dab0c3a24fa4d2c46d00451a96236858b0d49268e236867c93370d0444f49978c62187c46a4991850202524c6c6bd0ab61c724bec8eb074e06ec36349738f76193a4a3c52b0a6610c249fc52b11a90eae0dd82b1075509761ce825c924f05745f2808f1a2d0296052823687df0e4c24183ee92330f4c488c78d0cb9234658986f8889714bc2948bcc80ff112c03f43d588960f520bbc44b02ed233e2258bd09147112c4b94271889609c244dc44b1d1522162258cca8523112c1484875889632c23d2c44b16f11e762258d428f2f112c68847938896265a30bc44b0c2d104622584108e8b112c3a2475188961d423b1c44b0f491d86225879c8d3f112c3b1408188960202343c44b0ec11976225879683d3112c0f4460388962b6a2d1c4650b2d11162d18e4d088a1b8c0fc85e50c05168e0fe84448a0b2fe4451450183761f4a222c5011c9a1414371869f0d5a36cc2d18633088a2a4c301c8a9066e213a2d1c6e10dbe1b8c34f86ad002600540058b9d07760cdc2e38635174d141e34b86a30f2514162f288c30bca1404371889b10dd1406356865c88632eb400980150016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x213417f83a48197032c180821b109a3762186c84d091a03940a44301874204e411b8063045f1f4c1d242278e62255a111c0631451032e09d80cb09b21cc426f8bf9045e0e943e98063046e0bfc0a280c912ae24e43b5892c819708bc06581cf08ba020c09d8223074a1f4c1bd837d00c615ac11b821705fe0c040448145088a1ab411387ed01821aac2e085c3149e03a427289d70cc1089e01d803313fa11bc21c8437149d032e22e81cf0276088c1568d9f0ff61ccc3e9837b06e2018c11b821705fe0c042f28679028a1c840198227019608a4186887a844f020c38083f88197020c27286b90dde030460f86610846032c113445d8bd21174117c22f07411176270891502760e941be856b0122103e49c892d1c4621ba1fcc0e905fb1f1c3d58e610f790bee27b85648447088c17e823702720bec1d243f1925e03bc43d430d8682225a17ec69d045e0c32116ca9b11fd088e34e8223045a0c32111c0630fa604e41d241cf809e0d9447f835b043e17ac2d788a9044624e417e854f09de0c2c1ab837d00c6044c4ac82370dae2f1c602870f10de191415b83f10b32073c34583c108ee00e449684df09190bf647f82230bba252c49c85af043e1a5435482c3059e0b34437801700be08dc01c8ce7125a067409d83a505fa0512111c21f05ca046c20782c30bba088c496886f12960fe454e84d8881f0b9408d82231bf50fae0db81b101290e4624383be86df006c2478aa7088a042a144c6bd09b2263438c80af0512164217ac6af0e810bbe34682eb8e321c74144c7cb0f820a241c842e98a6614ac58e42998d5e1ab408541098b26164423484e68137105c2328593032215a2018c2b906ce23ca000c09b06a600c4000895702c204242f4890107ce2b241778dbe82c3013c4ab40ff806203fc04d8e23125d03fe1a9809a818b026c1a9809b00622964418409b82c200c400083670136031407f8521115624bc4d082c505be03240788d6d106103fe0b080c5006200041b385450ae2068407f8d3d115620c449789a1058a2b0a07fc00106de15140b0809b1c5a0db410986870f3e15b425a88d7053203fc6df84bb15f60bbc3428461081e174c22e40ff8a8a0bac1b6836f177e04242e680fe818b151400082eb1c5a12d446b836d06de11dc28d8cb707d61254109856d018a10a443a868a813700042a282e914ae026a14cc5450136146c70a409b806200041b083570a8a1c0c04d88b9125e00742b586bb1b3d026e018800106ce263c35b89d901360a641628c9319320b6a14cc98f0d6e0b741aa844c82c300c4438885b0fa2269c42f86cb18b200041b7836d0d961514290898703462dac2b681610bde116c27a879283530a6442640a180260054493403180020d840508dd100020d841b380a1035238041b6836f19d2151471684b511ae1b8c22782f50ada084c04087bf07d624b435780310dfe24dc2f6864f18b21a0443a845b1b190fae1098477092a2d046c642f5889e1b8c285851b125a1abc01886fe817f02fc6e4421392e615c20d4c545020a0c5c00082eb05ea028425e868118b20db41b78e2d035202043df87810d0a084c0e2864f0bde16ec2ee804f12950286000854501420c5c08282eb097a130417a86810b9a3162175c68905d612f207fc0ff05e904262a28685018a12ea07fc4b91225028605084770002151452b8e1d05d60bbc48980c58cfe172c62c40a185ce00041b3836106ae02842a280c5112622a41568733075a06542338571114a142c4d940c5818a1abc41288b9089e24b2062c6e30e0612d40208545018a03fc58283eb089e24b401885e70dfe23fc49b884308ea2e0a07fcb0507d6113c4968031123607fc2d240c58e06010408480c501fe0fae412882f0e663834728861d1b6903fe16986e30e06113c49680310dfe24dc2e4824501fd031637180c5064a20bc302873314121aaa084c6e313b622e46098db0818b1b8c2278325064e24b40188605172a1bfc355850b0942127c6be8570814300041b083670e060b9c25a80410de20d5c05085b10212041c4d086e3058a347c19286050d56031468184030ffe0b8a084c857113e205c078898f07d502863788a5f0142215c44f88170fae2292050c0a1020f204c3ca885881430b143718a3b175627640fe880b125100063ac800108ee041c2a284b51a1e235c7168a570e260424326851b092a15b42b880a1085221d2083c0010626041c18a8962820f1d640008313062e15141b289fb0cfe1b2c36b86d512d220c44748809120222ac4f985df14be0f2452b8a970b7a16e408380250fd525a64fd86d706ca1d6423b85dd0a36125c6d4896893f71d64687800093e71b2c36b88311396026a3acc5450eb227cc57c89a093e71d6400083130a8a21943578af910e11d663ac8001062a0c4c4b1c859062e204c6278a7b10ae21c43cac44f10dd1d663ac8001062e263c4128a7b1cf11d660008317189e29ec04d83eb080610be73c8824880703c40798dbb10390fae5d58c9305b5026e6388a6b1155016631386fe8003328c2a284b51b22235c4b18a270e26295408486810daa1b4c17884bb04e6173422e856d01361a1c0408d8d10ea1d643c0842f0806016400082128137151451386d51b2212d446b87130da6258c0848a5505e209cc34084bb0b9a11742b683eb0136100c217879492e7) (ReplayFast.packedGroup 6 0x32e461a893b00ba1f1c4c0834111410176076805c813707ac04d41cf927217a447b804f027624d41038229039e24946bd81db03dd073e0e686bf027624d449c804f0bd2081c04982290f8e0e840e74229839a1afc049806111760b3404d835d1976392445041cf8196073a103c8f700c222ec10b822b03de24941d08e2b03fb1adc12941ef839a018445d82e7154a35ec30981e11276283443386dd116a094c0f7849a80bb01cc02e41ef81da0d0c433413b839a1afc09d8011059a085c0f7813314fa24e209dc061117604ec3e3870d1c5504ee09d81cf8396219a0e6c061117624f409381cb10ce0b0c4858e390215072e03083451175051e51187390e7e3712099c05f00c604cc3e34143859e28840a38095018e0e1434d8308811302240a1884100c222cc4e18e3e828f055451080948287022416780611166049c0a38063186a240c0e5885f0e1a042c47083e511ee050c26f8b271cb9072e03083431165051e04482cf00c222cc4af8127028e042c4818c3511ea044c041834310be39b40738145032a06dc272851b1732307a0a3c08900c222cc1a1898f10bd04ee07686b51aa904e6149889c82670b3461a4089811223fa065c6b71aa9026e1668aa9055e30d2044c061116638fc4b585e501120b0c03088b3024e0b6c07880ed02161eac03e82170d7e29f2044c2c300c222cc0938063046a30d4481897f021501861fc80cb039e08cc1038061122a046c36282e51556020c21c845d060a27dc35484cf007213641be841f0acd018611982070cf6026c065813908ba03ec089813b026601840648039083e1f1c23b845515b21ef443d872909dd0186099809b027604e422e8113019601840fe81ff0fc2388c3e34061827204cc04d813b08ba044c07d81cf0196076c04485e90c7a0bf40fd81f700c2219c1a78846811304e40a78195019611740898133114e026c09d81cf0116022420684590a3615d2099c13b0272073c0458233040e19ec04d848f019600240e581cd03de08a42f48133061a12341bc8d2d0516051c20c83e308e61032099c233040e19ec11485e9013604ec09c845d01f604cc1d2837d12b2115449c4229819607bc0e5809b027604e422e80fb0466081c33d81cf03b6022431e82290cde08bc0a780c905fe2c3c22a8d6a85ff24d45dd88f6845f21341d1828a8453032c0f781cf0f8a0222030c2291cc20182114c455120504ee09c813b0136032c0dc814f08ba044c24781ed166104ee06581390372053c01c845d0226073c04d81db0f8e04ec3e18d7b05fd04ee04d80cb0072044c07d81cf0bce2c843d54139827608cc09c822f02260c141b88229086d04ee04d848f060104e604d848f0602032c0f7813b0466081c33d81cf0112138c1d2835706fa0dc409c8938845f04ec11982070cf6026c24781cf01960cdc11781ff0606102c27283d788da022219bc7c70466026c0e7833701f62c3c1f382fe866f1f1c182835706fa0dc43de8897178e25b400b4303806a27f2180c96d0bd21392119c22b0195081e1bd85a68137073c06582330456026c48a85e901160c0c19b84e10fb6081c206830107ae0f942048371086f21bc19c88a8881306d41d243d78fa611cc20a843715ce1e62180c1cf122a022c270840d0fb606e423584630fa60c042c28ae70f320c1c210841f0d2a3812103c7db09c2179c2f48915019608ac11983c3114e1fbc20483d7039607ac230820706fa280a103c915039e032c0ed8207036a213428387d30516191419289b5129e24d445286d718b1081e03d8207045d11860e781b919de128c2cb858f00f6192c2b4820708461f4c04a814705150cde4d6809a8607022c01e8039125a1384255846f091a103421b84728137032c1158233039e0c0c19b8461013607fc01c8035011210e431e811b1262249473081b913de053c3e986a50e41026e065822b0466073c3f981cd03d607bc1728089124a18f44988e61037227bc39887d308da026c1034461839e0b3c0898aab147a24944988e6112da24b219bc46109420cdc25d87bd0c7a005a277c6bf06fa18f430083ad0aca06e225dc1cf019607ac0f781ed011218f4429894f097621ca19bc4a108c2073c04187010606032c27787c71976219c0f581ef108e02241a88337127513be3818461039e020c38080cb046613bc0dc84df19de145c20f8569002e06e44f78731134a1f4a28bc1b9019608cc0e781eb03de02244f787310fa611b427acb650b2d13be73081ce8943073c04187010606032c0fd81ff0072022421c863d08de12844338e6110e512860e780cb03fe022431e81f70942253c42984bb8f8a2ad428b895a897331144658caa8943073c06581ff011207dc0418701024e398442383511b960cde2278337114111be0dc84df029d0c0e06588f508c211bc3d581fb03fe0c0a237c0cb03de07b4181c30310bd118608980e908710c0e0e780cb04660224230868d0d3611bc21c819d060604ec1d2446f807203a43d581eb10820d44480844f06722262230c0cb0456357c44c809308c21eac0f5833710811186065822b1abe22640fb833d108111764f5891c887327ac426814487f308d406543a181d203bc3e3409b80f6110c04d413992b22f1c45440cb819600140d4813886030eb4677867a85ff108420f84150f5617a458e40cb8602086c06581170cf6)) (q (ReplayFast.packedGroup 6 0x87c275808302850c0e4ee88411cc2087a172c9dd10820d6c3628e61108d073601c80bb0f6106ce0e7896d109d030e39883a903660e9a048c0910186073c1b88839039a0ce441a41cd839e1f4c0dd81b51022213c103851b01ae2f0c35a81cc8187073c0618005039e02441b88839040e213c39988510606146441a8bc305b61ad406481cd9096081c2f48a951081030e0e780c30e62213a061c005039d0246103848f039e0244167830d106a07341bc8697060e0c241ae833b0186214419182e486f3073c41a820706a621441ae868d0d8a1bec4238e2317f10d760e7827d10a60b3c10382a9060e0c2442380fb015a11545fc430d859e2f0c16d868d1a5502460488835061a1a8c34b830706120cec53c8e408677181c13f40ad815a0e9a186c1cf106a0c341d383a9066e39020d9c1b30ecd0cde53b87e313050c3610381cf06a621445fc8e23108e1b1419c88390596357c5b188cc860301840e740918122214416d80c9040e0c34423847706010c360e7809110a22f0c34782c30d1a0c1c5b188cd047d0c063a5820682db0b0c173816d0619081e1808206861b34b40a6430385aa34a2180c35310a2213c01781cf1282390217fcbf905e90bf635787291b550b9619d883885271cb43728cf284a70d4c428423f868220e2119c20b16f6087a117c4d1196508ae2e785d304e608420e7c83b039e0b545db4207908a081c41a42298d42120c243869b0d6e0b0c3ff82e101e2265440541cf906a073c1038844844314d45d341f383e63142103c6b713b2072c51f41ef8e5626320e7c9dd106a2104161883b039e006c2478ab30215073e0cb805d0f9a073c1ff8e6e839f0b0c559884a839b20d4422839906a62144285815f01c6073419c8839156e0b2c37183711306211c59e8a250d8a14dc408841917aa198a0e6c353132221420afc31b02bd02360468dc08397263c07987b082532cdc09441a38dbe1c120c3c62110fd05ae29686e1090a15320afc061102102e605c81050901051e3258146829b1cc40a3c6250759048e354869b090e120c09183088287132c26384ff0acd04e62c08583075904de1658d5f08ae278209ac1870a11044e2ac85928137155c295859281270f0c4da403f807e39340a181370126026c09940938286021409b81d3007e06dc0318e4d024e04d408588730d7e21ac271885f01360514437804f08da024c058409b80c6021454c81d3036e044c04d87e1043e01cc0a680b0826f00fc0a181b700c6021409c8e4d024e04d408588730d7e0174432847710d621bc027829b08da02c42f4885f07ce051c0498af50289024e02e8137006635144fb87e10416024a0a3c1b709e9050e09c8e4d024e04d408588730d7e00fc61a87cb0d461c6c38e855f012a196c43741399c9a049c09a810b10e600fc395886e826b04e407780e90fc204d40a381170285053623583d6828f04d409c80ef01d21f8401f84df029a06c40a14135827203bc07487e1059a070c726886b10b60174173805300d2018c09a885f186a0884439859b07ce397c2a58bbd0b9e10043268647078e08443c18760827300fc26f813900c6051c04a8117036205220a3c13900be01a401f84df1c9a086c5db81470fc2121c049868d1bf1051e04781d304360b340f5823f03b2387c6314139807e137c0a58ced022604e43f0814395322eda09cc13903ee2eda09cc03f09be33b40a781b7012a04e45db413b8ec6154201fce4d00ba04ec4398545007e03ec25e8bcf0d02215c38882cb06ae153c73089a88277269c02e870310d600fc08b80fb0fa2217c437804f053635141f3820b19561304322853d0a8e04ec04b8063097208dc2f78c3682771afc3e58bfb1869026e08b811300c6352c54c87e0807f026c064803f10ca146c55b805c8137026c01f813b00ba12d40e6403f80ba026c4f3803f0fc20b3c07483090d7e21cc0a3814310c1051e0318739028900fe0d2805d013616ac182820b00be03bc0a2814b09c2217c0a386bf06121a8c0af8dc5014e00fc6a2886a807f0f740ff803e82bf1afc02e83e7030a1c8c32285d4828f01744b085ab0fa2216c43987390a8a33f46e2842b03461934323816b0f2504ee0a38bc0813704ec10d809b17822edc511815f000e072a0e6c149028a01a4272409b824e2f04511809a839704ec10b821b0fc2072c02f80ef070a26ec0a241cb80ba2184439413b82762edc0af83831781057e093833310ae288c57783850fc2025439c8b27013504ee02f813b176e07dc09c809506660e1442b413b9a962eda099c063036e053202ec05d0d8a046c4fb8061026604ec51b86b1118a389c58f8355107504ee09986c50236018442c813b11260b2c4838a231aa6243c1c28357118e087c04a88e100c61ce445c88f1028a053404188b3019213644618c2515ba2b6424b88bf118a142c356844500b104ee030831f1bb504ce199811b024e0d2409982c3156638e4085807d144628d41a688aa82673914362811b024e288c487821f11c2026e1a288731c9a042a02ec1cd0d7e018445d805d00220b3410b813306ba228449c8a7d1976392202ec05d01360eec01d88a703960b6c433409b80ba04ec0e68007059e044c4c08c351416018c04d841702be073c71e83e0839f03a44d8409b800e0f7c3ed83e280bb24e40e78847039a026c0e588670586) (ReplayFast.packedGroup 6 0x1c0c00d88130fa20204285852b0a660e0c5d7817310ce022c23b8495078600ac42f83ff028621aa015c6550e4a1b741cd8469081a19f4032802b012a0fac1fc4289863a10ac4094081809e1cbc4d9886b0b361b7442d828910ca1abc2be860b0c5e0e0c52e85b9007a155c01483c303ba21a4117839b09be219c42f8813159237840404289809e1cbc4d9886b0dba1c0c1cc87d10036204c21c846910be0ffc433855b051110e600d88130e5e26cc435804f0e0610e41f5865b088a1a345d844458dba1cbc38c871b0aae1f3c1c1867c887321cc3e885930b2e156c1cd886707fe217a215c315007f00fc42a44178d5e14d4287423b8c9208ec2fb440f956a00045fc440b802a002c00983bc87e7006c41543c187e60f02204c82700362492200c44513810fe62af802287c70d2c42c439b89c613741cd43e18d0a210a1ecc6c5098909d637487c10e45084e13a82130d3d0f5e3f4803c87a70f9c62e8e7e87430d5c1bb82f30572215a1cdc8650036204a1c5c2a700790e163e5871c870718743b7437b8a6a221a13dc27b0e350de610982750ead0db6394837715c61e6a1b4c369109a0dfc4fa4369875223ac1d741f3890607ca12fc3391c410896021827d00fa22b419c887283f3182c1e18a60808725041b886e3008608940fc803d0e662552112c3711282010c399825f12821ccc1b886e30bd6010c4c889830c0a089418f839916b6103c49b806711f90896030837105961b8c53b8457043625044a487f70d8a2d8c15582a9074a057446680a70fca08940fb86f504d907e65f8829f03f2358422182cb06e229dc7038b3d074a05fc009815c820f21c4083885686bb11f434584f310850d6e2be86df0dc210c43c3408187ce173c322820b10aa020424980970f950cee26885f08617136435e855b0be2131449686a103dd08ae30786150ec502061f385cf04e6012411583690f0211fc04084bf02f2210a167c50d0929094e2cd8049177a173c1398ba90ca231dc3dc85430ec5087630a860f079230c445841f389a223020e7c4790a2a1252086c76d0219072e59c8d4f1025050e36f85e2818f087411b409181ba310201ec03d012220dc1898317106a20440e78851018e2114051c0f106b500f64ee8091106e20f43e68143108a031c428803d106a073c408833b01ae094c16783d4807b050c42280e313ba031c428803d1076028c356884b122e0b3c24c8bf90d0a19642dc40a393ba031c428833910721b8c071803d1076028c167884f182e39aa051c9dd1082031c428803d10762fe4051838b1095050e1ae88510286072c41a833910721b8c01e883b109e07cc3998c9c839736ec0e5830a86bb050c1a9883513b2072c1adcc0b05b5028e35680a28677024441b88451b1e094a185c6b105b60b7c164844c8607068428d80dd056a0c5c5c883d486031b8c3548489091628245f241a9835220b20a1c6b70d5e050a167c5b1122e26f2160c7a30df1068e37e81a31855094e42286b1107a1f34051884b04a6182c16089ab10810b0601e883b0d622fe4051884b04a6182c1b28091106e0c5c16a803d107620f43e6859b12ba0d5c52e85b903b600a416e82b305e60bc407e839a84a700f441d8bf90a0a1bf437c852b0dbe2e9a051c03d10762fe405184450df1088627181b9029d073e35889cb089a1ac416d82dd01da073a0f9c03d1076213c39987a30df21bf436f8220832f148454641878d6e0f6c07984ae82fb108c3d1403d807a0d3442841738e5622f2080c5f50be5028e0c3852b01a100f61a2803d0732065c1298839058220d201ec2531072024441b88450d5e0b3c427872f0e4a00bc429883500020b144238483014603c426a82e3095e076c01e81011a6207cc08881150f161f7a080c3c307b2178414e40a3908a0b3c427872f012220dc392885306c2069418a87cd10220e7c70d8101013b0a440d2839f013a028c67a8130820304040b9854902f90b961e98027004204c2167c25310721abc37182cf193a1e8a167c25310721abc70642bd8036042a15bc72f05e9094e18f8b968127024c257423f862e00045d4836d0a821c3c32e82730c9a1e446e382f107da0aec4bc879d00aa100210fc9b90de618443b0420789622dfc45b82e283ff1d543ef41cf858e1d4a0e6c6951915050e1298834818f050c06380e3106903fe36686cf0cb9031e063834d1075031e1cc89c5109e050c064848f012220dc06b8811039a214c11f82c511020b7c16d87310d1a1a4c22680ff148e211c08a80c702aa013c2b38404839b050c06b8811073227143fd884e8287050c2938c8683671d9c560416d88d2138c011415f857a31220a1c143009a047441e884f0c2e16c42f48917127d050e3068b42823b148c5fe40d1888a3392048c1b3039e047441a809101a2214c35f837d19c60b0c51e81cd14822144103884f055a05b4027411d860220440e780d110a602440ed820702be03745b6827d10a103460e782e5023a20e46af80910286338c06880fb13ba21040ed820708aa211c15487b1043e07fc6bd884a8287073c1b88839023b034407d809103b6081c0e780611022050c41a844d023a38ba0a1c207039e057c15b8a8881a32774420809103b6081c3e6814305860b3c16688350f6203440ff884a8287073c172870313ba081c247830906160dec181884700c2))) (q (q (ReplayFast.packedGroup 6 0x1b8c22288c300862234200892d006e21bc5d582c50d622acc65c8a3b08aa301405e80c107360cac3a180410bfe12d4706843917f100de200892d081a11144618043111a0c5c4728805056a00dc34686ad06da252c4ac8a89088e07845fc803d138a25f201bc401125a103422288c300862234472880508aa25642238bf908563944295803688ab230c2668a4a888f00041814401881a11144618043111a0c5c371831f00ce1abc20086ff10de24dc15a80d5069e00f44e282d9048a2d52222c345003621bc21bc92d04971adc125440d881a10da215c6f90dfa1b7c174440d881a0e64454833d068210ac01e89c512ae0b241638b1f03ea005c01680330f5225ec4e344398a36239440280d7062e068474a83d488071ac4201442b867a0ce41a0803d10de32e44ab440d96ae230a125c9d90495100e4318402880f21bc1a288c2880727644e58016880336ec125c98f1c66301416d4249880200f210ac5ad042a09240ec42098a5a14d429886af0dc6113c125801105a2082400a424b890613545f3848d095e0ef4363824b00d232940a5811507750ef604781af101d092e26a8567012a023c24187df022a29c44f083231636092c00583bc87f3090401e41a9835222021b4c72906d105ee0bd8ce084c7098c01e43e1877612ba1d0c05d10ed06ce398853d0aba06cc388437388f2395c3b9876085fb06e416fc96700790a9e19386951c19075e00e886482530e8412683e105fa075c40b84f7049a0b7c09482a71066097441741d789fa13e4211824d0d620b1459e897506560dcc0eb824f05fa066441743e185fa30aa1d0c2fd049a1ac46d58deb0df2187441741298d62093437c8c2b09ee13e427e882f0736205c094893310650e6e16289750c0a0caa16fc6b1049a36b437c413d8c9604f2153c82f02530c7c38180050e66034415683af02520e9a13ecdbb131e37b473182da849b093401e86e3067a205a126c6e317421b7c41786390e660a9c3da8d88828f050c40c4005905e1794415814710321ccc126882501a2010c15688170a36001413e83a710660d5c3e986d70bd202ac388881f09d6013c29e85451c22020c41381db1652131a126c2df049a204a17ec733105d0b7e520898f080509360a3881900860ce440b4147828620cc41787250bd2051c40f413d93362572068c82f0e5e093437e800d106604f440c84071026362401e80d1105607844b2424d8e5e14cc1268ba10c3a0b7c2988d01104a142c2f485e5103e2a54415400d8dba1cbc00682fd0c3a195450386910d1a1824621871b0502157c197c0950536268a17ec00d05fa0ca63468d4085fb1cbc36e800d05fa1c6433586fc85fb1cbc29e855b0aae157c4138deb0c5a105c412847702e604b42f48843103d05ce2328500801b1cbc2858531104a093430e8173104e003440c86dd068a0b7e0078812801b003458b881285271ba435885d8849b14ac12641479696051c1c382fd102d051e16f88310526013c0a38819069200f431786dd0d7e1c7438d853d0c8a195456283e7104e15846f584171316209217ec2df1062051c40c8349007a0cbc55142df86520b7c1a0881685bf1afc027859b059634ec32285d104160c1a149c6bf009e0e6c16f86e9102e0a4c41882fd01860e6e149883106530e1c1be881705fb0cd440c42df8e3626343228299104d0a4e02787030f921b740a3881905be15f441283ff0526209c409898d070e0cbc40b42df8dba013c305862f0c3a18b401e8deb088e14ac615881285330f9c56242938d62264a0a3c6dd009e1afc1be89990526254c32281471bd615845af882714560f9c562882a828f18b420b800d1026340441281470dba36ac3568a9b1055051e4cc8293009e14f42ad85570abe209c6f5876708ca051c41586290cfa0f8414c414787ce0df42cd82990926086c0a342998c8a3282126c5331bd5080e101803c841309345f24143869236dc01e834d10620a6409e83290e060e64371834510260b140a180710a5a2e8c47e862f0e6d050e1948345102637b41a68831007a0a641a284f1102504f64e48143174204f4316882e827b0ca4298813d0df9055e3978c22828720bc15b8328827b1cbc417411b8c5600f2050c6af14961b8c35783770e520bf43cd8b4d1ca21a744f0852d0141022e0ab83210129019635b82dd04120b7a015c68d0d1e1a4c38c871d04ba191401585e910be020c0458813023604f43598865003621641be885500ca3784433413d9026046c43886930d1a21ac2cd8ca110ce133c07d813d069a216209ec37d0742215208dc31d1a9e0df442c408b8d1e09742f4885f0d1a1c64322802b01061794349868d10d61ae42cd8ca110ce1354262402b8d1e0974357802b0d1e09743788a5f0d5e2194346871d0e32191434987a7056226642f4885f010621542cd87030fa20ffc43385d11af6019426284cf0416076c6a78237027a204a032c083099e03ec1d0402b90b22ecc43287250056219c032834901032ee401e406580ca0fdc04187250dba006c40982890a1612544c4868908ea1af438e84cf06ae03ec08d82f310a9019639286dd0de20f2452f8c1b0df100ae432802b0e4a1b74381885b0fa211dc1ff8e7f07ce21ac29f8547161e32242858d49156e2cd401380b5078a180c1e98ac919421afc13988550f260ed4080402b8e4a) (ReplayFast.packedGroup 6 0x1cc425c80c282ab1214250407585a60c9419383f902b2055404a828303a601d40f544ef980e15f2272c6b708e608640d3c0f101d603cc0d38dec884b120c21240ed81da017c0a7429788ca0a5a270c6b11ca100a6105826b11be0d5c01444118c3210443db44dd871619c41d344cd81de277c65284af033a10fc0f544c78d2a2e1a25ec1650d621be435182d6897701f41a988728493165c2c9855509cd00de4f1835312b600bc3c38345069e0ce446382490716059413488ad129e1be43578439126212ec01b85e90a56240c6b383c908aa28441b4403786a6256c0178345118e0d3c1c5816504d20ce445687870df210e435784bb006e14da25dc4190cd22d4a01bc35312b60ce44568345118e00bc3c3834f02ca1be4357804311221a4c34a8269024e2cf427b83570ef22d1c2f4893d01f600da25cc6c70376236a20bc7031aca105c24d44b1903e006c47a40b7816e1d9224dc015093512ae35686330a66281a24bc52b1759080e23d80cf092d0476101811d0b8d129e43b8883003620521f9c3f312511286350825900e20e4224dc0130016124e0d3881c891703c46f643d38b360f4a1f9c3f3117d10f621e8441095100f64e1803c85270a4c01e425584aa369a23ec7b5007911ce278803c852f0a5c01e446f932e00f2235cd7900790816102803c854b0a9401e446393a600f20ccc1990079118631d803c88bb129c01e445997d200f212cc259007901c6038803c83a7074c01e4457941e00f210cc21900790dd612a837488ab16a401e4445925600f2028c051007910e66c1803c886f2a6401e440f84aa26da206cd950079026604c803c8807176401e4401982600f21b4ce070079043e087803c86572c7c01e430d8f5200f2181cb2500790c065b4803c85d32b8c01e42d7997200f213fc25504fd0a8e62d803c8543315401e429f98f600f214ac8d900790a0e595803c84db2e2c01e42699b1200f2133c9c7007901ce039803c84cb0a5401e407b84aa01ea122c2450079093e311803c84970954320424384aa18fa120c243007908b614f803c84130954127420184ce00f20fbc269007901de03b803c80eb01d401e41f58c6e00f20f8c265007907ae136803c833f187c01e41718c6200f20b2c62f0079047631a803c81b707dc01e40c583d600f2060c1f100790296100803c81430a8c01e409183ea00f2045c3711abe02b43af406780ce0b5c51840678a322d14518404d8d7a1df201bc4eb0fbd00a63718324802f23942068017005220bc01b895700ce022c46185eb111a0c5c048892d01ae149c1a9886f190e0b1409f876b023a013456b8ab3027a252c4ac89b917d9024601b895704961b02033c067081a00dc4ab835310de31ec1864067806e255c014882f06a621bc29081a1002e103435a86b7129624b400d80d7118617ac44683171d2628c201bc029105e005c206808b118617ac4468317006e0684048886f01aa27c4098801f00ce1abc496851b1ce1019e048886f081a005c04588c30bd600a4417888d062e00dc06a834f007a27144f881db1c0e35b4371831f11ca2014181892d00ce24dc37f4091806e103400b808b118617ac44686e300520b143588cb914762eac0508c05018a02f406089390e860e4c2e24037881a022c46186e3002e2fe4052893907260c0401b82c50d6230ac2e282e8806f103404588c317f2029449c8301005220bc00b85eb111a1fe449680d7062e21bc01b89f102560d3c0ed80fb007a27142ee8e0712960ba437e860b0f4602442aa851311fd00de014882f081a005c04588c30ff224b406b8165093a17744a583c9006d0296014882f081a005c04588c30bd622343fc892d01ae0c5c082847702e204aa045c029088a20ba01bc03711fd00a6045886f0806255c01482a0806f005c1b24029811621bc2018957081a0b1406d8e39125a149c014813d006d00a6206808b10de029420180290ad50296440825705561b1a014c40d011621bc2018957073200a2045c683068a230c00b840d014a06a44968bf901c617741b2822d129500de5b5895880530c7c141808b0619005e01b882f002e255c014840310dd00a600b8957006e20bc1a280a5125a0d3c01440a591861034021888d0352103c49c83690dc60c7c03386af04121bfa014c345138a00f400b8957006e20bc20688c303522fe4021888d0dc6038c28d89f1137a125c0ed83c30052067c47f8a9d1296305c3568d6104ca0904052419f83b60d144e28037105e20141fb80690bce08dc4a5820b03be31f200bc6c10de200dc417840d058a0d5401e81f517fe2fa463d808b05b61a3c0cf80e700e2005a150c34d1185022e20682c503ea2fa463d82db0d221a3c0738017048601c450a832b0542022a06dc40d058a182c1cc8ab3161a00f44e289c317d2285400b4037806e255c36080db1186006c21b40db881a0b1421c8401129600dc4ab812711ca10ac53582db01b61a3434786930d6e0324446892d0a4e2adc49c8497093a1a241e8836d064e02fc3aa899f080910e6200803712ae049c206831b063a0c5c43788c3111a036c215c1f5061b0d5401e40db86e20b1453582db061a1a3434786930d6e03dc3af8d5314ee00cc06d8d068803100401b8734880316cc206439b942a00f2050c959081a1b8c4618bf308aa304c050436d86ae08f43634037881a)) (q (ReplayFast.packedGroup 6 0x7fe00b800d1c6d07be395803683c3156c01b41d186a621aa0d9c4270df10136365873108da06ec1d581b306ae164c387850b0c8a2dac305804c837b1b141658371010a323c18482a914f2243413f81d10f86029426e82a481370ab4398809a831308b4131415b884e2b444ab4113801a2402040c267045a2a04131407d8aaa07fc284405187f21894028404d88da0ac433e400d82260134370872f0a5602040de85e902b6139c00681890d8e1bf437d84c70a0619cc2c6400d837a17a4089815b09ce0204006872f010a11b40dd807c8313056c0de800d006e17a402686e10e5e14ac0408c2b04d226cc276825f03c1056e0ad86730311056e39785e9009a14ac0de81130492065424486e10aaa14240688c2b009e020c1408d4f03de056a140cc2b04f604ac07d84050d1a1bea13dc0d701aa2192089c08103720204026852b0e5e1bf41d787670cee044a0f7c159010106a60d488a483c3216c3e8886b03ae215c433885f0dae11dc1e4849901c2033c15f83cf079a26ac3078760837b013437082b683131cbc026852b0df90206397804d0a5606240408349069e2162057c591015e06f20adc6c5099e307c08f815a83131cbc026852b02e71b84615404d8bca01320b5c7dd115e166c4fc85b903c61faa026c5e9001a00dc026872f02d610c44a3881a82d7003401b872f0832187436f835b025e05ac15e88b302e6003c42c417387921cbc07186fd0a1612720b5c8b9003a391a09ec3eb09b2203a097c8bf057a24a2026c04d055a1cbc30e86fd075e18942c386568213167430785ba81bb0374333404d809a141439782ad009a026c068872f0bd21cec37e85e50a1614c40978de70153035c54a409b83720eba026c04f0c5a002c009804d176a05943058a5d03b607845d786b105ba0b6c35182ff01ed01360dc872f0cea0eba006c13d0dba1cbc006804d09de02a429984ab08ca2bcc2d1809b09f204242ad8645025a0fac2f483f306be166c381816b0fba22e41ff88ba82d7328420441098cb609ec33e40a9850202a40848bac82af17a439d41098e5e0d145d783490979026e026800d0dba1cbc04d40a9809a003436e872f0aae14ac04dc591015e0bbc287404d801a0a0436e872f0c5a026c24b8bad0aae013204dc04f0136059431686270c160034140810903c217a405480150016004c39d8643154a1fca054c6dd0e5e155c0b581d7154a02a2084c04f0c16297404dc62d0c4e003414086dd0e5e379c2ab852b009b1644057832905d500360068557009a05941a48c20809b00342bb872f0df9003614086dd0e5e0974006846508da11a42bf8c230136013426c80a902120ca438c86450cda196c28780950d2606242848dc30532379a084c6dd0e3a1c7c346866d140d026e35f8384809b1cbc36e800d0afe162c0848645009a026a084c72f0dba00342bf8c2304ba11a404184650502042445f8bad1166166c650880d1175042636e872f04ba003423480830afe1194140849b101a003439786dd0afe162c04dc1090ce613ba006c2810dba1cbc00681ef0e3a1c7c34d86450cb605cc0ab80950136160c1f5817f15e6142424d409b8dba1cbc12e82810b26026c29985070936138c0548ca10bca166c6f341578dba0034397871d0e3e05cc14081570b26026c299800b09360d141578721175e01ec25e41578dba0034397871d0e3e1a342c1815682e71a343978281092e055e3358a06801b1b743978281065e0a4c24b8593032a06dc00682f51171003600686dd0e5e09740ab88bf0b3622bc04b8357091e035c1e98387094e0c5c0958131020a05cc45d864509ae174445982ed00ab015444d43d3891e1b74397825d0502125c042897711260ce442c86b1140e308458c84d70912020c4908d1c85270cbc04386dd0e5e097414084170036034427184d9036e02a42c9809b0a66141c14989770d7e0f4c2f28de68527004c00a86dd068a2ebc162829304122f9220bc32f05021cbc20b84df036e04bc2c9441785021cbc2808417025e1bf2197c6dd0e5e1f0427f82f5065d13fe3e0828109fe1434295853306662e72286c6dd0e5e13fc2c982eb0f9e1c5c33e85018692059227fc7cb0f820d5c36e872f04ba0a0444988770572055c45f84970b260bac3e786bd0e2e19f445d860b11e603442718aa51165125e29585331759055e14086dd0e5e055c255849685031b7439786550c3a0a04468435f896222ca197c33111710a0630e86550e5e157c280855f0c3a1b74397857908da143c04a86910d1a37f20b9c72f0dba01342f488f706be155c2af872f0dba01341408dc30c5a05ca140c72f0dba157c30e84ff0a1e1a4434686090e360a0419744ff8c3a1cbc2af85790a010d7e39786dd009a097438c868d06be13fc283435f8dba308c1af850e8a0f14ac2998dc289ff1b74397861d11a113e6397862d0a6619f42d18af304f61c9a261c14f028a130c66743e387c621c227ac725002d08fe22f823e843b08744d5415382a600da279c22d075d01f62cb8d81004500de03e8036897717a400b407d802e12ec4ad807d10e600bc1a288c703522a2a278c04f002d05262f2801681cb0fac0a7814900c6039201bc833006e005a25cc831127639dc455448586ae0ddc36383a311c615ac07d848485471cc431282a28943132426784d31211121626f8df082b3) (ReplayFast.packedGroup 6 0x251421082c905c21aac11a8041016204920a2c08901da0a6c1568731039617a400385ff0bf6067c220824f00f6108416381ed03b208543398231029a1894058802303220252076c4410846186c2f4819f01da001c1ef800d028a14ec176c0f10d6e21b40ce8ae081db022404d80ec824b0bd4177809480db01b40cc40ed801a0f8c03b8af6800f17a4211804f011211040068083024a0a6c00380ed028b137c29d40ed81da0a6a003c29b00be001c2bd85830a7603bc6b984b51aa230340a44125809e19d433885fd08460224220860b0a160034092857b037214ec0e586b701e607ec170869d028a00da092c00901120eb417681c9062a017c0928237031a200218ac00901120724305850b001a072c0fd8b75012a051417a42ed8112182c285800d011e0bbc1428125028b2dac4188317111d0496003805f046e00e40a7814509b2049214dc17306c62062076c0ed026506c629481b108950a2e5e681b1862a2eb2044c28b001a02244b681b10882182c28582ed01ca13ec335829a85db00340d8860b0bfa17e414d412f83de04ba14dc29b16d604ba14dcb6b03dd0a2e0068441011225b427b80e5033e013c0d885e909ee14f4305850b05162dac0f0428b888203941a5840f116622ec1658b671cbe0ac20d8c7a11189045e2f2824a81cb126c5d6408981ca02240308441001a14a41f28077118a21645d68351033d0396044811700c2142c0cc805d00c2182c006806d05da0392044c0610882182c285800d0aee160426f84e30332013c04481b100db01b410dcb6b118906c630582890bca19ac01b8aa503270a941498de6825f0a2401b4117809e17a40448193022e160426f80610332013c30585e50cd60c84552812e826701dc73441178326045c09983eb012a11b433880228267045c09980fb009e01742f4808907ce01840d88529161e06620d8c21b022e0a6c0308441001a14ec1f2866b00ee0a2c2ff8bac8327045c027805d0bd202241f3853d0aee104c099c1331b89039655b80c901c9045e08b81b1088200341ce857709be0e5c0c9439d822e0c140d8823119dd0e5e27e853a872b0a2415f832c84cf17a42f2824b065612cc133438f929a063e1a088a4826b063c09a4373884a0dcc1f7438d8d5e327a1c1c6af176214d42968c1507061be2037c6150a3e01bc1e38434871300342034387900e0e16461800d11890e0645d88b30d9233521bfc48309a20a440f082810fbd0df6158832886f7120c21e878486ef132c1b9c18f065d0dbe17f803686bf0d4c42c42998c8a0a64096435b8e061cda1a3c7030ad50cc6381839680831c0c020432f8e06159a01bc719006d0cb638e803686531c6c01b43218e3e00da18cc55f006d0c2e325803686130fd401b42ff8cbe00da17ac381006d0bbe1bf803685db0e3401b42eb871e00da167c561006d0b361bb8036857f0df401b42bd8cb600da15bc655006d04b6096803685630e1c01b42af8e5a00da154c725006d0a9e1ce8036854b1b9c01b42938dca00da148c6bd006d0a2635f8036850f1ba401b428189a61b62109c16f042500a61738028840f1adc103426f8b3609ba13fc41908f909e61d989188477168411d4275876e0dca131c6e3054d097623c82ce826f0dc409b424f890e247a102c6af0801052603b8148831302440c442018d5e0dea08ec6ad023901c6168807080b31ab402c41ff8f9e1182023c52b008d056e2d8815a82ab0b140aa41f58d6e09e2065c0f30195074e1c984da83831b141544173863a05ca019c2bd0065066601988b882f71a8c0324173862e21da0a4c85906260e8208fc68d0d3a0b8207cc01b0066049c07c820482171b1408f855d099103e60fa824f0935036e357853508d502b61618c8f015a0c22023cbf902e50116022804715d21f52015c345069200cc00d8e4d021600dc4c5853d069a21c41b7802b002d01ce04281d300e6036c0f5402b8e4a00ac201407786320a2203ac4f5006d018e23180168067052400b803300ea00dc1a5892f0e4a0d0c0eb4033925205ec41284f10732005c03a803703320974050859b006603142f488f518321ba412082d100c6249435e8077010e0c841c4865b01f1018e16886e90b363514650820b0c8a08dc0ec80630d321f0407cc32d04e901de03a80370dd2031405086bd00ee19142e8820b046e018c33780950f8237da03bc24100ea00dc07c806300ed03e605080c50012070407c801d0ce20ccc1cd889e838301d401b86bd01420ccc44f86e900ee07040ff87188383130c2b080a708de080203bc6bd012a158c13a4033802e02843f9805f01b608dc2f485d7041609ac0e488f5010e023c14382851a8a249435e830b11de11bc100803300ee070446a84c30dca1c8a12ec0a10b36017412e87f300be036c11b85e904162b2447a425d8d7e03141668217155234fc0e941ff8e4a38da0ccc345007a21920bdc92900ea00dc3f8831d069a24bc36e8017001a1c940b281ab03ae0cc40cc868d11161bf404b850b0ae214f4468871d04ba19141ab83870b3617441cf8883041e05ec148407580ea0d1c1cc80750de21c0c0eb873d03fd01d6497824900ea05240854075925e0ccc44f86e30e060e64093834510ca075c4d0873706920284087809108e605945e286ff03d607c4186844300f20fe41fe8085072a01d2124c00d002d)))) (q (q (q (ReplayFast.packedGroup 6 0xb4c3f0831d05662b2c43383990036066435186950d4e006400983dd017a08bc02c835b1ca102f61cc801b033214b41a480f880330d1404782d30fc2006418e82b31596219c17980fb10b60e6400d81990d461a9c1bf80bd0a1614d42968e7d00160d2444d8309048a05f430440bd8d2a39441548c6c811f0d1416382d100f500ee25c88ab06b22312016c92f019a21c401682ad12ad00b649783a501be00b407483f1036a21340d782d1048e0c8c13b86ed02b900b61d283a705aa0324418808f005a029c01d80f5002202f405f80bb13fe0c8c1438cfb0dd6223c1048311068e05c432981ea80770214004803b00722dd40478831032a032418d812b01f6040444781230ebe27fc34682890d8a29cc1a384a90bd213a2080c2e703920582016c3a5011e025439f817f0646040401c802d046e09ac0b04101874a023c04a817f13c21cfc4478181030a0e9c16a80f5090e02fc1438001068e128449d408f810e023c0df40df844e0e9a066c6b713b2394a034c069120201844478ad3067203341a780df01c622ac116892f08ba04040b180c900c2223c404800119ea144449d845b04e213541de8483078612342578439012901a6030888f15a60324034822106720d3c455845d0bd20d1a080c09b037212141d240db887e12ba03bc6c500c220c41b882cb139e1d7c6a982ab01f6255c331814c8027008c2b980230066004c1a2886b18da217c00680770fa2216c0d28511069201ec00683990dc600fc06d850b0a5a27a42b885750862116c2f68455175222142cd8ceb073d0276268837a80971abc04e401380460e641c480330046004c0a1834510d6012c03dc33310ad012e1a2885b03560fdc24783990dc6012c1a480db007e142c296857506e610c4288859b0bda10b42dc826f00bb10a413c404b868a06ac1cc88670e92142c1a4803f8d5e114c025809c802700cc011807b0202004c4338001007d004e25a805d0066040442a83610d5e120c65284b507320694371831f00ee0d2406d8407073e059414688fd0a5a01c421883fd06d203a40ed8c830786004a080c3990d5e0d0c231840680f7049c0ba4023806601ec01140cf840e1bfa05ac4cd1a61027637180db1c1a0e340be843080831adc0208472812706ac1cf8349013901ee35b89d9131e069c6c983fc809705941ad4013802600cc1cc804b136a24d4452811502220a0c0ea832f1b0e0a02025c1d308aa2282020c301034d009e26980930539008e01986b719e200564ec81a6800f17a4006801500820c0c0118006802b001c305850b001a14a403d80150e62086a00ac041002a001c294807b09ee00344628027037205b2020c0070c160982013c0070c16142c5b58529000e182c285800d033e046c011c349118a008c05a40158a52001c305850b001a17a400a804116d6008c0cf8871069e046a00acb6b125d001e2f481ef0882001c30d866b004e39d400a8013077e03fc6e180cf009503fe009840b03c20a4426284cf09b20c840c680e5057e0482067c0070c361104013873b001a309c07f866b023607bc23b884306960cfc29e8bad028a3132013c0ff0cd6001c08d81ef0a16003427684f709f6054c097819106aa20244748901111e24ec55b8477166a0f9c01380cf10860f143018b0f194205e41da8101027503fe003800d01fe056c294892e81ff001c1aa811a816b0d3c43840078cd611040d88193028224a447d800d0a16182c0cf88dd0ffa07bc003860b0a16064449a8ab708ee2cd401383c5009e39fc1f3853d097e02d4190812f06ae22241da82f1041a25e407f86f2836300340a0844112de00340a081b103de11040ec866b032223dc47a850b156e032423b860b033e1cec27b8153006e04bc1a9859b14ba1a3443e885f03b61b44575889883b30a94149873a83630034285860b0282067c0f781d9079206c20ecc60b0a16314c0d8c35303ad067e480894d125e0f24629419183c20a4401b41418a5211040a0819f06060d341a08bad02b22e720a0c00d02820d544a64145859a0c820a0c00d0882092c2f683550c16003440488e91202013c041859b027224ec6a283e7194229740e282730ca2078c3dd877f12f2084423f89d082730784148833a82670a241be41178cd600da076c2c31605008e305850b16d6003439882d50046075c2948303016305644ea40238bca013c305850b001a2dac011894c811320c44a6890101ae310203dc0330692046a036c52909be03c435b800b002a004c1df83e08083051c00d821a80472a9448040078cd6022400381cb001a026c0994007800e022400680230e6201b40f74023801a110400380410046045c17e4023801a11040038089004601b419084f7051501b6220860b0a1606c403640238cea00342208007009e0224305850b0bca008c1258285039206c400a806d09ee13ec01b868d08ad008e03d8041000e0224220860b0a16003433985e50496024411b81b100da0a2c27b84fb004600dc0a0811e80f7010400380890882182c285800d0af606e41f586750bd217941258091036201b429d832109f60a1401b82370d3a1a3466e4041800e0224220800d05361cc402086250bca099c125828505d10106006811705bd001e02780890882003421185fd033e17ec00380ed03960a6c156807b0a761adc0a285830afe04e426884a5093e) (ReplayFast.packedGroup 6 0x10601d81250616040201dc249008201ac1a2803b015a21c400ac015111d00ee035834900d601b40568041097600ea011c2e7004601ea01dc127068a21c418e8901002e07bc057893b011e00ea00ac6b7002a28fa036c06b00da2722065c353106101b6065804109be1adc078886d1bf212b40a7806d07d616242bd829305fe267401b40cb80d615cc056c34d00d5023e272802304a10106124804080e701cc3f0404180820d24035404180d6066400d8009008201fc00b80ad012217a4258852701c10106004806b011e0d3407284d903c2005c2f480dd01960af4096809501060102065c1b7134902b600d8e0a811f06641a6893b002e17a4068890080d70924035406585860192035c06b06aa2312035c385005e0d7c35b8091011e02b414d80cb03fa08a407a80eb02f604e4268810b01da20fc1e0806b086d02b635b84df01e222d41f2811f10da0b846fc84ad0d4635cc0a7806d03c204f42c4836e811f0d7c048802f001202b440c88c303de02bc07a8877011e2c5207ac0cb03fa0a2462b80eb107d023e45d8299020a03d415c808f159503d61fb809111260a1c12c8d85107e0c041ab8380815b1adc26f80f107ca2b8445a82e110da07346fc806d094635cc46185890159023e1ab832119b2013a017c8c300120664017808f0122149c073c5e9116603861e4828e811f1f7442c808f118617a445983ff009d00be0cc800911862c5429383c9005e206406b849c805f149c1e48b35115e1f7409383a1005e125424e81cf04061834308868901c212440f48763038a0432072c1ef002d00be1e48c530892148c017406d8a5e01b206ec0ad09b2078414881910d420a94264830301fe046414b40d187922a5c0b38b34815f07841bf848309a2199405680e5054a14a409a80ae815b0a4c15b819080ff0344418402f879231042df85b9188e00942cf807f0e8a1dd40f34011850e04ca004c011129a00240e84011801221ac0178011117e0024056802b0de2004c4c286af071a06ca017c02f12950046008873312950306021825e80230024008886b069e305a05dc2cd0651004600886af0175004605680110846106429b86fc8177004436f86f8802302ec49480111bce14d437e40bb8022379c004886b129602ec415831b069e0374134838b03b6110c0f540bb801221ac19c844f1149004605d8010817b1b846ae40bb81762224056800910d623743fe838d1252111c19c81a910550046004886b0dc21bf437c84f70d1a0cb4166801081771b84004886b0dfa13f453b801186722292004c009129a0044056c00d1295022e37184e106ea383201cc76712e100464a580110012253416a8a5f11ba1ff44e682dd019203d407380eb017620ac494851b156e24d41ea88890d8a2ae2008c009129a02f445f873305aa297c46e87fd0d460b0c16482c70df230ac44487c3084e14b4494801100020f54431882a802300244a680bd117e1ccc3518c2b05aa297c37c842709ee1a7408b4009929602f445f8009105600440ac88a5067e0bf2008c0bd117e0ab40088009105614841aa8459007a1f0c5b583410c160e6c4524011801220ac05e88bf055e23e40c74009817a22fc04580ad0856004408d89290a320024444808b0de20d1c16d80c9017a22fc5e182c306aa0d0455b88a5126a10e40de87f68023022c05e8111117d002601c81ed00720024008812705b6046c07b403981820c5c46e87fd00720b6c08d80c9135e24a201cc0c102420c5c46e87fd019200e46b6811c82430d541954111855e252a060c0bd117e022c056c7311295022e1aa80bd117e022c05682cd031d02b605e88bf074e0ea41328803068222941628287064d029615f82890159022e05e88bf014a2224045818e814b044446e87fd0002048405280c1023b1f0c4c7811c824323743fe811b023b0f544944111817a22fc4ae86f10221046e4c786b705b60b7407982c70f85044605e88bf02021b1c1c7410183762c22045c3711a32022c1d48697066d03e612a8536817b0d2405e40f583f607b43e140df8d6e0a7a011c35706c2008a05ec34d129a004c4a580a1855212f2047c149109101d642f83e7158a208201ac1f703e200d403c406f82de0de202cc2bf05120ca2020c4d90632392a011c2870081006622d806e80170d241cc801b0332006409382c70592124c16286a700160f7408e8a2c8017049c00c82c70592124c02c8399003606643518695011e14d42968023001605f403a86f8811f00641628a2c80f7396c4554059814201ec00c82c70732006c0cc81a7024e0b242498da3017a0064161831d0732006c0cc8127058e0b2424986a90d2a248c02c82c5034e368c47383db00f6028406f88a7087e0f0c16284b7011d037e1cc859509a20cd401d888e817b0cd44a640a180b20e6400d8199024e006416382c90926069c6d1802300e901ee02c8019058e0e6400d8199034e049c16484931b460b1403d80a100460aa445540a18696028203dc019058a22a202cc019058a0164476807b066a028600c82c50732006c0cc8127058e0b2424981a71b46229447383db087e229c1e188a9011f02840f5860b128501ee02c8019058a12da02cc6950d461bea00cc34500f60e642038345059621546a386a30d3a1a5400681ab00320d5c1b082a9065a0ca429e87f50ae100663788345011e)) (q (ReplayFast.packedGroup 6 0x6e6dd827d10c6263c245839100360eec16d8001095e135465d4039801620c403080f1111e21b4000893b03ea13542578df90876052c29c811509ee30342f480831aa100ae0058013001e00a44d08a37028d00a60278029001200dc18b81a10a36035c55b8a9b024e123c5e5857108ea14f42f4887d09d6020c1ec88f680530d54015800f001200a4418824d02521ac4399804f0df21a744a84029801e002401c88630d6236ec4e587890762108420f84150052055a01cc80911d200a45f7403781ae06846ac402b8016123c0198009115e1f740148b1480231ac40048a5d03f21ac4004801106d627e2011c3af074e022c0c18331010e06fa007c00f069e21bc0068038802b026c00b400f86aa0d3c0058009002621c442c800f002a072c021802a801f00241a7800b002621644378871009e1ccc0118a5d001e182c43286af1c1a00ae19e8b588047002c004834f002621644378871002a204c39981e3006e068428d80d71ce100561a7800b024e004c19e8106801f00240278d7b1765002e00780150016008c00b401b80362aec71c4023855e00aa00ac04110de002c15780150076010401180090bd2217c1a08cc510ae14f414382cd065a0c84148806a80830d4c00a402f81d203bc3f04023802a008c1a9881280470054004800b001e005c157845d06822d6200ac00f002a008c005802f0057024411682e9075e0b3409281ff014e02ac0c485ff0101008e00780a1002d005600a802310e2003c005825f059a00bc1744023801e002c55a89850d5e0e3416040158076002400a892f10e2038c4de83c90ee10056020800f0016261455a801510ca340411682251106005c0b282690df21a544f8825f03b60b3419281eb167a110c14a40158016089401d800f0016002427881cb0a36261455a859b009230c410180151026215413d81a10f6604c46a68bcb027e26f45f0886700421a24011829100561d1c194820d16e1005628d81cb040630c42cd8049130a2ad46808e23159e2a7400a833903be1d1c5ac878f002e0fa42228ac50c8a02ea020c00f00162ad427982e9036a0492017c2af12ad00ae1ab823d0249007e26a819d1bf20ef40a7867b018e213200dc0611105003e278800f0036002c00b82af06aa0cf445582cd04ad003e005801b0012005c55a8985001e02943058dbb055a0ebc1d3812505de02ac0e489be8037014c00b803b0016007c1a78813130a2ad4156802b1a9e0afc02c8395075a0adc01788650d5e08040918baf09ee0b3c2f4801a805f007c004803b069e204c6a68bb28057002c004803b003e0d3c15688130342261455a802b05120afc02c8395075a191415b81850466010418282cf01f62ebc095820104f500ae01d801f00160d3c40981a1156a00ac305833d10ae0b3413183830dfa054413d850b04b605a2015c0090076002c00f834f10aa204c0d0885b0fa22ad452e81dd03c60e0c0eb827b0a3635346c7820317c204c409f87470045007e00b800b00c2002400f802f0976020c01d82af11f20ab40158355101223a444788ab00520ae400e89a101e2251402e893b00b6183c1f3859b06ba2b24562822b041e395202dc00906aa202447480291342016a02ec03b052213540fa8b1b059e0bb421d853880b700242cd8a5d03b622d42dc887b0786017c176823709aa082c6a2893a80570d54480401f805e002c55a801f00560e9c41483a8805f00bc029c34f00730d54438402f80162ad400484bb0076005c017834f0fa2216c014803787062192017c34f10bd00ae17a80390249007e005803b156a2614358800f185636ec2208863011e263c21082428017007c0058355118a005c00f8985055200ac05681988057007c25d88b3115e1f74005803b001200a628d821c80471d6c3d6805b0aa6027c2b7401f8692002a008c59b14ba16e40ed83c31b39002e01d800b130a004400b80a1055200ac1028bc08023002c01d8009002e2fcc0508859003e2064424802310ee0a2412f866305960ac400880fb0c8a08cc187402380760024005801f10322fcc00b8165009e028442c8849138a26140d080d504be1be40988ad30d2a014c0ed8029046d007e00b816517e6261400f887707420a2425a802303321abc01b4023809e1f741ff8b14803f2fcc00b8165014221644e2898505ce007c0cc86af040a02f437b853517c60adc2f4867d08e202144bb832906420a442b2401f81c63a044de401b89d231ca00ac3d103ca26d2005c03b0012007c02e8345003606640178871002a0d1443881270f421adc04888090356002c011833311560e7c14384e502aa2bac03680c919d6066c049405d803e00bc02e8831066622ac1a288710122319a02ec02f003e00ec00481990056024400b85e90b6e2402017c34d003f00ec00488c5015e00bc73486b7003e02640b9401f8d6e02444e2848f115e14840d08341198a065c4dc889304b23614575883f019208641cd81310c16037403d801f00b903760d6845f07f6094a061c9451a1a0b8a057c819015e06640518e68815f231428c80171cd2024407340ad8d5e1be41c68c20811f36ac37c80f90df500de37b8be3056e0ca401b82eb05f5017620e857513720174666407b883a330c2df85bb0a3a167448882e480db16642cd82a70d5501061838d39060900ee020803b0186005a035c29910cd) (ReplayFast.packedGroup 6 0x9443840198006003c00c81cb003e209418b8882803f263c35b844d08ae0b7416d848b01e60c5c55d4019800e148400586cb0012000c00780190fe22094441886503422dac2ba860d0c223314288823f119e027c668832a8033001c290800b001213c45b5860d0c22003c00f80230032204a011c0090016166c00380490a421b2c0d08575130e144411f821f0ef619743c68007034200242cd8003001e002c63c88cf05ca174c04f85bd038a04c406981e6803f006442a401d920a0e8200ac0b9016e04aa006c023000d000e2478003000f0054003800d125e00741a98864803b0054003802b003a1cc4496400d800e0054006892c802b0054293801f0056002c0078b6b0c16005c3988036802b003c015801f0012005403f80d700662a5425d890117f2011c36d8036806712ec0194037812208b417481ff075d00ce285801500fe035c015800f003e00240198bbb002e09240ed873101120ba430581ff05bd00ce4808bf90345007e00a801f002e17a4293800906a6204c054885e803f12ec00a807f01ae00240198a95003d00ce00a807f01ae00ac0058009001e145429280170066007c006838b0e620c6c1e4880911d202245dd833901a212644b6860b03b607940ef81f108ce1a0423d888f114625e4028813f14b61ebc1ab8bf70e2900ce1248870802b00540154031845a09b41ab86c70446237a015c00b000e00cc015838710b100ae003800b00660e140038199001600cc00780090a4e024407089e480531adc41184570915007e08988fe8033024435b832b14d627641a08c98800f005c2f48007069a005c0278009001600a4459802b10ee1f7400f84df000e1b2c2cd8083006222ec1f38d450b9e0834323803710b2093c35b80f1003235ca01bc2b502ed00c6014801f09be001c1af86b708a207d417680191aa215ec251401f802e17a40148007002e00ac14d801f009e002c0a380090b360d34018401f801a013c24184d10016051c007808300721adc0488bdb003e1a5c12c8d85069a20fc038852900f900c645988bb10ee0f9c65081050061007e1a68877003e224a015c017000e00a4007800d0056037c1a9800d006d00ae007825f1afe00aa01cc353006f351c42c402b987a2162014c0170136005c2f48007002e003c01480371026003c01b802b12da353a015c96d001e00dc0158854806f1cc435b832b01220564150810108ae03cc07589ed0966108403c80808057002c42f804f010600ac433810507ce01d4018c4c10e163352015c00b0e62003c26881f310ae013436382a300a210e45ed869d0d2e0c92014c353000f005c0058013070a026c006800f004a25b42f4804f001200344388831111e002c48082b511d2166c003893b020a0f9c65088f30e161302003c2b500120c6c06c8731001e0e2c06a825f13e20db40ed82a300a210e40f8800701390096066832a8047005c007800303320e2c005802706a6219422c803d0fe614841a08b6b113e182c1cd4003801e009c28c800900060d4c0118a9501920cac6a688128047002c013800306a6146436580170012003c01185e910be1f9c464887d09d602440278bc301061a343498b6f0c1a1844037853d0a8a131447b40238976207c18b80368007008c013851900161b2c00b8009001e049c03083530bd200a41e48e1116de019c2da860d0c221f4442d885502de2cd454a849504ba057c012868904ea087c3b180030eba1e3c10981c51bfe0be471a83ec80530d4c007838b00161b2c42f8459007a1eac5b7860b06820e6c44c4023804e14640058017001200cc007835310b202440708022804f005c005800f004e24bc0cc816504d21114399804f0a1600842f4808309d600ac014892500021d24441819507ad00a6596802880571a4c64d402986ee1312010c38b0041009e0058033004e005c0078009138a00ac014803100723534418403980120f2400782690e66142c25e849d01ae204a014c00f001200a401088711c4a0caa015c00f138a005c015803117de00d60078733097a2eca018c00f0016231442c8147021e0a6c01b402b80522fbc010c165004100a65e488c4804f002454e8027001600cc00b802916ba0c6c01b4029962a01843ec4027802e002454e802708360c4c00582e7008a111c5ae402780460ce42f48901089e2262011c00b00662c52010c2690e66113c13f82e909e606d40c58034803f00c40f988ba803736ec441898f1b323a3c42e400f86aa005c007800b00260e1400680b0803303c44368df8801f005c1aa800e80230074399892e801f006c00780290022268400f800b024e0b543998dbb003228fc0eb82f7067a326200fc92f13aa03343614019855a1ccc0114011801e00a400580130332004403288768023002c00988c50052066400d800f1342000445d848300220e4c14e833d11260b14371808d0bb62f8c40580ce8023002c0d080090a22000445d83170fba22bc0cc859b003e00844598019067a224c16282e303b630b44fc8109002202cc3ce865d0a160aec10684810ae21a2c38482f08043120c2698027030e076c061401f801606840048511062e1f744578199019203ac079812b026220fc07e81c302d600843a385e911661e7402b860f0da608ec3cb401b801e00a44d0800b085e00ac00d883100720184078888f06ca21b4000801f1275))) (q (q (ReplayFast.packedGroup 4 0x19341e5401580220054357800f00c6097a00acb3901960d4c44780d5000e0684005812b01fa002415a80d906a6202416c81df0e9e000c2888a590ed225e44ab804f0b361a2c3d286d300350046001800f00220054432810f000600540cc800f10ca075c0038011001624bc1a3852107160cac04c868f16d6182c1a0830d113e03dc1b880be802b004400a8859001e006408788c4803700ac28f85b9085215d200cc00f0682037c4494015801e004400a8d7f004900560078011002a00a440940158022002400580070342003c6bf88710a420d045b5874916b204dc305886705960dc410b89cf038201ca008c003001e006400881cb0036007c18b8824802300643788003002a06644328011125900560058023028e00646e880090b3621640078091001621dc46189c50066059452e826f0b7207c411c85e911660f1c00a86d30e990056004859b000e068400585110002000c007865d0ea21ddc00a81e7038e071434585d10e0e0bc2019c00b000e1bc4007802b0bda17bc5f18c3b007e224a015c0070342002c288800f082210b421940238032008c13e881280470064001802b003613c401180070342003c357800b0656276416b829f01920acc64c813106ce015c02a402b8032009600b87330705008e01a80168033000c0078019125e) (ReplayFast.packedGroup 3 0x661c800700160024001800f00020d4c49d822d0906135419c80691156076c4408031068e21341d185e9081a10e401680da802300140088859001e028a008c0050016001c00780a310aa0004008802510e1004600780050146219c00b80070a42002c26a8483001e08b40048b6b0c160d045d98b5907ee004401783bd091a025421c80b48023090406281f0800b0044002800706a6009a002c011000e003c0058015000a33fc19c86af11260066231835b0095001600c831b06a6001441840198182002c0038353067222ac1b888310012198c0d08809001e01dc2f5826d026e24ec39f81bf0466151408180970c8e)) (q (ReplayFast.packedGroup 2 0x303c003885b056a2fac357846311c9001e00280010006234c00780de800b002c1a6801280030004006800480030014003800b00020b9c004801d1ba20026000806100090006008800106a623146eb86af000e003c00c800a80030044002800f00020c4c1a98009111d00060088005001e0004004c021002d) (q (ReplayFast.packedGroup 1 0x14000800f115e000c46980070012216c1dc83b700160d4c4748e6500862252004c8230d6e263c07984570761001e0028001001621e400188d3001e) (ReplayFast.packedGroup 0 0x170bca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  intro h14 h30 h44 h56 h58 h59 h60 h64 h84 h92 h94 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3929,(R u1 Z6 1),(R u1 Z6 1)⟩,Z907,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 Z2740 101)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4040,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1169 71),Z2086,(R u57 Z2924 57)⟩,⟨⟨Z499,Z4112,Z499,Z499⟩,Z1385,(R u101 Z2316 101),(R Z3210 u94 94)⟩,⟨(R u71 Z736 71),Z1589,Z2473,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3949,(R u1 Z39 1),(R u1 Z39 1)⟩,Z958,(R u101 Z1899 101),Z2784⟩,⟨⟨(R u7 Z343 7),Z4057,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1220 84),Z2150,(R u121 Z2940 121)⟩,⟨⟨Z540,Z4130,Z540,Z540⟩,Z1490,(R u14 Z2345 14),Z3262⟩,⟨(R u14 Z771 14),Z1641,(R u57 Z2499 57),Z3690⟩⟩,⟨⟨⟨Z88,Z4005,Z88,Z88⟩,Z1051,(R u101 Z1939 101),Z2804⟩,⟨⟨(R u65 Z422 65),Z4074,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1254 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨⟨Z587,Z4148,Z587,Z587⟩,(R u30 (R u14 Z1510 14) 30),Z2385,(R Z3316 u124 124)⟩,⟨(R Z808 u78 78),(R u101 (R u65 Z1704 65) 101),(R u116 Z2568 116),Z3825⟩⟩,⟨⟨⟨Z182,Z4023,Z182,Z182⟩,Z1109,(R Z2034 u56 56),Z2853⟩,⟨⟨(R u14 Z458 14),Z4093,(R u14 Z458 14),(R u14 Z458 14)⟩,(R Z1338 u92 92),Z2264,(R u121 Z3137 121)⟩,⟨(R u30 (R u14 Z655 14) 30),Z1560,Z2420,Z3382⟩,⟨Z882,Z1762,(R u116 (R u84 Z2680 84) 116),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3935,(R u65 Z22 65),(R u65 Z22 65)⟩,Z915,(R u116 Z1856 116),Z2748⟩,⟨⟨(R u71 Z322 71),Z4044,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1175 71),(R u121 Z2102 121),(R u57 Z2928 57)⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,(R Z1390 u92 92),Z2325,Z3227⟩,⟨(R u71 Z745 71),Z1594,Z2477,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3953,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z999 84),(R u37 Z1906 37),Z2791⟩,⟨⟨(R u71 Z364 71),(R Z4061 u56 56),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1224,Z2164,(R u121 Z2944 121)⟩,⟨⟨(R (R Z568 u44 44) u140 140),Z4134,(R (R Z568 u44 44) u140 140),(R (R Z568 u44 44) u140 140)⟩,(R Z1497 u94 94),Z2356,Z3294⟩,⟨Z776,(R (R Z1655 u92 92) u94 94),(R u121 Z2525 121),Z3706⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4010,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1062,(R u37 (R u7 Z1962 7) 37),Z2819⟩,⟨⟨Z440,Z4079,Z440,Z440⟩,(R u121 Z1271 121),Z2219,Z3105⟩,⟨⟨(R Z595 u92 92),Z4153,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u30 (R u14 Z1514 14) 30),Z2392,Z3320⟩,⟨(R u65 Z840 65),Z1726,Z2594,Z3895⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4027,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1126 u94 94),Z2054,Z2858⟩,⟨⟨Z470,Z4099,Z470,Z470⟩,Z1347,(R Z2274 u124 124),(R u121 Z3144 121)⟩,⟨(R (R u14 Z674 14) u142 142),Z1568,Z2434,Z3388⟩,⟨(R Z887 u20 20),Z1787,(R u116 (R u84 Z2692 84) 116),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z938 u20 20),(R u37 (R Z1888 u5 5) 37),Z2770⟩,⟨⟨(R u71 Z331 71),Z4049,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1205 u20 20) u56 56),Z2126,(R u121 Z2932 121)⟩,⟨⟨Z520,Z4120,Z520,Z520⟩,Z1397,(R u14 Z2333 14),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z751 71),Z1600,Z2484,Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3958,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u116 (R u84 Z1006 84) 116),(R u37 Z1911 37),Z2795⟩,⟨⟨Z386,Z4066,Z386,Z386⟩,Z1228,Z2168,(R u121 Z2979 121)⟩,⟨⟨(R (R Z572 u44 44) u140 140),Z4139,(R (R Z572 u44 44) u140 140),(R (R Z572 u44 44) u140 140)⟩,(R u30 Z1502 30),Z2367,Z3304⟩,⟨Z791,Z1659,Z2541,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4015,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1073 u69 69),(R u101 (R u71 Z1988 71) 101),(R Z2830 u56 56)⟩,⟨⟨Z450,Z4084,Z450,Z450⟩,(R u121 Z1279 121),Z2250,(R u57 Z3112 57)⟩,⟨⟨Z599,(R Z4158 u56 56),Z599,Z599⟩,(R u30 Z1518 30),Z2406,Z3324⟩,⟨(R u65 Z849 65),Z1732,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3903⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4032,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1139 7),Z2059,(R u116 Z2896 116)⟩,⟨⟨Z482,Z4103,Z482,Z482⟩,(R (R Z1363 u59 59) u155 155),(R u37 Z2281 37),Z3158⟩,⟨(R u7 Z714 7),Z1580,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3427⟩,⟨Z895,Z1813,(R u37 Z2708 37),Z3921⟩⟩⟩,⟨⟨⟨⟨Z35,Z3945,Z35,Z35⟩,(R u84 Z947 84),(R u101 Z1892 101),(R Z2777 u56 56)⟩,⟨⟨(R u7 Z335 7),Z4053,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1213 84),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨⟨Z526,(R Z4124 u56 56),Z526,Z526⟩,(R u60 Z1407 60),Z2341,Z3258⟩,⟨Z764,Z1606,Z2488,Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4001,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,(R u101 Z1934 101),Z2799⟩,⟨⟨(R u1 Z402 1),Z4070,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1248 57),Z2185,(R Z2998 u124 124)⟩,⟨⟨Z577,(R Z4143 u56 56),Z577,Z577⟩,(R u30 (R u14 Z1506 14) 30),(R Z2379 u78 78),(R Z3311 u124 124)⟩,⟨Z803,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4019,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u30 Z1094 30),Z2011,Z2837⟩,⟨⟨Z454,Z4088,Z454,Z454⟩,(R (R Z1312 u58 58) u154 154),Z2256,(R u57 Z3123 57)⟩,⟨⟨Z644,(R Z4164 u56 56),Z644,Z644⟩,Z1554,Z2412,Z3351⟩,⟨Z859,Z1752,Z2646,Z3907⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4036,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u71 Z1161 71),(R u57 Z2070 57),(R u116 Z2902 116)⟩,⟨⟨(R Z491 u78 78),Z4107,(R Z491 u78 78),(R Z491 u78 78)⟩,(R (R Z1367 u59 59) u155 155),(R u101 Z2307 101),(R Z3206 u94 94)⟩,⟨(R u7 Z723 7),Z1584,Z2463,Z3495⟩,⟨(R u84 Z903 84),Z1819,(R u101 Z2729 101),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3930,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z908,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z319 71),Z4041,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1171 71),(R u121 Z2093 121),(R u57 Z2925 57)⟩,⟨⟨Z500,Z4113,Z500,Z500⟩,Z1386,(R u101 Z2317 101),Z3211⟩,⟨(R u71 Z739 71),Z1590,Z2474,Z3506⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3950,(R u1 Z42 1),(R u1 Z42 1)⟩,Z961,(R u101 Z1901 101),Z2786⟩,⟨⟨(R u7 Z344 7),Z4058,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1221 84),Z2154,(R u121 Z2941 121)⟩,⟨⟨Z541,Z4131,Z541,Z541⟩,(R Z1494 u94 94),Z2346,Z3263⟩,⟨(R u14 Z773 14),Z1642,(R u57 Z2503 57),Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4007,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1054,(R u101 Z1940 101),Z2805⟩,⟨⟨(R u65 Z424 65),(R Z4075 u56 56),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1265 121),Z2203,(R u121 Z3040 121)⟩,⟨⟨Z590,(R Z4149 u56 56),Z590,Z590⟩,(R u30 Z1511 30),Z2386,Z3317⟩,⟨Z811,Z1712,(R u116 Z2570 116),Z3854⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4024,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1123 u94 94),Z2048,Z2855⟩,⟨⟨(R u14 Z459 14),Z4094,(R u14 Z459 14),(R u14 Z459 14)⟩,(R Z1339 u94 94),Z2267,(R u121 Z3138 121)⟩,⟨(R u30 (R u14 Z664 14) 30),Z1562,Z2427,Z3384⟩,⟨Z883,Z1763,(R u116 (R u84 Z2683 84) 116),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3936,(R u65 Z23 65),(R u65 Z23 65)⟩,Z917,(R u116 Z1861 116),Z2753⟩,⟨⟨(R u71 Z327 71),Z4045,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1177,(R u121 Z2106 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z514,Z4117,Z514,Z514⟩,(R Z1391 u92 92),Z2329,Z3231⟩,⟨(R u71 Z746 71),Z1595,Z2479,Z3632⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3954,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u116 (R u84 Z1000 84) 116),(R u37 Z1907 37),Z2792⟩,⟨⟨(R u71 Z365 71),Z4063,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1225 84),Z2165,(R u121 Z2945 121)⟩,⟨⟨(R (R Z569 u44 44) u140 140),Z4135,(R (R Z569 u44 44) u140 140),(R (R Z569 u44 44) u140 140)⟩,(R Z1498 u94 94),Z2358,Z3298⟩,⟨Z777,(R Z1656 u94 94),(R u121 Z2529 121),Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4011,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1064,(R u37 (R u7 Z1971 7) 37),Z2821⟩,⟨⟨Z444,Z4080,Z444,Z444⟩,(R u121 Z1274 121),Z2220,(R u57 Z3106 57)⟩,⟨⟨(R Z596 u92 92),(R Z4154 u56 56),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u30 Z1515 30),Z2394,Z3321⟩,⟨(R u65 Z843 65),Z1728,Z2606,Z3896⟩⟩,⟨⟨⟨Z189,Z4028,Z189,Z189⟩,(R Z1127 u94 94),Z2055,(R u116 Z2886 116)⟩,⟨⟨Z476,Z4100,Z476,Z476⟩,Z1353,(R Z2275 u124 124),(R u121 Z3149 121)⟩,⟨Z705,Z1569,Z2435,Z3390⟩,⟨(R u84 Z891 84),Z1788,(R (R u116 Z2694 116) u124 124),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3942,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z940 u20 20),(R u101 Z1889 101),Z2771⟩,⟨⟨(R u71 Z332 71),Z4050,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1209 84),Z2135,(R u121 Z2933 121)⟩,⟨⟨Z522,Z4121,Z522,Z522⟩,(R u60 Z1398 60),Z2335,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z754,Z1603,Z2485,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3959,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u116 (R u84 Z1009 84) 116),(R u37 Z1913 37),Z2796⟩,⟨⟨Z387,Z4067,Z387,Z387⟩,Z1235,Z2169,(R u121 Z2980 121)⟩,⟨⟨Z573,Z4140,Z573,Z573⟩,(R u30 (R u14 Z1503 14) 30),Z2369,Z3305⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),Z2547,Z3757⟩⟩,⟨⟨⟨Z141,Z4016,Z141,Z141⟩,(R Z1075 u69 69),(R u101 (R u71 Z1997 71) 101),Z2833⟩,⟨⟨(R u14 Z451 14),Z4085,(R u14 Z451 14),(R u14 Z451 14)⟩,(R u121 Z1280 121),Z2251,(R u57 Z3116 57)⟩,⟨⟨(R u14 Z609 14),Z4160,(R u14 Z609 14),(R u14 Z609 14)⟩,(R u30 (R u14 Z1519 14) 30),Z2408,Z3325⟩,⟨(R u65 Z853 65),Z1734,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3904⟩⟩,⟨⟨⟨Z285,Z4033,Z285,Z285⟩,(R u7 Z1148 7),Z2061,(R u116 Z2897 116)⟩,⟨⟨Z486,Z4104,Z486,Z486⟩,(R (R Z1364 u59 59) u155 155),(R u37 Z2290 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z716 7),Z1581,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3430⟩,⟨Z899,Z1814,(R u37 Z2712 37),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3946,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z948 84),(R u101 Z1895 101),Z2780⟩,⟨⟨(R u7 Z339 7),Z4054,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1215 84),(R (R Z2142 u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨Z529,(R Z4125 u56 56),Z529,Z529⟩,(R u60 Z1410 60),(R u14 Z2342 14),Z3259⟩,⟨Z765,(R u30 Z1607 30),(R u57 Z2490 57),Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1027,(R u101 Z1936 101),Z2800⟩,⟨⟨(R u65 Z415 65),Z4071,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1250 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3036 121)⟩,⟨⟨Z579,Z4145,Z579,Z579⟩,(R u30 Z1507 30),(R Z2380 u78 78),(R Z3312 u124 124)⟩,⟨Z804,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3821⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4020,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u30 Z1096 30),Z2022,Z2841⟩,⟨⟨Z455,Z4090,Z455,Z455⟩,(R (R Z1335 u92 92) u94 94),Z2258,(R u57 Z3124 57)⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4167,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,Z1557,Z2414,Z3352⟩,⟨Z864,Z1753,(R u116 Z2674 116),Z3908⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4037,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u71 Z1163 71),(R u57 Z2074 57),(R u116 Z2903 116)⟩,⟨⟨Z493,Z4108,Z493,Z493⟩,Z1378,(R u101 Z2310 101),(R Z3207 u94 94)⟩,⟨(R u7 Z725 7),Z1585,Z2465,Z3496⟩,⟨(R u84 Z904 84),Z1825,(R u101 Z2732 101),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3931 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,Z909,(R u116 Z1852 116),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z320 71),Z4042,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1172 71),(R u121 Z2096 121),(R u57 Z2926 57)⟩,⟨⟨Z503,Z4114,Z503,Z503⟩,(R Z1388 u92 92),(R u101 Z2320 101),Z3225⟩,⟨(R u71 Z740 71),Z1591,Z2475,Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3951,(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,(R u101 (R Z1904 u69 69) 101),Z2788⟩,⟨⟨(R u71 Z361 71),Z4059,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1222,Z2156,(R u121 Z2942 121)⟩,⟨⟨Z545,Z4132,Z545,Z545⟩,(R Z1495 u94 94),(R u14 Z2347 14),Z3292⟩,⟨(R u14 Z774 14),(R (R Z1653 u92 92) u94 94),(R u121 Z2519 121),Z3701⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4008,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1058,(R u101 Z1941 101),Z2806⟩,⟨⟨(R u65 Z431 65),Z4077,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1268 121),Z2217,(R u121 Z3041 121)⟩,⟨⟨(R Z593 u92 92),Z4151,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u30 (R u14 Z1512 14) 30),Z2388,Z3318⟩,⟨(R u1 Z814 1),Z1723,(R u116 Z2580 116),Z3866⟩⟩,⟨⟨⟨Z185,Z4025,Z185,Z185⟩,(R Z1124 u94 94),Z2051,Z2856⟩,⟨⟨Z460,(R Z4095 u56 56),Z460,Z460⟩,(R (R Z1340 u92 92) u94 94),(R Z2270 u124 124),(R u121 Z3142 121)⟩,⟨(R u30 (R u14 Z668 14) 30),Z1563,Z2430,Z3385⟩,⟨Z884,Z1765,(R u116 (R u84 Z2686 84) 116),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,Z932,Z1866,Z2758⟩,⟨⟨(R u71 Z328 71),(R Z4046 u56 56),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1182,Z2112,(R u121 Z2930 121)⟩,⟨⟨Z515,Z4118,Z515,Z515⟩,(R Z1392 u92 92),Z2330,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z748 71),Z1597,Z2482,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3955,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1002 84),(R u37 Z1908 37),Z2793⟩,⟨⟨(R u71 Z368 71),Z4064,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1226 84),Z2166,(R u121 Z2977 121)⟩,⟨⟨(R (R Z570 u44 44) u140 140),(R Z4136 u56 56),(R (R Z570 u44 44) u140 140),(R (R Z570 u44 44) u140 140)⟩,Z1499,Z2361,Z3299⟩,⟨Z778,(R Z1657 u92 92),(R u121 Z2532 121),Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4012,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1067,(R u37 (R u7 Z1973 7) 37),Z2824⟩,⟨⟨(R u14 Z446 14),Z4082,(R u14 Z446 14),(R u14 Z446 14)⟩,(R u121 Z1276 121),Z2221,(R u57 Z3110 57)⟩,⟨⟨(R Z597 u92 92),Z4156,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u30 (R u14 Z1516 14) 30),Z2401,Z3322⟩,⟨(R u65 Z845 65),Z1729,Z2613,Z3901⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4029,(R u14 Z264 14),(R u14 Z264 14)⟩,(R Z1128 u94 94),Z2057,Z2888⟩,⟨⟨Z480,Z4101,Z480,Z480⟩,Z1355,Z2276,(R u121 Z3150 121)⟩,⟨(R u7 Z710 7),Z1571,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3424⟩,⟨(R u84 Z892 84),Z1791,Z2700,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3943,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z944 84),(R u101 Z1890 101),Z2772⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4051,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1210,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2934 121)⟩,⟨⟨Z523,Z4122,Z523,Z523⟩,(R u60 Z1401 60),(R u14 Z2336 14),(R (R Z3237 u59 59) u191 191)⟩,⟨Z758,Z1604,Z2486,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3999,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u116 (R u84 Z1012 84) 116),(R Z1931 u166 166),Z2797⟩,⟨⟨(R u1 Z389 1),Z4068,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1239 57),Z2170,(R u121 Z2981 121)⟩,⟨⟨Z574,Z4141,Z574,Z574⟩,(R u30 Z1504 30),Z2372,Z3306⟩,⟨Z801,(R u37 (R u1 Z1672 1) 37),Z2548,Z3810⟩⟩,⟨⟨⟨Z156,Z4017,Z156,Z156⟩,Z1076,(R u101 (R u71 Z1999 71) 101),Z2834⟩,⟨⟨(R u14 Z452 14),Z4086,(R u14 Z452 14),(R u14 Z452 14)⟩,Z1288,Z2253,(R u57 Z3117 57)⟩,⟨⟨Z637,Z4161,Z637,Z637⟩,(R u30 (R u14 Z1520 14) 30),Z2409,Z3327⟩,⟨(R u65 Z854 65),Z1735,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3905⟩⟩,⟨⟨⟨Z289,Z4034,Z289,Z289⟩,(R u7 Z1149 7),Z2064,(R u116 Z2898 116)⟩,⟨⟨(R Z487 u78 78),Z4105,(R Z487 u78 78),(R Z487 u78 78)⟩,(R (R Z1365 u59 59) u155 155),(R Z2299 u173 173),Z3195⟩,⟨(R u7 Z720 7),Z1582,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3488⟩,⟨(R u84 Z901 84),Z1817,(R u37 Z2714 37),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3947,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z950 84),(R u101 Z1896 101),Z2781⟩,⟨⟨(R u7 Z340 7),Z4055,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1217,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨Z535,Z4128,Z535,Z535⟩,(R u60 Z1413 60),Z2343,Z3260⟩,⟨Z768,(R u30 Z1609 30),(R u57 Z2493 57),Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4003,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1044 u5 5),(R u101 Z1937 101),Z2801⟩,⟨⟨(R u65 Z418 65),Z4072,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1251 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨⟨Z581,Z4146,Z581,Z581⟩,(R u30 (R u14 Z1508 14) 30),Z2382,(R Z3313 u124 124)⟩,⟨(R Z805 u78 78),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3823⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4021,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1103,Z2026,Z2843⟩,⟨⟨Z456,Z4091,Z456,Z456⟩,(R (R Z1336 u92 92) u94 94),Z2260,(R u121 Z3132 121)⟩,⟨(R (R Z647 u69 69) u78 78),Z1558,Z2415,Z3359⟩,⟨Z871,Z1758,(R u116 (R u84 Z2677 84) 116),Z3909⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4038,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1165 71),(R u57 Z2076 57),Z2909⟩,⟨⟨Z496,Z4109,Z496,Z496⟩,Z1379,(R u101 Z2311 101),(R Z3208 u94 94)⟩,⟨(R Z728 u143 143),Z1586,Z2468,Z3500⟩,⟨(R u84 Z905 84),Z1831,(R u101 Z2734 101),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3932 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,Z910,(R u116 Z1854 116),(R u101 Z2746 101)⟩,⟨⟨(R u71 Z321 71),Z4043,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),(R u121 Z2100 121),(R u57 Z2927 57)⟩,⟨⟨Z509,Z4115,Z509,Z509⟩,(R Z1389 u92 92),(R u101 Z2322 101),Z3226⟩,⟨(R u71 Z742 71),Z1592,Z2476,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z997 84),Z1905,Z2790⟩,⟨⟨(R u71 Z362 71),Z4060,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1223,Z2161,(R u121 Z2943 121)⟩,⟨⟨Z546,Z4133,Z546,Z546⟩,(R Z1496 u94 94),(R u14 Z2348 14),Z3293⟩,⟨Z775,(R (R Z1654 u92 92) u94 94),(R u121 Z2523 121),Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4009,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1060,Z1958,Z2817⟩,⟨⟨Z436,Z4078,Z436,Z436⟩,(R u121 Z1270 121),Z2218,(R Z3050 u124 124)⟩,⟨⟨Z594,Z4152,Z594,Z594⟩,(R u30 Z1513 30),Z2389,Z3319⟩,⟨(R u1 Z819 1),Z1724,Z2592,Z3868⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4026,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1125,Z2052,Z2857⟩,⟨⟨Z469,(R Z4096 u56 56),Z469,Z469⟩,Z1341,(R Z2273 u124 124),(R u121 Z3143 121)⟩,⟨(R u30 (R u14 Z671 14) 30),Z1566,Z2432,Z3386⟩,⟨(R Z885 u20 20),Z1773,(R u116 (R u84 Z2689 84) 116),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,Z935,(R u37 Z1876 37),Z2760⟩,⟨⟨(R u71 Z330 71),Z4048,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1196,Z2117,(R u121 Z2931 121)⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,Z1393,Z2332,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z749 71),Z1598,Z2483,Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3956 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u116 (R u84 Z1003 84) 116),(R u37 Z1910 37),Z2794⟩,⟨⟨(R u71 Z369 71),Z4065,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1227 84),Z2167,(R u121 Z2978 121)⟩,⟨⟨(R (R Z571 u44 44) u140 140),Z4138,(R (R Z571 u44 44) u140 140),(R (R Z571 u44 44) u140 140)⟩,(R u30 Z1501 30),Z2366,Z3300⟩,⟨Z790,(R (R Z1658 u92 92) u94 94),Z2537,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4013 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1974 7) 37),(R Z2829 u56 56)⟩,⟨⟨(R u14 Z447 14),Z4083,(R u14 Z447 14),(R u14 Z447 14)⟩,(R u121 Z1277 121),Z2222,(R u57 Z3111 57)⟩,⟨⟨(R Z598 u92 92),Z4157,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u30 (R u14 Z1517 14) 30),Z2404,Z3323⟩,⟨(R u65 Z847 65),Z1731,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3902⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z4030 u56 56),(R u14 Z267 14),(R u14 Z267 14)⟩,(R u7 Z1135 7),Z2058,(R u116 Z2890 116)⟩,⟨⟨Z481,Z4102,Z481,Z481⟩,Z1358,(R u37 Z2278 37),Z3155⟩,⟨(R u7 Z713 7),Z1572,(R (R Z2457 u44 44) u176 176),Z3425⟩,⟨(R u84 Z894 84),Z1799,(R u37 Z2703 37),Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z945 84),(R u101 Z1891 101),(R Z2776 u56 56)⟩,⟨⟨Z334,Z4052,Z334,Z334⟩,Z1212,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨Z525,Z4123,Z525,Z525⟩,(R u60 Z1404 60),Z2340,Z3255⟩,⟨(R u14 Z759 14),Z1605,Z2487,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4000,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1933 101),Z2798⟩,⟨⟨(R u1 Z396 1),Z4069,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u57 Z1242 57),Z2183,(R u121 Z2982 121)⟩,⟨⟨Z576,Z4142,Z576,Z576⟩,(R u30 Z1505 30),(R Z2377 u78 78),Z3310⟩,⟨Z802,(R u37 (R u1 Z1677 1) 37),Z2560,Z3816⟩⟩,⟨⟨⟨Z159,Z4018,Z159,Z159⟩,(R u30 Z1087 30),(R u101 (R u71 Z2000 71) 101),Z2836⟩,⟨⟨(R u14 Z453 14),Z4087,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u30 Z1305 30),Z2254,(R u57 Z3118 57)⟩,⟨⟨Z641,(R Z4163 u56 56),Z641,Z641⟩,Z1553,Z2411,Z3328⟩,⟨(R u65 Z856 65),Z1749,(R u116 Z2630 116),Z3906⟩⟩,⟨⟨⟨Z292,Z4035,Z292,Z292⟩,(R u71 Z1158 71),(R u57 Z2067 57),Z2901⟩,⟨⟨(R Z488 u78 78),Z4106,(R Z488 u78 78),(R Z488 u78 78)⟩,(R (R Z1366 u59 59) u155 155),(R u101 Z2304 101),Z3205⟩,⟨(R u7 Z722 7),Z1583,Z2462,Z3491⟩,⟨(R u84 Z902 84),Z1818,(R Z2722 u181 181),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3948,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z952 84),(R u101 Z1898 101),Z2783⟩,⟨⟨(R u7 Z341 7),Z4056,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1219 84),Z2144,(R u121 Z2939 121)⟩,⟨⟨Z538,Z4129,Z538,Z538⟩,Z1447,(R u14 Z2344 14),Z3261⟩,⟨(R u14 Z770 14),(R (R Z1631 u64 64) u160 160),(R u57 Z2497 57),Z3689⟩⟩,⟨⟨⟨Z87,Z4004,Z87,Z87⟩,Z1050,(R u101 Z1938 101),Z2802⟩,⟨⟨(R u65 Z421 65),Z4073,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1253 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3038 121)⟩,⟨⟨Z583,Z4147,Z583,Z583⟩,(R u30 Z1509 30),Z2383,(R Z3315 u124 124)⟩,⟨(R Z806 u78 78),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3824⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4022,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1106,Z2029,Z2847⟩,⟨⟨(R u14 Z457 14),Z4092,(R u14 Z457 14),(R u14 Z457 14)⟩,(R (R Z1337 u92 92) u94 94),Z2262,(R u121 Z3136 121)⟩,⟨(R (R Z649 u69 69) u78 78),Z1559,Z2418,Z3373⟩,⟨Z873,Z1761,(R u116 Z2679 116),Z3910⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4039,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1167 71),(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨⟨Z497,(R Z4110 u56 56),Z497,Z497⟩,Z1384,(R u101 Z2313 101),(R Z3209 u94 94)⟩,⟨(R u71 Z733 71),Z1588,Z2472,Z3501⟩,⟨(R u84 Z906 84),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 Z2736 101),Z3928⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
