import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2368967 : Store4 := (node (node (node (node (node (lf 286725) (lf 1062946280693907596) (lf 531476438915366934) (lf 9445881518900173848766)) (node (lf 945853788618670228) (lf 7010591510958326464662) (lf 139103053717709) (lf 3260747)) (node (lf 1286173) (lf 106115691405495) (lf 1108016365720846502) (lf 102266124582956)) (node (lf 106113677861009) (lf 12175328519692063703106) (lf 2056419) (lf 14227767363))) (node (node (lf 110511187435657) (lf 16040452267) (lf 123709622493385) (lf 3285391)) (node (lf 117108525703317) (lf 864792845495992472) (lf 69825364418591) (lf 11543085063)) (node (lf 990879889489035404) (lf 7084410014100092207262) (lf 15772442795) (lf 12080144436)) (node (lf 15369412773) (lf 15906513101) (lf 17114783927) (lf 14227767375))) (node (node (lf 9961593105864873607174) (lf 106114751766673) (lf 16846151899) (lf 3227927)) (node (lf 118209782161559) (lf 8389091381) (lf 53332690051105) (lf 100065759117336)) (node (lf 14966579355) (lf 1153027619828400288) (lf 8523735147) (lf 13893025846)) (node (lf 12416491657) (lf 1712209) (lf 17114816747) (lf 15302557780))) (node (node (lf 5436219409) (lf 3557072917) (lf 68725718556749) (lf 3195197)) (node (lf 7969822190145161576596) (lf 11658900732827557789724) (lf 9445746397715736690848) (lf 100066027552796)) (node (lf 53328528744465) (lf 1468216364241534982) (lf 7315529777) (lf 15302344762)) (node (lf 128654538801323) (lf 1761491) (lf 2089087) (lf 16913318012)))) (node (node (node (lf 2483101701) (lf 3288719399) (lf 135804653068439) (lf 141304358772929)) (node (lf 46730922074117) (lf 9076653869361651826838) (lf 9298167940976811344076) (lf 3162463)) (node (lf 88521223397525) (lf 106115691372719) (lf 9076870067985174806694) (lf 11543371820)) (node (lf 8265006124671624741008) (lf 1794255) (lf 1859763) (lf 1884227))) (node (node (lf 1155085) (lf 8781505959783715651750) (lf 1008925627905638600) (lf 3178761)) (node (lf 1237015) (lf 138001528610987) (lf 123710025195735) (lf 12885426183)) (node (lf 2080595991) (lf 4362592305) (lf 8389501005) (lf 116560312827956)) (node (lf 1324083581831888902) (lf 15906611405) (lf 1144050110474928310) (lf 15033172047))) (node (node (lf 1695903) (lf 3959857203) (lf 9224371956933029675162) (lf 3326235)) (node (lf 963870386419859607) (lf 4362510381) (lf 53332622835744) (lf 13423018008)) (node (lf 8191210140627843104918) (lf 811075) (lf 140203773485287) (lf 15302311990)) (node (lf 101166211170440) (lf 123709085556881) (lf 16846119099) (lf 123159664394326))) (node (node (lf 11879456905) (lf 101167217918100) (lf 123709890978005) (lf 3277119)) (node (lf 1269787) (lf 35738356211759) (lf 15772459235) (lf 13423050780)) (node (lf 87046201075363972919820304) (lf 119310502125765) (lf 974931) (lf 12885450816)) (node (lf 3288703013) (lf 50583239802900) (lf 572024230804963390) (lf 3288703013)))) (node (node (node (lf 4630814725) (lf 7449468967) (lf 9076770979996205891734) (lf 1157564759124213952)) (node (lf 10182836931263069331460) (lf 101717107974297) (lf 9298167940976408625308) (lf 3318163)) (node (lf 121506572230797) (lf 140200686117023) (lf 7449960491) (lf 123156845821996)) (node (lf 6644097059) (lf 1679437) (lf 1040503) (lf 1695944))) (node (node (lf 112711552868493) (lf 4362477613) (lf 1794139) (lf 3162383)) (node (lf 10256632915856673923078) (lf 1126004372998013082) (lf 140202833862815) (lf 15033171975)) (node (lf 6375858207) (lf 141300197744825) (lf 139104127639725) (lf 15436513332)) (node (lf 127005875364007) (lf 663631) (lf 8389615675) (lf 1884239))) (node (node (lf 1140957193) (lf 12282405043) (lf 53332555816989) (lf 3309861)) (node (lf 13745371906056) (lf 8389140525) (lf 141302345490593) (lf 117657945423896)) (node (lf 53328528793625) (lf 117111747322053) (lf 1076488969238724782) (lf 105565599039546)) (node (lf 58826892337187) (lf 1728595) (lf 68727664902236) (lf 139652339056726))) (node (node (lf 1269909) (lf 1499191) (lf 121510733455517) (lf 3342661)) (node (lf 102815008792731) (lf 69823350956063) (lf 129757741859012) (lf 117658213859356)) (node (lf 106113677910169) (lf 972891882211819716) (lf 811091) (lf 116561118134336)) (node (lf 97318390292621) (lf 990910679573217476) (lf 141304358887647) (lf 97318390292621)))) (node (node (node (lf 581639) (lf 12819243183) (lf 119311441764553) (lf 3187075)) (node (lf 12147990677) (lf 12953526453) (lf 69825498701911) (lf 3187075)) (node (lf 720662262378037388) (lf 140200551866543) (lf 16846266603) (lf 139649520484396)) (node (lf 10773132750418740527108) (lf 7315497029) (lf 8523800631) (lf 1867976))) (node (node (lf 112161730035853) (lf 106114751783085) (lf 14967087323) (lf 3293455)) (node (lf 12282175639) (lf 4362559517) (lf 8265145767599913156766) (lf 17046683655)) (node (lf 12819112095) (lf 869299194036617376) (lf 139104127393965) (lf 105565330604086)) (node (lf 11208532105) (lf 1712335) (lf 17114833147) (lf 17046683727))) (node (node (lf 3288473609) (lf 1499315) (lf 53332555767837) (lf 3326247)) (node (lf 119307280490633) (lf 8389042205) (lf 141302345441441) (lf 138548666662936)) (node (lf 53328528777241) (lf 116561924391109) (lf 7449976913) (lf 13893058618)) (node (lf 129204361732267) (lf 14430150867) (lf 140754468946156) (lf 139653010145376))) (node (node (lf 1466519) (lf 531458844581576726) (lf 123709890928797) (lf 3342663)) (node (lf 120409073885339) (lf 69823216705567) (lf 129757741613220) (lf 138548935098396)) (node (lf 123705863938201) (lf 972891882211803272) (lf 2056439) (lf 15436611648)) (node (lf 130303739125901) (lf 990910679573102740) (lf 9445881521099734106334) (lf 130303739125901))))) (node (node (node (node (lf 1161964990027055108) (lf 1062944631225090188) (lf 531472590289027094) (lf 9408965512754617893054)) (node (lf 1220629) (lf 9076653869361651925158) (lf 121510330736797) (lf 3342667)) (node (lf 2214830101) (lf 106115691405487) (lf 1071983720075411622) (lf 105564659515436)) (node (lf 123708011454617) (lf 1695949) (lf 2056403) (lf 14362001475))) (node (node (lf 13490069641) (lf 12819226791) (lf 123709622493337) (lf 3293443)) (node (lf 117110136316053) (lf 1531963) (lf 105784551419033653416149022) (lf 12080021511)) (node (lf 2214846487) (lf 9371810785588483047582) (lf 9224444023324234498218) (lf 13423247412)) (node (lf 125906229502117) (lf 14832738501) (lf 16577781975) (lf 14228774996))) (node (node (lf 1302673) (lf 12953460881) (lf 14967070875) (lf 3277079)) (node (lf 12282224791) (lf 3959791645) (lf 53332689952801) (lf 102264782405656)) (node (lf 12819095703) (lf 565315) (lf 7449960495) (lf 116560447045686)) (node (lf 828759099600830600) (lf 6510223437) (lf 17114816731) (lf 15436775508))) (node (node (lf 10805715085) (lf 29140413874196) (lf 51132995575837) (lf 3244349)) (node (lf 7969822186296669536392) (lf 1564735) (lf 9445746396616225063072) (lf 102265050841116)) (node (lf 53330676293657) (lf 127008023060679) (lf 60480387940400) (lf 15436562490)) (node (lf 128655344124075) (lf 1794259) (lf 69827243663423) (lf 17047535742)))) (node (node (node (lf 4630585349) (lf 7449485359) (lf 9076798002144061571270) (lf 141304224555201)) (node (lf 46732801155093) (lf 9076653868811560468630) (lf 8265136760400524181660) (lf 3244383)) (node (lf 88521223397517) (lf 106115691372703) (lf 1925227) (lf 13892943916)) (node (lf 2617548835) (lf 1925327) (lf 1728691) (lf 16912449603))) (node (node (lf 9887797112474236461060) (lf 1450033) (lf 977398781112287384) (lf 3227913)) (node (lf 30238650343447) (lf 855786745484361882) (lf 140202833862875) (lf 1695751)) (node (lf 6375596059) (lf 4362592289) (lf 8389500973) (lf 117659824472116)) (node (lf 12282355879) (lf 14832738445) (lf 2056315) (lf 15034081376))) (node (node (lf 1695919) (lf 3557187619) (lf 1810525) (lf 3178785)) (node (lf 1253401) (lf 4362510365) (lf 53332488618016) (lf 10201194520)) (node (lf 1318945) (lf 1613893) (lf 131407411994799) (lf 15436529718)) (node (lf 101166882275464) (lf 123709085524113) (lf 2072701) (lf 15302574166))) (node (node (lf 11879587985) (lf 828761849185206420) (lf 139103322218715) (lf 3350935)) (node (lf 1270064574955225115) (lf 35738356211743) (lf 15772475619) (lf 10469629980)) (node (lf 88521357631641) (lf 110514274869385) (lf 974899) (lf 13423345728)) (node (lf 7315234853) (lf 46734747664404) (lf 572024230268092478) (lf 7315234853)))) (node (node (node (lf 73735) (lf 7449600047) (lf 9076798002144061472918) (lf 141304291655872)) (node (lf 10537345173) (lf 12953526455) (lf 1826911) (lf 3342687)) (node (lf 121506840682645) (lf 105015911309487) (lf 4501501009324950700074) (lf 15302230060)) (node (lf 1351717) (lf 5436448837) (lf 974935) (lf 14228717652))) (node (node (lf 112711552966797) (lf 4362477585) (lf 6376104027) (lf 3211535)) (node (lf 10256777031044749778950) (lf 1126002723126591642) (lf 140202699612375) (lf 1867783)) (node (lf 3468267126628559306774) (lf 141300197744817) (lf 139104127590605) (lf 138550545711156)) (node (lf 126456052433063) (lf 647239) (lf 8523833451) (lf 1884367))) (node (node (lf 2214731789) (lf 12550840499) (lf 68725718605909) (lf 3211559)) (node (lf 17593863946248) (lf 8389140509) (lf 141302345474265) (lf 123155503644696)) (node (lf 53330676293663) (lf 125907840344261) (lf 1144045712696787118) (lf 12482797626)) (node (lf 10994520702001000833058) (lf 5839167571) (lf 141304224768221) (lf 15302656096))) (node (node (lf 1466517) (lf 34638307680279) (lf 139103053766813) (lf 3211591)) (node (lf 120407194837147) (lf 34638576148511) (lf 129757741858980) (lf 123155772080156)) (node (lf 123708011454623) (lf 936859236700815496) (lf 811059) (lf 117660629778496)) (node (lf 130304007577771) (lf 990910679573217428) (lf 141304358887615) (lf 130304007577771)))) (node (node (node (lf 1122313) (lf 16040468655) (lf 119311441764505) (lf 3195139)) (node (lf 14295474325) (lf 106115288703129) (lf 53332690001951) (lf 3219847)) (node (lf 990879889489084564) (lf 140200551866527) (lf 15906726059) (lf 100067638165556)) (node (lf 1315075282931302404) (lf 7315628109) (lf 7986667575) (lf 1884360))) (node (node (lf 647185) (lf 12953460911) (lf 14832853203) (lf 3326223)) (node (lf 14429659287) (lf 8389140539) (lf 9371954918371161129118) (lf 85772107743256)) (node (lf 14966595743) (lf 1153027620231119024) (lf 1067481769849749676) (lf 12214362166)) (node (lf 12416589991) (lf 1695943) (lf 16980599019) (lf 17047347326))) (node (node (lf 5435957257) (lf 1532083) (lf 68725987057741) (lf 3244331)) (node (lf 119309428007061) (lf 8388976669) (lf 8302034753247350751392) (lf 139648178307096)) (node (lf 53328528777233) (lf 125358017413317) (lf 909393) (lf 116560715481146)) (node (lf 129205167038635) (lf 14698586323) (lf 140754468946140) (lf 1884388))) (node (node (lf 1728663) (lf 531454995955236886) (lf 139103322218701) (lf 3162443)) (node (lf 12550660251) (lf 69823216672815) (lf 131407143526567) (lf 139648446742556)) (node (lf 106113677893777) (lf 647245) (lf 2023651) (lf 138551351017536)) (node (lf 130303739076749) (lf 1761367) (lf 9445881521099734106302) (lf 130303739076749))))) (node (node (node (node (lf 872488965) (lf 1062946280693858444) (lf 531476438915268630) (lf 141304359002337)) (node (lf 29139004497941) (lf 9076653869361651925142) (lf 139103053717661) (lf 3178845)) (node (lf 6241394717) (lf 106115691405471) (lf 1108012517094375590) (lf 11543273516)) (node (lf 123708011454609) (lf 1794253) (lf 2056371) (lf 15033172035))) (node (node (lf 13490135177) (lf 16040452263) (lf 119311307448473) (lf 3326211)) (node (lf 117110136348821) (lf 4501284809600976371738) (lf 105785658228184424664121374) (lf 12214255623)) (node (lf 4228128799) (lf 9371806279240076607646) (lf 1941613) (lf 12080242740)) (node (lf 1368103) (lf 15906480325) (lf 16577781943) (lf 14362001487))) (node (node (lf 1433745) (lf 1466419) (lf 14698569883) (lf 3326231)) (node (lf 14429905047) (lf 8389091373) (lf 53332622934096) (lf 105563317338136)) (node (lf 14966579351) (lf 581699) (lf 8523735087) (lf 117659958689846)) (node (lf 101166882275492) (lf 53331750395921) (lf 17114816699) (lf 138552693194836))) (node (node (lf 14026940557) (lf 101716973625493) (lf 68725718556701) (lf 3277117)) (node (lf 7969822190145161576584) (lf 35738356244535) (lf 1859683) (lf 105563585773596)) (node (lf 53330676293649) (lf 117661570236615) (lf 1007735) (lf 138550948364346)) (node (lf 1417261) (lf 1744981) (lf 572024230805094494) (lf 139654889193596)))) (node (node (node (lf 2483200005) (lf 3154468903) (lf 8191327264458147414166) (lf 141304291885280)) (node (lf 46732801187861) (lf 106115288719541) (lf 9298167940976811344028) (lf 3277151)) (node (lf 121506840682651) (lf 140200686117047) (lf 7449976939) (lf 116559775957036)) (node (lf 6644080675) (lf 1925339) (lf 1126035161941164210) (lf 17046683715))) (node (node (lf 9887797121270329483268) (lf 4362477615) (lf 1008925627905540248) (lf 3178765)) (node (lf 47832447000599) (lf 1126004372998078634) (lf 123710025195679) (lf 14227767303)) (node (lf 4228112407) (lf 35738289045536) (lf 139104127639781) (lf 123157382692916)) (node (lf 15503581351) (lf 15906480269) (lf 8523849851) (lf 1867855))) (node (node (lf 113261375897744) (lf 3959873587) (lf 53332555817045) (lf 3178789)) (node (lf 18143619768341) (lf 8389140533) (lf 123710025212113) (lf 13892780056)) (node (lf 18144022470681) (lf 46734412128261) (lf 140203773485231) (lf 138550679928886)) (node (lf 101166882259080) (lf 1008921229322191048) (lf 8389615709) (lf 15436791894))) (node (node (lf 7674638256168252833928) (lf 99517749035156) (lf 123709890977949) (lf 3178821)) (node (lf 1270064576834289691) (lf 69823350956087) (lf 128658297356515) (lf 13892812828)) (node (lf 106113677910173) (lf 114912455614601) (lf 1007699) (lf 12885549120)) (node (lf 3984712917445207425036) (lf 50583239688212) (lf 572022031244836926) (lf 3984712917445207425036)))) (node (node (node (lf 188423) (lf 11879702699) (lf 9076798001593970114710) (lf 141304157438144)) (node (lf 12147957909) (lf 106115288719513) (lf 53332690034775) (lf 3285391)) (node (lf 121506840682637) (lf 105015911309471) (lf 16040960235) (lf 15436447788)) (node (lf 29140078338083) (lf 6241787981) (lf 974903) (lf 14362935382))) (node (node (lf 112160656195725) (lf 11215908654132681342992) (lf 6376087579) (lf 3244303)) (node (lf 10256777044239291965446) (lf 4362559541) (lf 140202699612319) (lf 1884167)) (node (lf 10805829787) (lf 141300197695665) (lf 139104127590573) (lf 139650057355316)) (node (lf 11879637157) (lf 778319) (lf 8523833435) (lf 16912449615))) (node (node (lf 5435957261) (lf 1482931) (lf 53332555767885) (lf 3227943)) (node (lf 17593863929864) (lf 3557138461) (lf 141302345474257) (lf 15302066200)) (node (lf 18143888220177) (lf 125908377215173) (lf 1144045712428351662) (lf 13423296570)) (node (lf 10994736874783114616866) (lf 6107603027) (lf 141304224653533) (lf 15436873824))) (node (node (lf 1728661) (lf 279253416822489110) (lf 123709890928845) (lf 3227975)) (node (lf 12550643867) (lf 69823216705591) (lf 125909249589412) (lf 15302098972)) (node (lf 88521223381137) (lf 972888033719779464) (lf 679987) (lf 123158187999296)) (node (lf 95119232770189) (lf 972894631594852500) (lf 141304358756543) (lf 95119232770189)))) (node (node (node (lf 1188959098322862084) (lf 11745452199) (lf 123709622509769) (lf 3227907)) (node (lf 14295670933) (lf 12416622745) (lf 69825498701855) (lf 10200743943)) (node (lf 990879889489084556) (lf 140200551833775) (lf 16040943843) (lf 102266661453876)) (node (lf 12148121765) (lf 14027432133) (lf 17114783975) (lf 16913072252))) (node (node (lf 647199) (lf 12953460909) (lf 16846135515) (lf 3195157)) (node (lf 100615985504407) (lf 3959857197) (lf 9371954918370892693662) (lf 94568200896536)) (node (lf 10671579287) (lf 1153027620231119008) (lf 1135037413930401964) (lf 13423263798)) (node (lf 11879637129) (lf 1827023) (lf 16980599003) (lf 117661971955796))) (node (node (lf 3288604689) (lf 1482805) (lf 53332555702301) (lf 3309867)) (node (lf 6789122479188201341064) (lf 11658630516849915559964) (lf 9445746397716005191840) (lf 94568469331996)) (node (lf 53330676293661) (lf 125358554316997) (lf 909361) (lf 117660227125306)) (node (lf 129205167055019) (lf 1745107) (lf 139105000063196) (lf 16913301628))) (node (node (lf 1466523) (lf 531458844581478422) (lf 123709890863261) (lf 3195211)) (node (lf 120409073901723) (lf 69823216672799) (lf 135805189808295) (lf 98967589650476)) (node (lf 123705863938193) (lf 745551) (lf 2023635) (lf 139650862661696)) (node (lf 792728653582860428) (lf 47834326425623) (lf 9445881521099733975230) (lf 792728653582860428))))) (node (node (node (node (lf 1409359877) (lf 1433647) (lf 118211661586583) (lf 141304359002305)) (node (lf 46731190542357) (lf 9076626847213796245654) (lf 139103053652125) (lf 3277149)) (node (lf 3394345040695296950284) (lf 140200686117051) (lf 1108016365720617126) (lf 13423181868)) (node (lf 8264866511433774596240) (lf 1925325) (lf 1859795) (lf 1867843))) (node (node (lf 109961364504713) (lf 16040583343) (lf 123709622395033) (lf 3350935)) (node (lf 954862087519273109) (lf 105015911211163) (lf 105785658223678075989245982) (lf 12482723847)) (node (lf 6375612447) (lf 1581121) (lf 8389501035) (lf 13893009460)) (node (lf 30239724199971) (lf 13758931085) (lf 16577650871) (lf 14362992726))) (node (node (lf 1433759) (lf 3691421747) (lf 16846119067) (lf 3195163)) (node (lf 118209782210711) (lf 8389091357) (lf 53332622934048) (lf 10201096216)) (node (lf 14966841503) (lf 680003) (lf 69826438324271) (lf 123157516910646)) (node (lf 96768164659336) (lf 6510223377) (lf 16846250171) (lf 139652204838996))) (node (node (lf 10805715081) (lf 101167217918116) (lf 105181121531399715726917660) (lf 3326269)) (node (lf 7969822190145161560200) (lf 69823350956091) (lf 15504023779) (lf 10469531676)) (node (lf 87045020344130017658339344) (lf 126457663258823) (lf 974947) (lf 139650460008506)) (node (lf 3020251173) (lf 50583239802948) (lf 572024230805094462) (lf 3020251173)))) (node (node (node (lf 4630683653) (lf 4228243495) (lf 9076798002144061571222) (lf 141304291885248)) (node (lf 46732801122309) (lf 12416639157) (lf 9298154428528259072156) (lf 3293535)) (node (lf 121506572230805) (lf 140200686117039) (lf 7449960547) (lf 117659287601196)) (node (lf 2886000675) (lf 128657491869900) (lf 2023543) (lf 1638479))) (node (node (lf 95118293082253) (lf 35737416605713) (lf 1008925627771322520) (lf 3195149)) (node (lf 47832447049751) (lf 1126004372998078618) (lf 140202833862871) (lf 14362001415)) (node (lf 6375596055) (lf 106115691389105) (lf 130307900350637) (lf 15302295604)) (node (lf 15503646887) (lf 1695823) (lf 8389615707) (lf 1867983))) (node (node (lf 1187857) (lf 3691405347) (lf 68725987057755) (lf 3227941)) (node (lf 17593863946260) (lf 4362444829) (lf 141302345490653) (lf 116558433779736)) (node (lf 35736342749209) (lf 1459208065340948484) (lf 140203773452463) (lf 139650191573046)) (node (lf 1400875) (lf 941365585509941392) (lf 8389501021) (lf 138552827412566))) (node (node (lf 1237141) (lf 101167217803412) (lf 139103053766869) (lf 3195205)) (node (lf 10671595675) (lf 69823350956079) (lf 125909316706469) (lf 116558702215196)) (node (lf 123705863954589) (lf 119310502125705) (lf 1007667) (lf 13893107776)) (node (lf 97318390292645) (lf 119311307530437) (lf 141304358953151) (lf 97318390292645)))) (node (node (node (lf 319495) (lf 11879702695) (lf 123709622509781) (lf 3162371)) (node (lf 14295441557) (lf 12416639129) (lf 69825498701915) (lf 3252619)) (node (lf 121506572181645) (lf 140200551866551) (lf 15906726115) (lf 138550008840236)) (node (lf 29140078338053) (lf 6241755205) (lf 8523800663) (lf 15034024032))) (node (node (lf 112161729937549) (lf 11879702701) (lf 6107586587) (lf 3260687)) (node (lf 10671562903) (lf 4362559533) (lf 140202699579551) (lf 16912449543)) (node (lf 10805829783) (lf 141300197630113) (lf 130307497500845) (lf 102266795671606)) (node (lf 12416508069) (lf 909391) (lf 8523833403) (lf 16913129596))) (node (node (lf 2214731785) (lf 12550856883) (lf 68725987057749) (lf 3309863)) (node (lf 119307817394327) (lf 8389042221) (lf 141302345474209) (lf 15436283928)) (node (lf 35736342732825) (lf 125908377247941) (lf 909421) (lf 12482895930)) (node (lf 102816082665643) (lf 6107619411) (lf 1153060609606910172) (lf 138553498501216))) (node (node (lf 1269911) (lf 531458844581576742) (lf 139103322218709) (lf 3293511)) (node (lf 14698127515) (lf 69823216705583) (lf 1062975421309026468) (lf 15436316700)) (node (lf 106113677893785) (lf 972891882211819656) (lf 549504032302579762) (lf 15302393920)) (node (lf 130303739125925) (lf 990909030104334484) (lf 140203773386943) (lf 130303739125925)))) (node (node (node (lf 10268844169) (lf 12819226795) (lf 119311441666201) (lf 3252619)) (node (lf 99516339658901) (lf 12953526425) (lf 69825364451415) (lf 10469212167)) (node (lf 990878240020267148) (lf 140200551833759) (lf 16040943787) (lf 105565196386356)) (node (lf 15369347237) (lf 14832771277) (lf 17114783959) (lf 17047289982))) (node (node (lf 647215) (lf 11879686289) (lf 14832853147) (lf 3211543)) (node (lf 118208171548823) (lf 3959857181) (lf 1843297) (lf 98966247473176)) (node (lf 12819095707) (lf 1153027620231053472) (lf 1957999) (lf 12214460470)) (node (lf 12416508041) (lf 1958095) (lf 16980598971) (lf 123159530176596))) (node (node (lf 5436088337) (lf 3557187621) (lf 68725987057693) (lf 3178801)) (node (lf 7969714099905612644488) (lf 11658900736126495326236) (lf 9445746397716005126304) (lf 98966515908636)) (node (lf 35736342700049) (lf 1630279) (lf 7449747505) (lf 123157785346106)) (node (lf 102266259734699) (lf 14698602707) (lf 140754468831452) (lf 17047519358))) (node (node (lf 1728667) (lf 135802505322663) (lf 139103322218653) (lf 3244363)) (node (lf 14698373275) (lf 96114251527134608856825886) (lf 1108016365720846534) (lf 100067101294636)) (node (lf 123708011454621) (lf 876623) (lf 2023603) (lf 1695811)) (node (lf 1062946280693907620) (lf 531476438915366982) (lf 9445881521099197104318) (lf 1062946280693907620))))))
set_option maxRecDepth 524288 in
private def p2368967 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd2c27c49818222096c159497f8ada17424bec0bb081d133639c844b099a1b14045886d07d20fb40c9856d06961ddc2e8897b8a4a13e2266c779004a0b5c381876f08960f942e584cd0ee60f4c1f3834b0eee24b60cf887e899b1334496497987a60fa2449c285050602f44494977817225d604980dc92e305dc0c1848c925b107c2d1836312ea1224474c43b0872102a2a5c5910fc5133621385a306c623a44ba8377125a0e3c26683cb0a9625c4209497587460e7c1b848198b460d8c27384ff082614fc40c496f804a039a184c30b061201323fac6090b3e12bc270839f07961fd44b749738b2a1d2a42fc24310bd25c605f804c92df22642fe4601803e01b22ffc6010af217fa4b6c29f068125ae12b82ae92d315b41f34967804a07224b2c3d30805258e1c6848892c3139c27f449184860d02246c491070a12324afc0a9081d25760548493081d256e1e9890492b3147c0f04957832621b4041895581ea046a24ac02303950f5e1eb849507fd254e2d685e892a300bc0ba8120929f00940e5462b8d2e18aa431c29310c5253611e833a92970eac01a4949853209ba4a3c2cd0ef91a0e3418380928b094c1364943848e09ea4a0c48507e524fe1ec841907e524f6237844890cb0a1c142822310c924ee2e388f49273161c28449378116035249ac0d504c6006c0c981c2926723ec4314931804a05dc04980e686eb00941ba492f88ae0fa2496c36311d213fc275838e925715b41f449298156187a493c2630aea0fa2492c5c70b920e3a491c0ad0b3609e232fc2410472013211ac2350cbe0102490c159099518ce3198040923f028c134491d814a09a248dc533120524660d78282922f068414c8266922b068c1364913818a0a1a488c5950e9d19fe33f8380921f0eac10244c18982033a486c163019d242e1a583ec921305dc09049078b0213ca482c08b07d5240e1a984f0920316e43dd889d120214cc3ef49018b721f7c2dc87bb113a24041a9879e9203160427846818a6613ca310c3810c421a0247fc033040923f610e81e28ffb160427487fd0bad23ee05480ce91f3076c10148c589ce231247bc015002e09ea476c46f11d923d612b8301055d23ce1d4851b071d23c612982668cd318dc34a866891df01ac02648ed87b60fda475c5b909ce152429685010bf6148c27981ad060e067c0ef48e98952239e1ef840a91cb02f402648e387b60fc2470c4e909e1086e035821b009919ee1a7867b0d3219b230cc6190cf60e0246fc2af0886180a46ec5150aa6089c11082ac91b70d8c43b85870a09016602c8057065923660a08443097517b61e984008bd715d41f545658bda15942f548d78ad615bc2f448bd82ee22f43a848d582ee05e43ba48d38b320bd413c4871830621c206fc42701bd2346461804d01e20c5415748c383ae230a458c1d71161233e11d83390446072a466c35509e1232e2d38284904f181c41348c986c61052463c1d7009919f633e8380918b0d8c2d1850491870c4c15648c1856e1d9245fc7d705a21c4245ec25b01ea222245dc737057a1bfa45cc3190636013245bc5bf0b8a183245ac605116712bc2cf85fc916303c402648af8c26176a456c2e305da22a415748ab814212141ec83f281bf05e406f48a98b7e17143f248a786460aba43ac25701e20c5443a4869860621a2452c4990bd1228e09a8889855e0acc09c8888914308dc026489f862e0a1244ec5bb0b7a0e3a415c6f30df21bec36e86051055226e16482b50e01226618783110099225e22b84ca912b0c04142489383560132448c2cd0db1223e16482cd0e2d2236213817901c9222e12d82ae9113087c026488789ce13c2442c1a3110714d4279488186aa21fe27384f490fb0e941d185d690f711241c748798b72175a43bc3630b461042415c5b9105521d614288738af20aba438c60b068121be1aa84f490db091c131486b861a16842fd4869860a0132431c1ab10c60c242bf828890cf0864432c1390099218e184828090c308ec0d581ca90bf08ec026485d860e0aba42dc3db07e521662c3809707e9215e1e983ea90ab167c207485386c61412428c63f0c8f1a6c323483b813a20ea427c255109b0254134484b847a067414c81c2909314d42ec484788b20fb2422c19f038d210e212809701c521060ce8712907f0a7414f871e907b0d541ba482390461c8a41dc3dd010120e63028774906f1ddc0c187d2906b109c0c180e490670a740d081c89063167c2fc482f85ea17a2416c041070218cc34d867c87df161c1f784f4905717642ed85310ffd20a624285da904f16e42ec482584aa0274134482383421e62410c45902ba131a40fc5bf0b19207627385009037126426348198926179240bc3d9081d205624285dc902709440d782830a0a141c27582270aa5204609f8448901f11f4236838e901b0f64205480b812e0f741f946298082007431886990c512026052826c8c7700bc10246278082189c31d480786960faa402c1e30401200e14c833a90030f8c2c6461f8006010430d869b0c651876001861f0c391ffe2378481071d1ff6235847b071d1fee021804506411fe600183810c3a1a5c33f465f8c621a6432f47f7854e08023fac5c10b860e3a3f9c17d02de01323f8c17f067d1fbe2cd87ed815a100a3f5c0af09360bac3f4c4010aea09e23f3c35507e1) (q (ReplayFast.packedGroup 6 0x37c01087030d2a1c2c1608701091a203c07a893a891b26dc499848d05821c043858243047622dc02680f112d524ce246870b12e21af404582930672052c0bd816d126601324b8c48d07ca172c4b88295067126de246870b136e0a4c4dec24304760cf44ddc16d009926de24687f785260cea140c2590501123618082c10e01008606f80210fee08f424640c78b4e031c14244d78b0a17f221ec43d087217f2246c9b70b960f94246829309ad26e62c2828289af0ce426b833a936f0c044d447f78042043616c86e48043037c08687f7047a0082479c759009900860bf880505820c04236844b0eb20c2401780210d86022c4938193040a23cc0fe402186021d6418483e50b9600843aa47f781be04343b7880f136e1fdc10c823f0ede037c0268315091126de1608751136b095c4cec5c71303076c15647f7821a1dbc40787f70a5e1dda3fbc76f13021222086c10d047a04342e583e5133a037c3fb829306720cec0bd816d0c1a01342d081ab1367096414147f78b960f944ce87f7061126b60458926900b0a4c19c410d821a12261608750821b172c1f280df135e1df42c885ad0eea1db43b486a9133a112c2e885290a4e043424485ad0ba21ddc2928237047e067c4838804891316b41718313062a254c2f3804d093a125c2a2804f105904363ba844b0b960f9406f89af0efa16b42c885d10a4a095c4ce89ad1366267c24483ab11fe0db40c9810c936716b41718313062a179c0268559005e225c0a5836c935f095c2e28317022b03d4157410d924e045404586c481bf0b5c06f810d0e0d104e2e385150a36104c2fd49a985b2269e16086e2882715fc156410d8826043406f82d905821e443aa86e9101e171c4d38239048221a440249a78f22203c4c0852f0f31127e250849f1059260640781db0b8e2604100410d81be0b5c08687068c9706940e5410d81be0b040868754873f0e7c020410d882608f408644cd8b3e180a086c4130b960f9424689ad099a04340bd864a918f23fc1ac84f88c9700bc1b644cd8b960f944ce87f710d1104e06f876a82cf01040b3839f8c621a6432543818b4620721b6c0f50231045608a817502d6231c10040df85ae112c266839f01be104c1b687050e121c2c35e808b1326203c285892707d20fb42b683d500220e042e844138b2a104c16c817f0dc10db6225836d13270b6435d808b124e0fa41f681930ada0d2c2e88525132313e437a436d88960db43a086c1101e022c1608737124e264c4c8436d847a0db24c9c2410472013443480f10562076c407499183b60fa40c981ff0ada26a2498c04500860c923f8c9a904010db60bf844b07ca172c498836d1322264c3f88609132b0b043618767011616b449383ed0ba2064c1a589a493270b8c1238279058202a4361808b12460fa43ae83d110ee1d8a4c8c247083a134c19f82e305821b0c491875c92630ee41dd86cd01160fa41f683d306961e9c20e837086db11b40bf836d10d2203c0ed85c70feb096c156436d8796008c4c840df81be0db434ac2d90db9123e2a485fa86db109c1b640df8b960f944b880df082716544cd89110e821fd206fc23d0b960f944b880df0cd11036206857d08250db614f89308663168c1b1841281bf172c1f2802105820b6406f899507060e2424740df8582172c1f2802105c6109c4b889ad0d2a226443489930e6e1d9c249824704ee09e42d685e7034a02a429f80df01c21d8c198876109ce13841b685028d2b0b8c1de83b90e8213841238279066202a40704021884e25c41e58021132210e42708331106a19ee03780e6873f0b5c266844b0d2a0e7c38287090dfe1af4045886d07d20fb42b683d50022174429383818a5219ec1c0439f88960e7c2b485950d82222e04583e8873f08f41cf4805809a03c4445439f900a26bc2e583e5091a05ec120802f004626b408c806d087e0e7c24448058b960f944ce844b0fee21a417182c10d861cdc3af87530d4e1d5c44c808b048e09dc13c8767124e0fb42d685e70022062c2e885590a8a225c0b089288fef172c1f2848d008a05ec120802f135a046421f8489070e0ea43fb88048d2b172c1f2899d091a0b5c266897113661bfc3888595048e0b0438089a70d2a090c11d829f004a013419e80f10c1a22dc15882af136a15fc06e8959028a180a34ac2d70e22165412382c10e02269c2e583e50d2926d6087888a934f0b8c4d382770e1e069438a88c50e2526ce266823d099a172c1f289b30d2b25c4334c29f06710bfe17f8669008118de34a8636936708f44d985cb07ca25c44ce88990c1a25b24d9c5cb07ca12344b88241004200bc036839f091210fc4d8c093023126be2e583e5091a112c16089ad021a1b0c39b808b10da0fa41f681930ada0d2c2e889a58a4a13e43b0410d891a26744d2810d02da01340eb82b18562161415549ad8896020c08b892707d2064c2b689ab840a26a629285d09223164448849a785c60c1c38c849912a526964d089a5075212224d2c99d091a268424483ab0232268e45882009343096c4cfc43d087e0aba4cec383071212224cdc5930b2a1d124ccc75f0ece12643ae4997805e04624cac8690dc5264e171895310d21d9a4c8c06d075600bc247498f81161aea4c6c307067d1fd620e87f49317015c3144989815209ea4c3c3d307cd26162e3838e9307) (ReplayFast.packedGroup 6 0x16b4045886d05b21bac373869f08ae1bcc32a82fb0dee1ba437a88a10de2107424648a1815a215c06780d10022262a446c5a306c613fa433c3d3015a1002325c2d9131a18243798457132518de06d8637052a0c0419c463781b218dc06d437586c60dd231bc1bb05b21b84123829f06720b8c43482770c23007c325448d918a268c40c43af8c6e01020ddc59505b21b8206cc0d903762232155c5a10b8a180a06cc0d901b6008440288c7061106ee06c80db01df0c0440240d981de1d042ca824701b21b3406d802101161dfc1d782c10eb221b40dd87ab077a0ee426f86090f761fc40c9865505c622c412d897103f203d415789070f5d06ee0c983bb077a115c49783ed07a215b41e9834b04461e9c29287af01ea046c03784150af613da077c2ab11420aac0dd80d901b6008445e82c101b60cfc304886701b20084361808b10da064c3088033005e03bc29f8763091a022c43681930ec2203e27384f2891b1b0c045886d005e064c0fc8755045201343b0848d095a203a114c1ad045103be2d685950bca124c3aa87630ec2203c1c7848d03fe03bc0ec811b009a01bc0a4480f89ce03dc08d807500de11244078579009a13d40d681c706d6141232ac08b0b5a091c47b82770bce254c491818b042206a432a865307da1a6c008861b8c36000a45ec8bd1132231e0178610917b0b8c25f8867058216b42ca85e7076e091c3f8895304ee23dc361808b124621b432a89948557036c01082ab117a22c40fa89708377036406d802103760b04361875f0116115c086892f07da064c2b6834b134a088a450c2c10e6d06ee15588a10d821d1c45e808b037522864ab88bc8557193443440d981b6008406c82ab111b0b043ac42ab87720ef4155887b89b6109c3c842ab8b960a7c1a08339060e183206cc0db01b219a2077c0ef05560132433c2c10ecd203e25681488fe30bf413c812f12a50aae0ec80f7071d088e22b85d08377064c08640d981b6008406c413f85821d8206cc1bb0d2a226414f83410556088c30880330fe201340a3813f0286046c06c888d05821d523f8c29f043e07fc0cf88cf004a1e62111c611006607ec111804d028e04fc08d81cd01b3009406c83cf09b5088e11181c48c23047403881208557172c3064219897e18320ddc69510d1043622b892681b7043410c82ab01b61dbc244831500d6095c46888a10af204dc43281bb05150c5603588668433043424482190ede00841558933023a03c411f88a084331224155821901b61dbc18a86108557122446382d90dca203c06d876f04ae1fc422b87750fe6075c07a82aa8fe3036c3f886c505b21b9446382570ede26b40c9887b0a4a25ac3be85c5022925ae2d685d0918f122440781390fe21b1416c86e501b61dbc18b83130efa01343f985ad00c61dd422b89ad032626aa407c0db0ede008416c86e5101e122412b89b5117a22c401981f5071e03e415548bd90f622f4458480f81b61dbc010848906260c54026864d805e22c230bc0030336185c34c864c8fe3122440780db021a095c3b788d502ea05ac22b88d1009a16ac2e485c703ae0e3c01987f0901f04343b78021101e231c45e89b6901f036c3b7802106260c5440740db81b6043206fc19f09f1036e39c825d01b60a8424486c50ede008406f896b126622c43b78933011621b40c9897f0406075c3f9877508ae26fe1f6834b09f21dda4bfc76f03e60ac407c848d0eed25ae362808b0ede0084436819310f6149445e81fd1162075c3f98775126b115c4bf892e917b00cc4b548b181ea047243dc1ff11fe076c1c7868b84b60aa607a85c9055d037e3b780210552086406f42a985c61b14154814b0116091c2ca8277034a24d2154c6c505c6022c12385950ede1db43548021124609dc13c886d0156064c45e8033005e22e43be85ad0bce254c24982a908ae1952154c5d107d214941e881ff054e0aa40ed887a8cab08440c5845309461a2c34b86550351036e39c80db09121dbc4588933137e01ac0b588a0926700cc0f88932937f00844dbc093024122c64588488934702a40d2827a91631dbc458817502d601344c2c1d712e303d415848c7918e1a544b8803303ea24ca4b8c9a3023922c63b780210d2a255c4588033118e22c44b5c1f91267096c15882ad01f22612458c11d116207f2463c205005e231a492c5c70559231e0ff88ff03ae076c12d804d071e03c404980b707c6020206dc0db0042122410c876f01bf037c308c23f0099123629b852f071d037e09c813f023a00cc0f8825b124a0aca06dc4890e72036c3b785cb01be05e40ba88b90c21037e39c80db0ede00842e580df1172183a06fc02f12a222f4041819310d9036e01080df091a12fc06d8488891b123417185950ede1dd41608751118e052c0ba84cb11721df42d685e70ab21742463c2e30b2a091c3ba8277034a123416087510ede00841f28957117a00bc45c877d0b5a254c24c85d10ee614943bc8777118a231a45ec11d054e07f206fc2e3048e16543b7802105821d4413b82790152037c0c9895710da096c0ba808301ea02042c188bc891b008422b82c10ea2123406dc8d50eea0b8c2ca876f01b6124c0a389530efa0c64407c04d0d2b024c4a840db89ba137c21380db12a2048401983ce891b008446a82e3048e165413b895701bf06940e2402185ae))) (q (q (ReplayFast.packedGroup 6 0x115c2634ac78aea100a562c0890c35135e2cc8505034a1a6209dc1370276135a561c5450a8220b2560c3d3157f022c49744d789ae0a12483c9070bb92af603784109577157c4db85b30bcd2ae600480d4956f06741334ab585060b8c2b24ab386b213c2558c6310c5a00aa554c5b315512abe1e983fe955b0bbc116832c95570f641f84aa98b6a20b2553c09f04d12a9600d822b03852a8e275858c954311bc1f94a9f8b6a17924dbc3c7136d19c61a786250ce12a762de8a9b88de176a4d2c9a50e012a660bd8490952f2a5c2ed85df0b7a2a4254bc75908e6121c548838f152b16ec2ec47ff952a269429887fe952b17642ef85bb0fff1d643ff4a9382b2033a548c7590a5a14cc1c74a8f89ce1412546c0a9092624a2545c1a112912a2621283f4950f0b34542c2bb0e3929be15d8a6e950708740f0411584b60452540c5b70ec929fe12382ed04f122560ce88f08c5f095c44a402d805a18bc3194a7d8cea19fa53dc0cf12ba131a53cc57f0b1213fa415c82b074625c253bc56f0bcd239614a830905060a140d888e494eb0944148828694e7093c30d4a7186aa13d42c383f494df0b34169871d13861b8a536c59709321792535c25504d129a64e186dc94cf03141f0887694cb02641364a63878e058444b4a6181060faa52fc3e314bb09542c64a5b806e048252cc79706c61f2252bc0990ded2956120863a94a71d8446287548247048c09784c685e7093405582f294a3022430e4a4f8d3e1b9c4164a27895e289a50cc66f143227cc4164a4d8156033a525c25504cd29260d18266944b289419c4a4785760b0438f4a4585ea179a521c3d507cd29062a385e6947f124c28f8602947b15042f34a3b81321bca51cc461146f14a42e84a35851a094450782670346026436e4a3387620ed42624a31868e0d0c1f34a2f91ee1a92516c9e3140620b2515c7ad0f0e1acc4164a299202176a513c41d09b923262d188c8944b18ec18442f385e609e2511c7b7071d28863d1838e943f164c2f64a1d8b7616f44ed4a1b8b2a1c6a50cc2fd05f618ca44ec6cd1139285e21983e9142b0e5c23345438c36187431985430cfd284e1a4824d0e75284622684c68027005400980d2941f09441468268941b181c30587d8907320e43be4a0b872a0e4c1f64a0987620ed4264468787861154262439787d20e5c1f544678c421a1c2334685886618c41d786850d1a128c1e9885707d20e5c23346538c36194a503c10507d1281621984a294070d1c1a183ea94031cd4303871e93ff1c644fec7df13f714d42ee49f9829e04bc067443387aa10cc1f442f98b6e04bc17c439f824a049c2f44169873e05a24fbc3b7076a17921a4c347069215da4fac5b7093a0be217bc5b705ee27ce2a285e693e314fc28049ef85ce17a24f6c2e3067127ae264855f0ac927a61ea844d07d10be617c85e893cf16ec29685dc93cb1dbc1c749e3802a004c06849e185de0bc431149df8a6614b44ed49dd8b6e0b9c4e349db8e4e0e3a4ecc06f050d275e0b181570de527563a0838e93a7021c22c83e893a301ec2c649cf8b6e271a4e6c25104cd272e27f8505044a154a4e4c44d08aa1a0a4e3c59711492716311867506c124e624b849d105910d649c841481d717a421a80ea934b1d644d249c384aa270604c8268936f0f0c416485181d6214405949ab8b0e102a4d2c5db0bbe16ec2de8539071d265634684a29327263436e82b70dc5264627a84f3074a0d624c6c2b9059e1c024c5c59904ed25fe2ce854909fd25c62c183f292b31e143d486b10c3d1a4e313869292af1524275852289b7138c2fa84da8cd308f4334493d84b626741c749338b921122494c40d081e168c1b348f989d21632475c3a9074a0fda46fc5c901fe0aba46ec5c5055921762e2885c91b708e4120886690e715fc43948a184b60f7405b80fb0101219e434804d01e20ac2415c58307e9204e2c583f68d37091c13c4699848e09da281c5030af6141a34bc7a303b60e3a348c5a510251a3e376882a8d13166c433466b8b7a22821b2c3bb06c90d9e1dd836686c30ecc1a283608c4b19ac31246678cd6199a32cc66b0cb1192633586488c8b19ac32240418d220102001c691000519f6348868e8cef1a4433b464f8d2e193a320c6970c8119d634b86748cdf1a6c33e461b8d36186a330c69b0cdd18f634d86608c731a6c31e462f8d3618ba318c6990c6118d634c8688808318e402046318c620102311c6350081000e31180028c4b18940014813851e204a449c2971125236600a892891a7167447548d184ae23423f5c59b0fd5231e1df88dc9187172446f48a38092228a314c0130c5122f62d188da91430f6c49e48618a6223e2419c25711851fc612688d28cab0a4c430464b804a20ca058c015016106a600b81a8869f0d0c1a744a7876a129a251c3b5094512961da84a4803b004c00e436180320d8205ac015016902ce00a80b285570c5c155421b877e086a1e7c3b9079d0f361dc83cc8c6f08740d94551877e154225dc3bd0975154e1df85528aab0efc2aa44b9877a12e225ec3bd09791236110895881b70ef446c40d981b2036c4d441bb833e1d82077c0250f3d036e06c80db05b21bb206dc0db01de03640dd863701b60b64370864b05b2036437d86370d76022c4368193091a25ac1f6852506962642246c2470fe2) (ReplayFast.packedGroup 6 0x2dba5bfcae3055d10d61dd83bd077e10d25bec3bd077e0b8c17a8b5b0f752dee14d891e96f3210c3d14b7780ee0a025bac52503d9281e24c85ec8207040c5034b7384a624725b8c0b9050d2d8e5b18b6f965e1eca148c251052209a25b6c25300960e2c0f082ac96d7068c4a24b6993561422313c1650c4d2d9e0ce8948968709345a14a0f814a283a566c59f15992d8e2ca8b6296cb0a3c44a4b638f6606bc3a0498b848e0bb44c54b6186aa0dc25afc253013a09b256dc59d15b510d62d1843496bb182c0bf847f09bd2d6e30385fe96b304b40674b578f82022c36a456b8ade09da13ec09f04dd09d613e856b04e92d5601087708fdb0f4c3f64b538b8e17142a9495d92ba17a230dca310c352d461668738969f16fc4144b4b96960cb25a6c24712452d2e0b188910d7d2d261a8848307e12d1e2ec83a90bb52d1608d811f00c600da5a1c2f51315258e1c389629683094c1344b3f8a6a16f42ee498184a6260249cc5590a8a132c262816112712cf62df89e70bba14cc4ea48dd860e237259dc303056128a623f8a28967303e408e4b3788ae0fb259ac5e904261792599c0f9055d249628d892492fb0f844be4295852a0a1253fc59914fd27c60d289f0966303e44994abb8b0e13c21d8c3b1157528662cc8a18942f280c50b4b2f87760efc2814b0d9406187a50cc9f714312a5e1d88a968d0b0ed43424a17876a285a2a1c3b70a852c262cb8b0895870edc56149b7876226da3f4c59b0fd1127e1da849e92730ed449c40c78526031a49dc293127526f614989bc949f1bac5274add858a2b72469c60711a5237e2e488de863b168418e490389ce240a451c0431145244e2d38912941b169c5864839941a20e24abc5c112ad25fe275897e965b1c2c1c74b2b8eb20e3a450c0971141256e2e3895a96530e9c01a4b278af20452592c2cd059227fc3f24b2383ae0ab2590c1db05652c7e29885d8963b02b45494b1b8f760e3a54bc561152d2c661ce83ce95c70c0c0f082b291bf03fc12d838d11be2b8c1594b1780be01742b14b158af613ca573c1af0b4a2a3a568c24315a1214e18082570505031e2d281af06c6214c28282430476031a429c1af10a616242bd81af15cd23861aa88e0937b26f454c8308900f14b42ec44e589ca15c440384f4818f16240634655808a009c32a40c78612031c0264b13890e177a588c3f7161f026c36f49bd937a0cea586c3e1018a1052585c0f5023d2c2624c89c70ada0ffa0a1c28702860a0a583c6d90d7e0b343624b058b5a1792581c5c5062e17ea57bc38715ed2c061fa83f307460d6a57fc255013209aa18ec1ab063a0a0a57ec3dd00de0fda57dc1af050d2be657c8733057a1c5a57cc2c1058a1bf2573c2830396008c184493b84ae0c04142828303562b9c11e8243009a219c09e893b03c12bde1c6848a95eb026437a4a4b8b7e292a579c9c30dc12bc622585da95df14fc2814aed8ee608c43874aeb8ee208c43864ae98eee08c43894ae783c60ce2572c09d07e52b8e10f81e095c30c0419d4adb877e0ef42fc4ad18046073254bc9b70abe144a1fcc0a1084a0fe252dc4ab0b8617f2529c2d905961dea489c2591225292e12982ae93771bb41c749998b220bb42f448ef826a23ba283c5a306c6141a4adc5bf0b92288a479c535104d239612a829b109921c61f1807108911a9e49585d08513114424b84c6817b0a7c121823b0612013405e82888437167410d4337853e08f443843338b4a239210dc54f061e17ea0f1c17b137501a603485930b2a1d8c3ae8737035e294a034c0690ec106e63ac84730435030e0dc837280d301a40f187650ec6030c38e889b037714d40cf880e81871d8c27381a1110a2b7c4c940698ec61d440f1876500d206940d681af0e6e030c38e869905c61d840dd819f036a06dc380833905aa1b8c0b6817b11e506ee27384f30eaa13d429a852d0a662a44440834b0e0216f43ad82d507c61b8c54b847301ee182c30384490aa622343ae84bd10ae010c0b6833280d31d44034871d0187030c14c8a4a818706843b040698ea2078c3b281bb0e020b5437180c30d4e182c303875f0ece294c3aa87610eba26642738881101e13d4568875b0a6617541a581c50392215c03483370667020c52d40c38eb2064c353860b0c0e1d7c3b38a530eaa1d744cc8ad115b6072c11d8243066e0ccc02680c30e6e21b44ad80830d8602de05b80dc81871694061828895b72b443ac802500461b0c4ad87370b4a0c244d94ad185260a7c39b86c312b702b4568856d08011a9e54b8760837706ec3a8823d03ca078c3b286a70eae07140e38293053e006c39b86c3048e256c13d827901a6034410782e302960494042833f05be182c332875f02c20eba4adc23d038a0a7c36182930e6e02b4529875c83c72b843b087630eaa1d4456e8701033e22043ad823d09ce203c27a852f0696256c0d681e303fa2b6c3a887591352036401789ba92b7067c440875b047a21140e288c5004a0a643ae86c312b61c72570c76105a60b4454386e30e02068c56fc25514c92b7616b8adb8e3a2b6614c8ad78342292a4b6c17712d9086e243838e82770c342d0833d067604ec10d4ad580b6015c2644ad38a82158a568c59908021014536857506be14fc13d81a50a061d8a567c0ad01a604944914acd895e2b2e1f0840a9593)) (q (ReplayFast.packedGroup 6 0xf842c6493d86c62b3249dc7e105b21bda477c357071d236e3038828913f095c44f486b8b8a21aa468c2cd056a1c9c3b288a910d7095c2c643b982c610641ec858f06aa0ee41fa844b010629ea09dc13b10d522e63df847f0ddd229e3ec847f0df522662398a20912f10e42fc4893847e1e8a444c07d0891031e1ec83b880930124063485f8092217a43dc049144921a602488ee817b012405e4867809224ea432c0491379078e02481e286670124199438f80920e3a418c0491279197e024865e8ffb012446d47f38092219a184c04906110c5602483148f77012445c47b7809222623d9c04911251ebe02488648f5701243fe47a7809222223d1c04911a11e4602488688d230124348404d809201323b7c0490fe51d663f08741859a1de2393cb510e991c2e239853116351bb638c86cd85ae1f92355c6e10b361bc22acc88f0ef60b5c38144cd94a61be416686e4881b251c3f243bf8092267c1c743bd811624321ddc4e713ce272a1dcc4190fcd0e561ef8b308717279c54143898e9a1d0c24286e087071c344fd87c086e3131c1ca84c8866f1f1437c848308e2288a0dec48508de12044dd41998152030e12b828680932d8c024404b84a2245a024c1bd0e4e030c3b7837100921d6415b870b033a0ae456f86ec80930e240cc87b70706256c2ee85db066e0eec14e86cd03321edc129838312b61dbc3a0838b0e1614ec11881a104da020c02487bb0c0a1eac0b1832d019e0b8c05683b90f4d01260cc838312b6012c024838b0bc20c8c20682ac8777094c1c58383112a0eea1c4c1990f6e0e2c1c1828f04a22adc1c4875912b617741ddc267034214ea1c4c76f051e094455b83ba86e306f439380c30ede0e243ac837107770adc3854371818606f439383890eb21dbc1dd83bf06e21624122857f04a21d041728277034a15621b8c1bd0e4e067406183890eb213343d1844b0ede2adc136828f01061d044bc82e5049a1e9c13c837104ed0e2626687a3089606643db876f009601241de8383077e256c12986ab0e1622540ce8389051e25142ea808300e225e415787a710620c8a355c2310d550e260cc87b70706256c2ec82530712012c0248895033a2e441478945091601c430288a68d5706643db82530706256c0f28b6d05c60cb416786ed08fe1eac0b186cd0ca30a7455344cd83321edc24286ed0ede133415c8758899b06643db84850dda1dbc26682cf0e1513360ce8b5e837b19440de43b9877a0efc26641bd972606641c187a3037a1d644ad80c30ede1edc1e986ab07720f9a355c0c30ede0b24355870a8eff11fc30946ab869606643db87af033e14d427c43b988960b24385833793f61eba0dec0c3056a1dba061c1990f6e030c3dd85b90c0e2b6c3d940c3837a012c02485e101862e0c19240c3837a178406187a7066e1c9c17183010e821a6c34c8371815206941b843378332012c024838b07060a6419b832512b6094c44a826900e22b8a19bc3bb077a2832061cb8503321edc1de83b9066e2d74376860b0bc206f41dd804b00920e0c1df8271064a256c3d987af0f2229e406185db122e1e8c225872709b30f4c04683e8866f06f417187ab139e271c24c87590ada1ecc18084010e8202b436688e50e4e2e1c34c41bd837a15fc26c83370d9a1aac3d388970e4e2e243a085a9015a091c5c3827a8d572c540de433789b21eec0de8b89066d13660cc87b7077a0efc5ad43378e8206f419b87591702136219bc5790afe0e2c15682af066e10365418b6e866f0a7c0cc87b70cd20cdc0a581770f561bb403b840d0f4e1264263879108b200945bc440d87760ef43bf840c8ab314243d944358c4a19e21b8c4350f6506f65b783710e8206940de84d90eb106f61b88559037a18da2acc1990706256c1dd804b077e0ab42c484ff036513660cc87b7049a2df413b437185261ecc1dd83bf035e0a0c2c4850883331ecc0cc87bb0b3a06f63d783bb077e25820cccb8f0ede172c1dc83bd0bc2156430681bd030606643938b610f46008443d41bd8f5e17842e585590c1a2e3c3b78b610f460dc426c8b9708ca1bb45ca8b610f4615642f085cb0c1a0dc426c8b2f0f4e0f4c3c886cd171e1dbc1dd83b90d56022c16089050eb20d2c1b9801b01a202a4056874106020a040de833886e31ebc3c883bb07720dc41a58b610f462cbc3d383d30d9a2e3c3b7890510ae1c9c0418a8a972f1ebc2d68b8f0ede1744295870b047a036456c8726972b1c9c14c8b9496c31ebc5cb879107760ee45b04b978bc2172c2ac860d08421e425c5c23d01b115662ac872703331ebc5c7876f053206645c54b9583422bfa44bc9170f5d1dfe20f87908ab316b45ca82d90dda1aac2c88b8f0ede0b5c385823d01b20cec0a5817f05c61eac2f382230ab2225a355c5ad171e1dbc3bf86ab053e0a4c366874101160b6416b86ed0e1628e411e80d9029605fc06787ab0156088c53189e90a4e28625cac6510f452e4e3d38b2f8f5e2e2c58ac5a30f65194632887b281872cbc1dd83b9018519461dd83b90f5e2cbc3c880c386aa030c44041998342172c1c583830afe2c54524853c8007000c3288198971f2e3c3d74b91833a2b7a5c7c2bb059a0b4416987590e4e1c2c3768b8d81322daa5c5c3bb077e25843d94b898b4a1eca5c3c1a5165d2e163a08b838f6606bc5974b81834a) (ReplayFast.packedGroup 6 0x8dc11f82590286013233bc6770cad2b6e24c8aae938b0ecc4e24abf868a2c243c14a7d802a00644b286ae8c8b12644e38b09130e13142d985b506c20e4c53e40b185921c3c382870909320f4c50f83ff06c219cc33c8645157e131c1b8844d0cde16cc4e382f101612afe0a980b095471bc44ee86e294a70b343ce4a478c262d3a506c88f0e660b4437e49b391361c7415b86fc91cf14b430985d88f5f054c263458f950e224c39943758b7e176206bc0d706e9152e2df87a3012600bc0ba836c86eb05d43d740db87c2031404080db14190a562dd8aa282770dd45a485950e9604ec36b80c10a96163c473830d04b20a52473c3750b1e2d2409d86d70b2a1d2c2a580c1052e227c3b182b50ef10dd62ca88e706e9266e07a808091cf06bc473858f148e0304488c29712e5239e48885930276163c3688297035e239c18689b291cf164c488877311ce0c5c4b0c2b50eb9239e09d859312c21b421bac58f1222266c09d86c10e7a107c1b1802506ea25fc1bb839d13aa12cc473496181722582523c13b035e164c36886d5118a1b224dcc539040926ae42485d90bb614b437f8b2f05aa1b82488c59102761b6c2c987d11222268614b81af122525ce12c828692c30a5c0d78280891f170424740bd835e02f40e549578b8a045249ec18102e20132441c19f110503861a984f4817f038407380bf003e013249dc175009923ee0ed895691a3268459848918972180a385c1a506be2bba2ffc2cb05920c762ed8b470bb21bec385871884372244362413b8b1e04ec10d859512c218244688b490e9612bc18682930bfa17fc2c285c10639234610d813b12c218242ca858f15b612bc46888fb0e790c7618e855091f7107449e48d1835e0c3414989b90bf922a62dc86050bf1193640e87988bef10741b189ab0a09086e10d89730b22086c2a58b490276163c13888d10ef21d6415a86050ec60c5c459421b843617dc2ca87268bef164410d8911027618142ca8739059628a4370421b827616442c7827104361034468864d11260c5c2fb489384ba2db22fbc4cd0ab222a42fa84af04ba180c2a7876f0bee291c16680d911261d422fbc4cd0bee1dea454c4af082e0f6452980c5125119362c98773059a23ea10dc271027616442c785cb0436234430288fb11660c5c514840796b60b2c15a86e28437172c25f877d05960b2415a86fb114e1c643b388a90f4605f4326413b8b1e25842ca840704361d2c149813b12761f8209dc6070b7204ea10dc4070b2a164c10d87c90e8e01243cb43b98c0e16e42ed421b880e16541dc89610ad2163c5be874304362afc3a6421b877216542c78961080e2df43a186070b72086c18388bb10921d2210dc5b90c0e086c2ca899b0ad2163c2fe84b710be013419f817b13a61b825bec1af061a2de614989b296df1f3c160875c96c71f14160875a880f16542c984070faa1f243a381af0fa623143cb44078b2a25842c8858f11a2101c3bc874b05960ad437b8763129b0c5c08a48d184ba16042c185b90b8a23445b144078b2a258412e84070e4e253418b8b6d939e2d8e3bd8a470ea1273e16682b50ec925361dc85f5011613342b4894d125e1dea4a6c2cd0bef0ad408a87648beb1dc416687c4880f16544b080cb04ba172c47d894d080e0a8439c82cb05920ad437086ff0e6e1cf43dd802f047e0d8c011897f039a2cbc2fa4407877225844a6831716c2172c47d840712c206bc2c78363118a141c28285f70b0e273c20a4b618ee22d7e15a875a929b16544a6873905960ad437081150e6d2d764fd8748965f11cc24389d4929b25842e588fb07722534597840696b71d4415f86e4880f25842e588fb0ed60ad43cc81af12c2163c2738a8f00d22c54203886a965f06bc2c788c506c614142c4828b139f273c3bb48fb8b2623ec3b9494d8ee20b2c15a86ef022a1d6a2fac3e104b62c2c07a82b300de07dc46485f50bbd0ee65978961077216543a5894d0fc2163c49dc93b10ce0b043b1494d85260c3430385b911b6253437b8b5185aa1c5227bc52d09ed2d262c987cc965f165459783b916a21d242ca858f16921cf25a8c1af0526244a5a4c3d908320d8c1aa8abd07e92cbe1dc896115b7163c2c9899b035e0c3414982830b0a162c51287ca8773164c2ca83b90ef21dcc39c8a530ed50ee616683b894a71064533436987e60da41fb43b98772163c3bc85950e72164c3b983d912c21dec2dc8777144b139c12c858c91f7164c512468f89020e3a1dccadb07b216544b085910b1e0b2c16482b514a623ec1dc87d70d1e1c443af85b9090a0c5c12b85dd055e26d429c80f9071d23ee3f086f70e2a1d8c2dc8485062e21ac4fd89b509d90ee64b08adb077216541ec85910b1e23ec3cc4a5387b20f943a687370dc20e2437f85b90bba14e42988a5313a92c5618b8257051523ee15a84e711a216e42c6825904b61cda1dcc16305960f6420c83b906c623ec4bf808307e62b8e1f281bd066d0ee615a82c907b216542c7874b0e2a1d8c1dc8317136a13b443548fb87b2106447d887695b7164c4b08a258b1e266c3e687cf035e2892566c52d14f714cc1c74a258b720ad43ae831704ae28941574a7983560132529c4b31661289603b828a92c316444b087de939f02a41de49bd87b210645a449618b22164c3e8854b122206bc462879e928f)))) (q (q (ReplayFast.packedGroup 6 0xad43ad82cb13421bba0a1ca75109a02c430d81430ee61364372870b05ea26843a849838a6a2efc372808d1306211a5dfc535033e241c239848713ca16ec5ad461b8c3621341768a750162152c12e8b811342258230dc41f14ea02c416582b50c352df612e8ba513422df25dec3b7076a159230dc6e913421d52130c98b14fe0bb429a819f177a062c5cb8261120e112c09183ed0166004430d863e977b262c53f82ed172e091c131808f120e112c5198a310246054c05984970c7e190c30d81a7075e059419683b1099529d653a877105921c3253ac84d01962ef416481430ee612642f680af09b21aa43b6870b05ea0bec3a88b0114e91c2e24c870b0ef1239e15e82d50ea21b942df88af08e6121c47389e4977b213438182ed177a152c3874bbd883e1c1a426c0b10e722efc5de871b109a03bc39b85b70bd2124c24c8745053a02541f080bb01c600944944bbd81621ce41658bbd0dc22f0437f4bbf81622efc37f8bc30e362f1614e8255156d2f0e39c82cb0dc22f0615a89a10e6d2efe0588739177a1c6c42680ef0e6e16dc2f484990e8a107c39e484d853a094c4264bbd85921ce25ddc641016525764ae869a951b2a342f443498f1616b41a44bb9965a279c3894bb78e661cac2d6849913312ed624c82ed133215bc2d985b504ee1fac2b284c9042226da5d9c71705761c025d8cac31552179a5d7c5650bd216d45614bad87a602ca400c25b10012eae1298aa68e171a6456d870b0ac926862df809304b603d408a82b303b6075c4d08119023600cc5ca4ba984b603d4590838e9603112c22b8b0082a70bb45cb8565076e054a1f3c165045e0cb20a9c2ed0bd2235c2b285ab0ada16cc2da8277115e084422584c5098e0f9c1c981530d05257e122858b12be09e25d3c2ed12a62a044cc4b6986c60cc405485a304ea09e40d2856f11ae179c249853f16d12e8e04980c28d1f11bc347488589ce2212313c2d30e99054e0a98626973f25a42f34b97802a005c13a4b8f93ce160c2de8b7191de0fda580c77b156b16fc4574a75898e2e3c26240c384b602ec0614435886a0d82503c25b0185268609c832293370e4c1f3497381f229d240fc253103d210e29a837480bb01745cb46458a7e0694281454b87f62afc56d89c707660d842d985b50c8a19cc22a866e833303d408a8583010103be17682e70e6d030e1f0899a8163030c07780c30162152c39a82970331152e06180ef018602c43be82cb10861bea141c251052e152c0cc40c381860a0c2d28a068a970094051826b03420f74580428381861f6c12882970342099a0ccc0950172038a061c0c3035e0a5c05c85a512e5030e3ea829701861de44d081988187030c2a589a1052e24ec48880a9050524460d785a5122127be012879a8a97030c3ac8730818702c4061871f0ef226843b9876b004a210c37284d90ee202e42a54843852e2e7a2a5c025052e210a061c54b01862e8a141c499080215b414140c393422e0424c80c3156a095c4f7871c956b06bc2d2829716e1152e5d189a1052e152c39584990e5e06bc2d28259103a14fc55a454b835e169414b854b09320a0c2b68401015225ca2a5c9610a960b243874ba39746036a4a0c0a112812e9637a82cb0e5d2e8e058879b052e2e860128b9f8172024c0714b9d936616fc2ed8b470bb211cc29689df05922cb25cdc3d107fd2db615c8b6c97331f3c16986f092e312144b885dc972f01842644b89837a1bba508c49714212df615a87608183256c3d340b1816203043f14a7985720ad436f40c1818202c43ea40c1852203024eec82117121be2060c0b10ef2030405889dd084a1f0a4eec0b10f35030606080b10e6225d616687e092771cac16687ce90eb1b7c13fc2cd0df1035e0b5893a8183035c05480c1083e02c44ee87cc81af02c406d80d701820094058897505c60b9c3b18297050221d41b3817504fe03724bac0d70af2030420f80b10f121ec43e686450853112c457427f8af215fc13f82af021e2df206bc0c10162096406b436794f20a0206bc025052e036c06b8974818302c406080db8e620b2c37b40c181260f9421480c10b4e0d9c06d858b04ae1054249876313df16dc4f74b9588e60e3a5c4c45717112e4e59a84c7098a0e7c5c7c05f02cd2e264a98b878656131a1a2c345068e1e0c24c83fe970b121c58d4b83802a00642024b818e560b2c3784b7d8af222ba4cbc0f5132e01325b6c4070e392d6e309884896930b3c36f4b2f85961b7253ac473023502c62d280b1140f06bc05c8a7493bb126450f48a58f9e281c3e24291812a0a4226cc45909b106663b98499035e1694141856d0b6e10040cc8750816302c43ba877d052e050c3b98aef0ea216dc1414143883e1daa058c0b10e5a0a5c0d785a5056a050c3af40b18162030c39a8aef0e3a16dc17389dd114a1caa3ffc297035e169415c81430e39030e14b81af0b4a050c20340b181621cd43ff89dd01852bbe14b81af0b4a050a4eec41f0e451ffe212872281871cac14b81af0b4a1ca424c8a1f13ba02a4061871c850712640d785a5138e1794171853f0506162428040b1852e06bc2d282b50162050c3b340b1856a26840588aef165e163c4d986130ffd2cbe5778425148e294a577c297035e16945b081438172030a058c297035e169413880cb07ca10a401280b10396) (q (ReplayFast.packedGroup 6 0x1e2c35b87b50496002412f8193121a0b243a688ab05e20bbc45f84550fba063402787a314a61604070895a831b0bbc17889e115521904327819b031a02d41e98576917f0024265805b0c5122ae166874d032609745a5822b0fba22ac4ad853711fd22ae3ee82570f4618ec46387e10c3f16940d7881c8497022c0b180d5135a098c22a824a8417082c2f340db81b6187a43ac56d0b66285a3c0c0d5154a0cb230fc2b50ebe0b2438885bf16b61f4a2b5c0090c3d036e058825d05960b242b586bb0dba036c2258861174908260c5820911b1036e12e86ef077a02a404581631116131c4bc83d109262e0437488c901b515ae2b582b50f0201a2430c19f0ce314d4483424b8aea092c482800b0ce11e062258ab48ad70ad4058834310c2213443a82ed131615ac0b186d50f021b0a2b5c3b10ad521d615a80690b7e0b2443a870d16b61f0243ac3b110ea058c49b83bd011626b4265800912f20fb450580b50c7e19841a7487581621e0436a47af890e11cc5d447818b7e2d6c3c044f9921613e23c0c25d0f5d0d1e2da84970bd10d0e1a383430f0224143634861802a1ab41de869c909b16d424b8b870bd1030e2c185c90b8e2dc2058c0c30162103442640b1818602c4426cbc10e6920f61aa84f787ba0fd20a1c14312c902c6061877d01620b2c37d877d05920ad438c89a10ecd050e33983608187030c0a184f70ee9152e4f885e689ef1f5c16986f3059a1cb414e809f17a222fa0a1c0c302860e265e0872c828702c4061877505960b2415a86f30e2226843af40e389d213da061c0c30a961dcc24c80e3012e050c3b5883d07a20e241fa483d804a0ffc1af883d0eed1fae1ed8aa08c4f0844554414381c610940a1454b81c6025c06180e308360f641fa814307130d543bb41538a62076c43081ff047e00d20a1c76b0187038c061829d1049030e0a180b10186054c1c440c381c6050c2a5873305a61b7c05080c3150d152e0718143099a224c05080c287132edc38d41538e4e0b341c487ce8287038c0a1854b02a6028c14e826f04d206742c582531282264a0a9c1530dbe2db416785bf0dfa22bc23784810c4e276a2a5c54b01c6050c20d842501621cf43ca8bc102ba1a8c3908bb48a97038c0a1841b0a961b7c051829d16822a8a2a5c0e30286054e3098485014220a42ef85850b0616f42dd88eb0ca2276a0a1c54b0286038c16582c90fd622ac0a947eb8dba101c2df88af037a189e298861b8c260dd22a5c14301c6106c0a9c25d056a054c1c4c49905da091c47b8abf13162ed43f58b090aca059410889c482a72e04523875c828702c407183e5056a050c2df87368287172c1658389115d038e0a180e30ee21f1416986ef059a0b443948bcd0e19038e0a180b101c61dec5c9887481c7189c0a98b7d02a6038c2a58b9912761f3c14e809f04de0b440ce870e81c70fec0a982ed01962e5c42688e716d20a740ce8b9d04de009404180e3125e280c22b85750c35239e4e784cc909b032c4478a75141a239c01280e308ae09841688245154e1b72071c6f9013e02ec07141538e721d340a982d30dc1054e0a9874c8c4f21343138b7d0ef62e4e16c8bc296fb2e4c165845901960b4c13087330aea0a740ce8b7d07d12e4e16982cf0e2d189e313873896fb020c137484d909a21d65e1877b08ae16b437286a90eda032c4498b9309322e8c3b9484d909a21d45be8bcf17912f460ce826e979f152c5db8b99179b0a745d64bc98a962efe3e782d10e1d2df620f8a7516fa2e725d6c19d04f92e765b4819d04de027c3744b7d853a2da639986df17462a1a53aca750df20b4436e4a758f3a0b445d18bb291cf0a74506487584ba21d447389cf9746273a473c25d0a9624ea426c7390e9a1b840a9c153059a1c6c04f826f03421d220a9c29d059a1c6a0a1cbc1109a050c3b881530f021ab40588729176a0ad40ae875b0dde0b244d0870c82a72f043de8729056a1d6c1658ba30ddd050e0a9814317851c2e273888c8287054c42681430e160bd43a882e311ce1c0c53a808d10da064c4c1c9830eed29d62df81150dc9239e4738776917b13a429684f28e171c2c45e4a1d831606a245ec69b01521a6445e877292c32efc3bb48bd834a1de445e876a82a72f040a9426185da2e5c2a58a310c35054e426814304c2152c3958a7502a6116436f8a1d0e5d054e0a9872e8c370bb403083b104ee186c0ae82890ad70cb44b084ca82a70ec439086a305da28740a986df092e0574196820b0996179c4b0856a8c3709dc30d827894eb29d4176872102a6124c5b487308f5f184c5ce43b1893a1eba105c32d0996082c1d8496184120ec2130c84d01620984164854b12c21c3c4d08b8084c30fec42680b101962eb41308b7c80c30594196806109952eb64268bad1792262c0d288c517970b2438a4bc985921c4a5d6c2c90e0d050e0a18bad17821ca25d6c143175a2f0e41f884f0e3d2eb65d6884d02862f0c2a58bc50e552f1e04a826e97872eb45e2841f02861c8a50ec535033e241c2438a1d16b52eb64268143175a152c395870f173e0b3c378454b85da152a5d6c143083e29d65d68a7517830a744274bad8e462e7e12a865094eb2d2437e461b977a186c1f4856d175a179c3218211075d186e5de80b30c7e190c31c83af012208440078b9e828702c453a81430ee2) (ReplayFast.packedGroup 6 0x178419383e501b61cb438882d314762dac3e9426185ce0bb43af8b650e8d082e0af863282bb152c5a140078bc20c9c1f280db01620ec432b815d0d7e1a8c3908725000e058c327400782ba178419383e501b6195c39982e70e3a02c435f85bf08521c94351800682bb21342f0832707ca036c1d886570cfa057438581630026064c136858504c2021c5de87af0852082a426c67d02ba058c009808304c32ef450182608f5f058c0f4832c8e17058c009878b0f6a193e1968a1103d20984043864f0417082c45584ca84c3058c50882610c9f115432742619256082a0aec6570762064c2f0832707ca036c05886d902ba0984136844b0b0a22ba0aec3270bc202c433e815d0d3b026435d415d864e1784058869d0762064c1f280db02ba11641058261010624aa33ec3b10cfa213419385e10762195c33e82ed0f5e058c00988610b7e0a3c39f870a90c30a3c3a647af864e02c414786c08cfb064c47889cd01dd195e19385e101620f9406d867d0cae1afa33ec4570b5a1ebc0b1801304161ebc33e816300260bb422b828f0e7e001a426c28f01dd1ebe2e585e1064e02c436386bd05a60aec35d86c304a6026448a86d48cfb0ec40c988f114dd0ec62f0832707ca02c406d802b0cfa0ec417182ed05ce1ebc168874d0eca094414785a70f9e229424c80a913ba2c9c14245a7851e09442d380c505091ebe176884d02c6004c3d784570b5a27dc00347af85da1c5c3d7874d033a11641478aff0df1213636c86bd0d820b4c0ce828f15fe1aea363c2d10db10ec61d8816300261b1c2d68457041717a424b8a3104151b1e0b180130f161ed44308455089a193a1d8c6c70d3a1b642d684570446179c030884d0762260a3d7c1630026258233ec6bf0e66195e35187210e4a058c2d68457109a001c105c3b104150f9e33e86568653121c505402b80560f9c44e83290c7e0b3c388463f85721d7c2df8157010e033c06a86b10f5222bc22583e9125625e42ba83d513361d1c17680ab133209dc02c85e709460844349432980560f9c35887850f5222742e583290abe1d1c176862d02be053c31f86418c4e179c2f485478d0a08442a382770aea285a313c56f0ada21d413b83970c4e159231fc089019a09e413a856f049e179c10889588c5b1d1c176861b84620cb22afc251051e28ec13443c5942a24aa194c02b07ce02c4358889d0b961c44194874705da0bc43af85b7049a0bcc3f88b430bce17a449180a9034a08443e4819d06de057c066868486df124c358832d04560dbc136808301aa0164342436f8afe162c4af8415085e0dbc0e34329805622744cd871085e31bcc2df87af115d02d6119832c8057157c1f38163113a02c400989bf016a0ca401542ef81de08be37181d184a2186a0c4c251051e09a2015c4590896079417181630056062404180d500a2074404c899283130b9c17682e302c601a402781e50b7e094c0e882ad0bba00a402a8051124a13240698a8303c2126405480470312048437086f10b4e0a2a015c1631412115422c844b05de0bc417382e3005603541e2822e8c370a3c4e043c5800a2ac2015c2f105de18c4316844b05ce0b8c044802b045f01a40e8c5bf04a60ab42ee81cf16e902d64df83e70abe058c00982f105ce0bb45188a091422131c26584990c820f14117805b00aa035406980b50c7e19bc56281d103da149430d80688c83058c50482f105de131c24c82ed13c2190405a890d011218a406949bf8abe0b9c4df844b0c2626962ed85bf134926fe1f38163002625842af499b84a20a3c55b496182c62824003455f8abe0f9c0b1801310c228445de845908aa1b9c327486182c628445de8a3109960f0c327455f87ce036c0b18013065a28442af844b08aa08c45de864f0e0a21843c3455f82c60cb408085cb0462058c265832d177a22ac2af85e6915728c42b6899b0b6e16cc2da82e10cce1a0a44ec0db0e5a0f9c0b18a110e4a1c8435188bf0c9e0b9c38e85bf0e1710a4003c2f105da058c55684c7099612641e389e10c8202d406980cf000e18a2327c32d046622aa1cac47307290f9e06d80b10da61afc34e86c70c262584385844b08aa11342ed85df0b562274327853907ce1af24b0c2e305da0b9c36086c304ae16fc52585d90bb62d1c21f8925071d1c2e4b083e90ada0f4c2f386d10a7e1b5c36a870b0d91258604186d50d7e0684130c6bf04de09b4147824504c21b0206dc0db01621b143ba877112c2273c3bd808b0326115c2d682230a4a26fa4e7c0b10eea1b143bd808b0219260e2948ac292c3036c4e7877113061d4420382bd12c21c0a4c1c775160202c436287750116064c1f689f113d61b9416a89830e0527ae2df89eb115d273e06d8771148e1dd405886c50116098c12489ce948f036c0588771135a1b12505c5330bb927c61a5819301c61dda4f5c48708e627924e7cb010ea1262e2df85da8c9f179c32785e892832b5406948f78bb62d1c47b493b8b7e2ea2485c53103b607fa483c473167123de4cf848a91cf150428948bf88aa0f0c26548ab955a0cb45d8849d13d5193e24e8ac2849713a42794209890e066e29c85dc831b16fc3d789fa81b7036c2fa80db04ba02c410d82cd099a1564449808b0fae1e2c35b87b502c6243406a824b04be00240c682ed04ee2d2c02c8208831b058c04580d5059a))) (q (q (ReplayFast.packedGroup 6 0x6342f08003045e0a5c193834d08fe10cc4d085bf11be187a219c47f02f216fc16484330e5e0f2404989728867094c328434d831a08bc07e834d0dba101e37b81bb0de90d361648bc10dbd063607e86bb045e0d3435e818d0da90d3611780fd0d76000c23f85e10b7e0b2435f82530bba231c36b86d50d92139c0d0888d09ea09b4368834b0106215a143c4070dbd03f607e82b9059e0a1c4e743238ffe1c02143c6c3178a1c0211bc34d07d904ae095812911ae09e207ec2cb01f907ce36b86d503761af207ec0fd059e223c11740fd845e1afc12982cf0d7a16fc0808297000617841938433033a08dc0a982870bba14e40f9838f05660ab407e8322911f2f044c14433845e16fc00186bf0d7a0674485828713f61b5214bc297045e10cc44d82b50fff1d8c0dd876088670a5c219822f05221a564b089b2852f000c11784330ffe178444782c9052e1a5438386dd084e2e82447c43305222bbc398443388661b0c15a82b7115510ce11780030bc21ffc35d847f111e10cc36a831313ce154a132c2650dc102d60b280b4817b169405e49e184a629224e7c327139d236e2dc88da9273150449c495d827625721e2c5ad078902f614980bc8c9f210c3274153870e054a4eec5a5144900ae14e802a938b165c56d419984b606624a1c13b1285006600c89c4939f04045b649cd8b7e0aba435c5a110d527062398b3e8d3704ec34d469982761a622c7c3270b1d26fe2d08b14913f168444f448f8b3a123a13ec29b04f9266604c8b408d2b16fc4cc847f0d2a1e8a4ccc5bf1066095c28386f508f611ac29a89bb03b613a4159852300fe15542d2858c8fff0b2c16788ab05221ffc39849838dfa258639781bb0e61256600f81c291571afc4cd86bc911f16fc08a86ba8d2311fc23d846b0dba26d44dd461f97720ca438945078dea27ec36e43c993be1772143c47b0cf908be00184bf045e1adc3c587b512b20a1c04583c904c20b2c21bc3c50bd227e445543c9856a1d9400182e305da1d3412b82cb0df2128c054888f065626d449b8437003600cc283857910661e8c3b7823f079201b2283c28b035e1f82251c08b0656033a143c22f12b21ed43c586b70e66187c13082870e9a118c2fb8089094602b449187e90ade29cc25085e70a8a18ca251c6b70f161ed4399861f08c617dc0448261000612fc28380ab019a0cb455682310c6623641d7863d14e61a341708277054616dc0c88ba70aee0f5425145078fc21f3c2d18275034a141a320ca7304f1118e1308003097e055c043895f155a02b405583af0d1a28142f48baf08c624aa2fbc261000612fc320814f14990a1e117861f0bc2094414787e1035e169414380a90a0e25941af86908a0f1f8400187cf0bee159429f85070f3917de3e787e1092617dc3ce495f82ae021c067461f85c60b9c17687650e9a2184129861e92b308bc00183270db22564399888f099a257c4494959845e1b6414e895913861be24acc2cf178a1c5a326c29d178d187e00687e0845f0b34117449f846e0132219c6d70c3e1b52117c5ad12b208bc4fb89530bce28e429f85410a8a0984219808912c21c843518731093e1cac32681a5035e1c6c13a8277049e2362326c5a30a0e19324b0c2bb00d20b444b08841834221024b0c22f12b216b44a98a390bce15042a2826113ee10cc0418944886727e42198a2c84c3057c05a422f85ce0b4c13080ef045e1c72130c2d105a60bb417182610e361cc4397872304ae06bc2d28ae7118a0a2c1af872b01522592130c9610e920684130496184a60a3c5b2800d0e292566169895905a2258419382bb0b1e2ecc5e686e292c30b4400182d312b61b7c37e895f82f2024c2a3495b853a2eac44a86dc92b3256415d86c292b30b4c35d86bf04a61b5448cc1a114c90f162d985b5078922ae2f385e90a8a1a121e2c56d078910a62148762914b172440047ab8a6a1eac441489d8a6e14bc4ed420b829e082a1f3c3e7035121d62998b2c8c9f16fc31f864e909b16fc31f85db0bb22d1c37a846b059e0e3c29887128f5f264c38587af0bb6195c2ec47af8b7616f44dd470b88f614e42ef462d8c7e2d24316467d88d60e3a32bc53108d626ea327c5d90bb62d1c296846b13760b3c596462d8dfa0a8c2df8375134a2d1c298862c8c7f11fc4c5462d88d6276a132c25304c218b413285c901f211b408d817d0f4d18b637086ff04c209941d88627961600cc1b7442984a61bdc21487148af7026437c455f972e1a922a5c76f0239151e07a83b1023510de4ad8b33144510a652b80f507622c2c08d8033005e1e9c2e4836e876311b423e836f97520bc62e3838e84c32b7c37041a3834603b652b826e816315ec291402b8dea2eb4389400d8b4a2462003c43701d9000e0038003001a0adc3af400d800e0c9c2f080b10da6000c00683e501b61cb413087d70056064c17881010f0a1ac43d4825311e209b414780830e8e18b40a7815f0c4e26642a385e685e30b3c379426185a2000a006c0070bc20c9c1f280db0e5a0b9c176875f0e8e0a3c00687d70056064c478400d85a6157a001c0070bc20c9c1f280db0e5a02c436987850d621c440ce826107621f5c015899b0c7e1d1c178875f0b6e09343f88b4305e6179c2f48923015206940c582110f92000c1b7800d02be1a121d8c00707620aec3af43b1800e) (ReplayFast.packedGroup 6 0x11644f488210996129c02d8692944b1f3c2cf8a250c05299624984af10421f5a52bc0fb0f9e1ccc17185a701f60b8c3a682e512ae1d92529c5150a72276a526c9df0e5d10f62fd85db087a291e5a385d90a2a0e3a521c253055a0aa428f822103c228c6104838e850b03ec1718733146209c42d0828512be218637c886113850a161288271015221841424a3181f61d341728765015a0b8c4af89570df128b63028a2887ab0f541f448c78dfe10a6214874a8cbb1be423e87d68c47231c38d457189660e520e9c25504d90106020865d0c4618ac06a857103a6000400e4a0385c61ffa2b8c3af0d1a27a406a8a03094e1324314800b07d615b42b88a968cfb094c3e78605168e17642ed82ad0a3619f2512c55106630cc43ce4a158d62058c00949858b7217143b240fb8006261407d87350006172c193840c942717142c74a0b84ae118a092c12516b1231e398872f0e46231c5734a098b3a1cc24c2c0fb059a0b4c36f8a870f070b8c4ab456794e6159c2bb46158f4a1e0a0d1c25104e213b41478a0b03461f6a07dc2bb00d203ec171861491571ea4355c1631411185600187b90b8a045416986ea894b164c55740fb84a6000c16982d101f6171438c86fb013224543ef40fb85a60b8c0018a1313220b4c07d859d0ded03ee07d82e3097e0cac2e583271592124c25245af833a09b2252c6150bf903ee16882d305c6000c07d85c5142a1f6438c86fb130a1dba07dc2d305c6000c509825305c60abc16980fb022a1b8403b8a2481f7094c17182ad055e0b44169832b000609c417482eb00ee2644373869f0dba1bcc0ed81d7145a1bc435583d3015a03ec026804f075e1a3450f84a5115616bc00580d2945b167c25786030aa2187619886e88b5f0ebc31186330d1a187453984a50ace16bc2bb4a25851e227a4c8c2e3022920b64c887988f071e0c357882c942b17142e385c90fb21c6437d8b1b08fa22c601988b09427045437d4a118a3e2a0a2b3c567032209ea11bc089046d282e37f84ed0e2927de4fb85ad0f691a165de8a030b220f1434285e890b3171c42c49f98b8e2c82060c11f023600cc01780c093e702640cc49f1832626b24f5c257055126862c3857d114926362f385e904221a12460cbb305a2230234ec3a706b103be19386d9160e03bc169869c919716ec1c748c78e620d8c39548ab88a6290a44dc0030f810fc61f8888f86a20e3a42cc51b05651d4e12689228d23094c404454b8066152a323c5c911dd157e056855e82bb16640ae464581360fca2fbc5b7151a1fc22afcac712450c8e05683230c8a09d221bc3550867216443742ef8b7e1772173c5bf13f50a06241847106dd03be15d82d10d862dac35e400381fa03bc001808b059610da001c0ef000603ac07e871d0b6e164439885e7057214fc21b8281019a1fc438d85a5035e2074397428181d6000c07785910e3a16dc21985e681df000c1738068800703ac0f980fd01de164400182ef086e020c04586df08fe260c2df8231065a052c4b9828085df164407e800301de07cc2df82e305da0bbc04582c90656033c054855f0dfe1b8423f8b5c8abf16fc12b869108c61c544fd87da88c716940d7828a85df03ac0f98591000603bc36f847f0b7e0b8c176871b04ae0aa4140c3c90e5d03be16580eb03e60b3c4c140eb850203bc1778437010606242af859101fa0a040f980ef05de10dc04181890c8e022413085cb08c608b411880eb0bed191e3a985b7142503ae04480830b222ef412e884104da091413b827911b202ac0c786330c8e18f417085b701d60a922fbc231031217da231c08305de062419680cd08c60adc3f885f78dfe2e443704463977a1d4c447873685df0b9c17744338aba0cb2077c2810b2203f40ab80870572004c5018757131a266c07784630e6d0a061298433050210dc0418b4104da0a3c0d087870abe07cc1298433050210dc041826d0342067407e80890b22000c19385f715d20cb22fbc083177a052c06685f7111f09e4539856f13e6082a2fbcb41051e1b8407a847f023510de07e89e3140603f42c88261177a000c25f81f30b9610da140c433050207cc129859100060b8c17684ed0dc211fc1548b3d0e9113b6147800c88670a040f982530b2203f40ab808712be004c50180a909da2ef41968463046210cc14785a515f50cc620e833089db0bb40f982e30ca20a0416784338dfe10a60dd8748850307cc12982a30b2203f400185cb08660a045de84ed051e1d2c5cb87890dee10a42fb847f0462020c196814b12a913b652b8268850316fc12985e105c60bb452584ed0ffe1b8403b847f050217723ffc0c50ffd13b62df8253055a292c03f86510dc216a423f82a9103e2cf429084ec8ca3094c525828f00e209a2219c59101fa055c0438013140610cc1768bbd08c510ce07e81570ca210cc07e895f0152094c171874b0fff0a3c465443381fa055c2198651865a08c43a5899b0e2910ce0f985bf04a60b8c15680fd0b22257c054808700060b3c14085dd089611ec2358979071e076c38742818b7e094c15689250e96266c1478a8305010d360ce89448647166453b8922845f12a41ca41f38b2208ba0c6c0c5140d03f62c8818d01fa08bc14b834d03e62e7c4c182b5064507ce117818d03e60d360f282b713662f043614297864e1aec5e08286831b)) (q (ReplayFast.packedGroup 6 0x43c4fc40c980ca0324236825308fa0e3c2258957177e0c5c4bc808304da068407a82b30a3e17e4249868909b61c4a064c46d04a611f41c784af0bf214744a340658192099408083e50196255c18c83170ede1eec032842b0796137c2498bbf0d1203ec26dc2d10e9901963dd83190ede019426d40c991660c64257876f0f76137c032c06501320482040c0f5022a020418d80c88763171407a83b1022a0dbc18c854a8b1312ac23689a11661157e1ef84b3081d0f3e116862886570c5403381ca844f21e42cf88b5095e0cac09c88a9044e0c821dfc24704921cda195c8b5095e289c3fd84df07420f3a172c59b0abd099604c854712ae0c643b741a38f3a23143ee40fb8dc209944e1402d833a15ec1364005805a000c07d81a30fca24040028087059e0e4438c81d18a6a1f7a002c1a3000600b419580fb0fca240417186fb000a1cd404582c9056a0e4406787190ece14c429c80ad163627ac3a740058346000c37d81d1000603ec0d187e512020b942ee847f00090e462ee822f889625e2016c1a300060e4439a832701f61f941df802d0baa1f4448082b50ece0b2c16486fb0e3222bc2988539045e2c6a1c8c00301f6068c3f283bf005a175448083910df60b3c4ff43918006068c01687d105c6169c172c1a3000603ec3f2890105c61d3c172876704a60aa44928b1b06521f7a016c3bf0346000c07d87e512020c9c0168735059617743bf86fa805b000c17181a301f61f944808589097e0efc1938612800b068c001844b065603ec3f289010f721ae417183e50e9e0b9417482eb0ece292c129899f01d2045437d848b010e0b3c083839101aa0144002802c8b1317743ec858908d611ec15c82cf16361d9c4c087188b1712fc3094589914e17721dfc1a30006162407d87e512020b8c2c5873505920ad42ed8b470bb21c643b3853104ae0efa18ec2b705720c722c5c1a300060b8c2c485a70fa1162600181a30e9e0b943b380fb0fca240417183e50b1616242ff87348b13094c52588f701f22d1c2c485d88b17068c001874f05ca1d9c07d87e50c7e1bec17189010b160b2c39a458b84a6176c5a385d908d616264928b1a894721f4299888683470cac0d1424581c61f6a0d1c1a30116128c17182cb056a033c05480ad048a01a450589570ded09160d1808b12f2112c1648003048a24045ae86fe8ae30ecc1da84a489470cac00182451202068c12e84a3056a2e044c8875c8947068c04582cb056a128c03482e3019e02a43c186e114161bda251c58903460ad416482cb05c6000c1228901116a167c04580fb07ca032c17482eb1156128c054886d126e002434980690ae2188c2c58629078e2b5426584930896103c20a861f13f610bc1b187da8c470bac17482e30c4622b2349c629078e132c22585068c470ab40788629009e2b542498603044201322c4c2e30006091448088b503460b2c15a86f312ae1d7a142c2090ae224ea122c1a304ba284c07d82450346022c17183270656224c06780a914161f82122c1a3064e133407d874d05ca26443b241a38c46068c1228a790dbe1c7414282570e3602b44af42858346091436f82cf0dfa29e438e862307a6000c142890105c60ab415781db03ae01dc4af89d3015a1cb438d86050b42282c2a885fa848b068c142869503461a4c311857f0b2609142c483d304ae1c6c05687ef04f60d7c0d285050e611a4e0d182850d2a000c171828512021a4c154862307f60abc07884b903461cb4195800312020aa41568a09144a180c2ee851f0442294c0f04693850a000c51641a38346094c1288a030346094441041a3850a188c0d1869305461abc4cd89928d270b8c34983d313a61b8c1718a4b00e209b40d086f48d271a4c15182b90de618143d74693800624043ff86f3059e257c05686928fff18142ed85d9168e112c2358979010e1b8c20989ba8347068c2d0859d10c20b943a541a3850a188c00182e3020220843ff82b703451ffe171890107f628b43ff806890430a1443082b705ca231a3ffca4b01e20aa444846938e22266c3a3467d878e132a311c003050a240419582e30cfa1c94351872b116a1cb43ff862314f21b7c38e808708b2095c38d82e905d627a441084cb094e0f1c34946238cfa28fc1728622947f19f417189570e391ffe33e87ff0c4528a615b8982944b112c24384c7147e276a3ffc67d05c60a14001890105ca1c7439582ad0b3e1cc4391872f06c62584273848d09fd19f63ff867d04a60944501c6af00d119f63ff867d14061bc41678a249407280c33ec7ff0cfa1abe15c82e50dc119f603482e3050a000c07d867d0ffe0cac52580e914521abc3d287c90e8a1bc417482eb010e116406a810713d2290c4104a29850a1ffc5144a43894e01443494a298b3e0b8c001890114960ab45218a29033a01c41364a298e0e1c5451487129487079416786f70dd21bd4514c363118a139c50884fe8fff0a1443082b705ca1ffc12888c68fff0b8c46387ff144b266c38747ff8ffe231a448ca43112121863c180688cfb240430288b5145219f437882b90eb90a1614280fb0e6628944c282b905ca2182512c0fb0f9e295c37c82b90eca0b8c39982530ffe03ec3e78a570df20b3c38b82b90eca0b8c3998253055a075c0ed82af010e1ed435b832b00061d3403b82e905d603545328a250fae) (ReplayFast.packedGroup 6 0x54e1e9843507fd02be20083ff015e00620a0c8c10ef61c0c1628750821f04bc34d401380261c4a040c11b01021e9a066c0050f8a0b4438640c9815a1f3a020c3db071d00c6297824a805b067c071401d890611c41c7401383421a42002c00300260c9c00e8735081a0b2c1648719056a1d9c48086fb000a1e8c11f802d03a218ea016c19f0fbd00160098003003a1cd4193840d12020b2c00281630059001600e832701960a8400180130e9e1cd4045800504c900b64538b24803b000c009801d0ece0aec3f28901063a0c9c3098003002600743b382bb0fca240415b871905721bec23f89fc803b004c00182a3003a1bec1678719005a266c00180130fb2055c002832d059e021c020874e805b004c001801d0df60b3c38c800505a61f940ab819d02a60cb4115815f163611ac17387de803b000c009801d0026000c0028719005a1f640b1861a805b004c0018719005a1f94002847f04620cb40a580c8805b000c00982d10e32007604c8b6b0fbd004e193801d002600b44e78286805b00740098003005a240401889d71326033415c8406819b264c0f280050ebe1b8c043832d019a0502018c9930c0a1c2c3d785db0bb20ae423585311655004e00e8013005a01a415a8a288027004c00e8031133604041478a68819b266c3804013803a000c0168901064e03340098163034606cc0874013803a03344d98003005a240419381a30366004c15a896080270014196822d04c226cc00987368367181423f8226834700140d182b50e361d4c39541a38e3a1cdc3ae83bf1245043e3af82b50e59033600e8003005a24040028a2d021e058c3af8747056e16541268711041209e40ce80cd0346112c23983ed071e0d2c07187d2834727ec3e941418062010439b410f803a2e440028031064e1bfc3808595049a248c13b832d15da069438a8713118a1c1a018c2b700d10076016801d0b420c5c0d180310366275c0e0810e8063068c001802d1202007412b8317055e168400281b3021e20cc4da81c104160b2c379832d077a08ac054889f137e118c0db85510556050402688c3106200c44dc420b92c2043a0e0c6050e16296c41841b3935e00720d1c02d003a016618b8650803b00b400e805902ae275c302864f0de9016600e82a3005a001402c80b503460cb40d9808705961c6c020872c83670014196822d04c2043c00986e08347016400e8003005a2404302810f0e1618b42ed85d90596195a087c0b5165e1bf205ac2cf05921b7a02cc005065a00b4151801d00b202d41a68083000a186c115810f08520106119822d0006285445580cf015602b4020410f819600b4151801d00b202d41a6808304a6000c48083e50de61d1c0ce890b12be035405480ad00361f242cf815f071e12cc1ef855f021e105421783630366071a0afc539121e0bba05ac0050c36000c35087110dba1c2437f8087016a0cb4116895f163a02ac0204059805a1814327884c803b000c0168901000a00740b1805902be1d1c39682c9169a1c4414287c882bf000c516802c80b32404516825302960164041826d029f06843e940598202016451d897280b3053c22589790f92167c02c414f8fa603ee19489e7071d0166129844b090e0fa41c783d1052a1f5200ec32701960164150802d000a0cb41308231045a03ec0a784288013002400e414f805a000c5168013802600141f280cb11562584045869b126e1a6443683430156062c2b540fb800a03ec37e808b04c903ee37f82c90e35016602c806581320d3202cc003005a28b412e81010546172c002832d000a08c411682330e221a84382870905c21bfc33186650b2a0ebc0558279121a093c528402d80b216142e2858f118201943b282b90059019602c85c506b90166032805900c21d9415c86f880c30b4c15d86e280b30c9c03284cd00b21be4167871700c2266c399406180ca0c9c26680590e9a1be404381570f6a001407d87d708b20cb44af80d5108e0184055800b079d03ee1938065099a016437c874d12be02a405683310f9d016616982d10dbe1b745b282d305a21b7436f800500b2275c379832d01f6070202cc2d305a21b7436f80fb05a61b8402c815f029e1654375869f0dce00140d1827504f203442b785730aea093c51c83e907d6114c2e7800b0ff219042a1820b041a144a0d1c2d3015202b437884af0345016616986df05a21b7402c80fb81062dac37a405985a6001419680d5019e016405480ab015a1bc4257822d06f2002c37480fb07d50de637586288347187437b406580ca163c0d1899b1181068e032800506ba1d342ca8765049a09dc49187cf034a068c3f04331895e0cc43f0435d857601a207dc3d1083a2152032c065059a03ec3eb8163129a022c12e8005064e032c39382a104cb1a6443681a503261e02032c06501f61cb408a873308ae058c00280cb062e1c6c5a584cb0382020c13280a9015a281c39542658b2a09e42b785610445070622b84cb0ac21a9a07dc065141a16241d8406580ca2e4412983e5013203d408a82b306321eec040896303c1020608f80630235019612980cb00ca15f42cf85a101320202032c25307ca019407d847d09a6135404c826d04d206840e0835d06f21e6207dc0fb0229043e18c82ad0442180a07dc3190ede032604c895480cb094c032847d08da0e3c064819d128a))))) (q (q (q (ReplayFast.packedGroup 6 0x121c24083ab07521bdc3e182d5011a1c544938193079d016e05880290dae029c02d844b01da1cc403d810105aa0afc38a876303b20e3c21f846f11ea1f0c046892703260a7c11e82e10baa07fc0eb8637127a070c334801f0f21076605384bf15ee076c298829f047a08044a58181003e025c12d80dd00ee27e2074c307082501ee37b80290dae1f6c076873100f61e6a058c0ed0e62029c3bc82cb0dee12141de87c280b703b439885bf08561d8c24382bf0ded00a6053844b01da1cc41c5837901621f0c4d683ed03260d2c01486f708e6121c122838e8053029c225805b03b20e2c076873101621f0c4d683790326175416a81590e2a081c074810700520f3a103c05b014e07641c580ed0e620de405887c30d6a05643c482bf0ec6174c2ea83910f6223d4005874a8163016c05381d9071603b439886070fc6174c1bc85d508961e2435a8485090211bc37b838f05aa0afc0ac82890a161c543b180cf0996131c40d81db0f3602a409184930f9a26dc1ec8419040e103c2aa80b08717029c0ec80ed0e621f84160876305ae1c5416c86f7064e0a0401087c280b7029c076873100b60764193838b0fc20b6416082d700421bdc3b1871505021f0a1c5c0a703b2112c076873107161f0c4d681930a3e121c1d586f705aa1c541e7c23d04090e2e240851e83b303b4398877907161d6202dc0a701da1cc41d4805b071e07643bc8759000a11bc3e141d9814e0ea402d838f01da1cc419381d90fc20b6401086f708e21f0a0ecc0a70752016c1c780ed0e6211cc0ec405b814e112c2a8805b079d154607687310ef21d6416485310e29144e180825705590de60768731010a022c1bc438b800a0b2c1bcc7c3090a1bda0ecc6f705aa0afc38a876310861f6a053c0a70fb504f60bb829f01cf009420f80e6814f07643f080a70aa21bda053c37903b21f8409e87c301da1cc4053879b06aa204c1fb858305821d8c1c582d70e290e2e4aa817b03c61e44591437981da1cc43ac81d9814e04f43e18b8f13ce1774299838f06f223b209ec5130dee03b4398813d0dae0014045877903b21d8c1c587e108ae1a9c16b85250e2a08f428ec10b17150e2e0ec87630a261bdc05389e705ce16fc194851d071d07660768731027a1b5c04585130dee07643a5886d032600143bc82bd0b4e1c543f0823d13ce14d44e088ff071d076609e86d7000a1de407687310a261bdc1c58763057a169c38a81d90fc10e2e4328293097e219c12b8301116e168443982ad0c1a2ddc0ec838a827b03b439883bd01da1cc405385130dee05dc14f89ef01ba15cc054874b0d360b8c08d8339027a217a2b9c17712ed144e076873116a2067c076873105b219c43f040a781da1cc428987c30ae60ef43ed879b033e08f42d480a70bff009414f81cc8b5315cc3ed819f0a261f0c0768731077a0c9c33887e11716169c08487628b4f03b416087308ae71c5407687310ae60af43b145738fb615cc38a84bf116e16243f089e70bba14cc46f838e8b1303b416b87308ae71c542b9876301da1cc416b898b0fc115ce07682bd0e61042608481b28ad70d0419e82410f21158607687310bb6262c2ef842b0ec614e415e87148abf03b439882d901261bda289c0ed0e62144c3b182bf0abd144e07687310a261c5416a855f81361bda289c09b0dee154428987e08aa303b416c87308a971e4402680f11399151e14f82e08a870a0408d42f1805e00cc3c882f10229042e0f181b303ae042c100451f8856176223ec3d908360fca219c355084a10ca076c47d0ef203b43e1800517821b5a076c09d01d90f3e3f0852d0fb503b60768253079e09b228ec0f91689144e17387da81db11f43bc8763057203b226fc255107503b623e86f7079e03b223ec29908f9136e2db882e830f0114023818689ab094c46e405b8a4a17444b585b10ec6016c20987e289a711ec235842b100e0e3a253c52512d5049e05580cf024a049c3f4414d81560534067447d95ae1f6a215c5bd11950e4e1298b4100e221645bf405b8b6216b43b183070fc5002e22c8595010e0354067884713d224ac263842b00b602ac0058393069e19b431a86310c32129c17d8a40886f094c48b44358b3e17ea215c459124110a60f7821503c1104600187c2880f0a3c41243cf83421f6a076c10101da0f3c14e86d6879f1de400287c304aa20221dfc7e105ae0b6416087590e2a1bdc3b1817f0136151a1d8c1b302390bc62e482f080f701ec1d885810b7a246c1c743b187620ca41c78473012603dc5a2407b804a16ec29684e911c21f0c1de8093053e05dc41380e701ba107c05c807900f616a42c643bd8fb61de43ac83bd09d2220c5e543bd8ef20b2c37b87590fb6000c3f185b917960ec64e08a3086f30d543cd41d9833e08f41498535138223fc43d81ff03c607641c7435d8f361f6c0cf84368663224c18ec09312a9092609d82490b6e15da05dc3e101761042170c341067606043c8412d81f2096c06040b384f609dc09680b28543069434c42958276164c395428585ea17da13ac5b7148909960428b1c84c32b043b9424f80ae05a2119c2f50d3508c603882ae845b171c323422b8b8e1632113c3d915c908361ee87e68417126420241d181de1b520e0c0030d9d06ce0f181d71675068e2ce850081b704ec48085b901b5057e1c2838d0a75) (q (ReplayFast.packedGroup 6 0xf9c00287bf0f2e053c0cf835509ea00c42c3801d01360fda101c1db0a5e080a1f3c0db05a61bca0a7c54b07ce053c396454b8e22036c16d80db07ce1cb43888a3b05a225243ba45458a7e0e2a251c1a104aa09aa247c5c5060e045221ac02501790fc60c9850287df0ce42a5811a87cf036c16b8710873f0a7c4a7438986aa29c41f783f6849f10442c641f18ffa197c0f880f1076102ee1b180ba81b7093c06d8388849f1f4c12787750da600143df87d7073e0f9c34780c70f2d0f9e06d872d034222f43eb439f81b61cb40d0824f0eea1b4c00287bf073e21bc3cb439f8fae036c396858709d202743478ae507ee0d5421642f9883203b2127c0db0e5a2b643e94127853229aa06dc7d701b6093c17c87110fa61e5c1aa812711d90be6127871101b61f5c17c868f071e1f4c1ab8533073e049e04d8126873f2aec1fb43358a5a1552186c68f07e10be63cb87d30a5a2382150c3090f65093e2a287d6830f168458141038b7e205206dc7d705f2040c127877501b60b2c16486f3030e1c42127c0db0bb1061e3eb85310a720cd2082c791055d040e150832705f21efc3eb8103020a061c183875f0c5a1f4a082c747048e022c09d87d910da041412785ab0b7e1d7c17982f507cd093e045886d03262bc41f6834b0fa62124071839f0e22049e16a86f2820b1ac43d480ad12f2049c49180cf01a20bec082824e830f022c2dc81870f922bc44bc41878b72032c2cf84350bfa12dc42f830d067e15340c3839f0fa50c3619f81e30de60b5438888f30fa5040e15087bf01960c9c17c8103061a123c3fb410382061f62247c8650de608f416a871085c3085443442a185f21f5c36982e110be0c9c15085b90622076424787d30bfa12d425142e1853e25b417086f285430a843ec42e1857e0b843af439f86520cd65ca85da85f31f5c31888390f7e15fc19a874702071dd414986d30276022c17c80cf01a2040c02b839f0c76153c3af463b82761ac43d482bf05ee05a217cc2930276022c35880a910c618dc3af82bf05ee0af417c86f30e22078c11e833905c60c2402786848c6f0a4c2a7c30104ae003219ac57f0da604ec3df808b0fae18c441c824710da0cd400d80d1126e02ac056810307ce0bec045813b020621b435887a90a9e1794502868d075e2c5c0f586368a9f14fc3e4805b0fa610442a784e68c6f1f5c388854583761f4a1f3c5e70bd209dc2a28a0503160f9a081c7850f5215b408183c4866b15fc31883350afe1b4c123813b0f7e069413d80ad0fae18c43ba87c900b6022c43681930c0e153c3e983bb8a3e17541dd43358f7e1b4c045886d03261dd40e38193066a07222bfc7d70c6220e4150c13b054215fc12c87470fa618ec2d3853f04ea18da31dc1a50e8e2d0c31bc25b0ebd18d619c82af0a9703c442f42a18eea0a7c3cb87d3004a06ec05e87110e8e0af416a875f0de62354467854b04860ce40e582e3054118c63eb87d303760b2438844a389460e3a316c2bd057e1c44379853510922c4c4e088ca842f02b43f84137867a085c09b806b0099188e2b582e102e2197a30fc2430c01187605682fb05fa0a2620282890031186643680ad010610041e883f68c270f6402d858c8c1b12741cf84c6834710642054085810a2a4a014c1a30051128e251802887030e04014415d82ba00a2191c3230051118e231802889db13b4014400d801a00a20ddc1bb0051174e43f80288b53221401445a7903a00a22d2c8fb0051123e24780288b472774014459d925a00a205ec0bd00511626488802887770eec0144049809200a22b9ca8f0051135e26b80288ac32234014455f939600a22aac88700510cce19980288aa3299c014454f94b200a22a4c9030051147e40780288a1325fc0144229845200a2282c8190051140e44080288a03234c01441b1836200a20d6c1ad00510d8e1b1802889ff153c01444fd8a9200a20d7c1af005113ee27e802889d7140c01444e789fe00a2269c4fb0051132e27580288823139c014440f84a621721eac23d067d0f3e14f833c877f114c1ea43bd8b7a176a1d5c50500510e4614c8b7287171424014437984a6081a1b6c8c900510d76462802885e30d8433b81a8851305844a042458a0200a2103c29904d107662ce802881db21dc01440a795ce00a203dc5a50051016e2d1802980521f54076873100b61f841df807b0f85016e01487d5014e016a03dc0a701da1cc401082d705b20b0438a86f700f61d8a0e1c29f01630b8419e82430f2101ee01487d500f6029c3bc818301260bc409040a781da1cc44ba80ed0e620b2405387e300521f54302871500521f543d587da814f01ec01487d50822108c1ae871480f7076437b81c30fc202c43bc807b0f8603b439882c9056a1c54053876283b303b4058877905961cc20e1c0ed01621d0439840b181da1cc403d87c300521f541df807b0f8600a43ea84770c16158203dc0b100f61c52058c0b10b121f8203dc6d7000a1de401487d501da1cc405887e105b21bdc0bf82c10ec60084178807a816300a43ea86d7000a016e3bc860b00b5029e01487d508ee0bbc29c8531071e172c04d812c80b7016c3ed407b824201c41d8405b80521f542698560805300a436b80ed0e62016c3ac87e10abe0b6437b817705821d8c16b871505e20db202dc0a7089603b439880b100b6) (ReplayFast.packedGroup 6 0xc1c0b9421f86221edc42f8185068105ce14c833b067a05cc42f419d840a07fc0318138828f051c0ce41398272087a0cec7c1033a147a0a3c1470f8a14d43e041478f82051c3ad82550576245c3b842a180b60d8c4744147828e1dc414c82530541051e32387c5028e16f442487c08c8f1f045c682d30ddd19164f0889a8beb05cc0c2804c854329243e041478f8a16fc3e285d9168e14c4510406581f20aa4032870d05920a843e04065864e19140328729059a17d42df825b13f20acc32781d70caa191c08b802f0066013434b814710e119562df81e502260e0a323c9070c8e0472327c9f9018211cc323c487144101960328645864e2d84394809904aa24543e0421f843e0132320c59f095e17f231fc023038d0d4e03d83528103172407c80808c6711ac23d838e8c630f6c23487e68c530b1c16d876713c21c62310c08d108d186612883b780f616321d9c5c111f103ee01d80fa874f1c6c16a809b0dc1068e02d83d903450dfe579871a85431ca4129891882d3015c0b4403b80760a841db85bb0b7a0e3c2a4876a807724041d9837f007606840018728807724041bf85bf056a0e9a005c03b0015119e01d84668c2b00ec3fc43c580760f122d5c03b1551059e01d8166846b00ec11a45858076272217fc03b05fd05a601d81688aff00ec5864571807618822a8c03b0cdd150e01d8682875f00ec1d74445807618ca215c03b0cfd0fe601d88d8876b00ec31443a780061d6a150c2a108550e7605381af12260d921a9c1af0b4d0a861fc83b706fe160415084f106a61e4a150c2a1076e160427883530e450a861db89010766067c1bf85bf0b5615e42c084450106022c04684f1074e0e8c1a9839d076a057445d82a10caa1aec0f18120876b020c1da89090d8511161db8581088a15d41f58447869613c2222c3b30326098a119c43504650fe60d083b2876f16f42dd8a7a854313842bc858505410ed63ad808d0dc50ece2c0868108550dfe2dd85bd11de160427884f50342277c2de85bb0b7e14cc5488535057a2cb21bec02f0f210dee19e83410616197a075c445088e163201fc6bd000a1c0a00ec3cb030a007201ec41d081500ee3c783b30f420fe436580050eda0dfc1be837b007e00f401d83b70c2a016c1b180490e7e0ed420e80eb0f7212bc56540eb8b2a03ac4fb43f981761e941dbc3b30ae21e821dac3b30f4203ac3da8457146502ee02d80ba87670dfc1be837b007e00f401d83b30b26165430a873f0f1e10642a843b38f5a03ac3da83b5076e0ecc58287b8876718c4392878f0a06064c1aa841101d61ed42a183b5076618fc225845f018e1bac3d283f90d9618641ff82c10e7e0f442bf463f9466150a318c78f0c130684281454381d61ed41bf837d06f600fc01e803b0f1e1084515820d0a0611e40cf8a4f05b61c22284c4111199068e1b181a2846711ec2ef40eb8f1e03ac119872481d703ac304876d03b201ec3dc85430e7d03ae304876d0a1203ac3d086310c821424075809d0f4103ae30480eb0ed9142612a87b90c7e1e8428485b90b1a10443d6450986fe0df41bd803f007a00ec2b8861506c60f7c284838f0c761eb231fc6090eda18c431f80a30c8320f43d6463f8c121db4318837f06fa0dec01f803d00761b2c31f8477041a28aa31fc6090d561db21fac88f07e918c621284210d561b2a30fc30d0c1711dc2ed460984661c941bf837d06f600fc01e803b15b228aa005c1590015054e2cd81528bef16642fb40af8b3602ba2cbc327171504ae2cc812a8417165c10540bb883e02ea270c1810c3d09d62cc827489b7166426d430d88420c3225fc477117110be25f842e891712fc245442d897e10b21e6c4bf079912ee25f84ba897312fc25c44bd897e12f200ec4e10039137626e801c89c7138c00e4185830a00720b7c16f003905ce0b9801c895312a400e446d88da0072235c46b003911a6234801c8307060c00e4417882e007220ec41d0039109e213801c87970f2c00e44d189a20072258c4b1003912b6256801c895712ac00e44af895e0072267c4cf003911d623a801c88f711ec00e447988f200720bcc179003905f60be801c88ff11fc00e44238846007223bc47700391816302801c8a03182400e417f82fe007221ac60b00391086210801c84671e3c3d6863b0466279c1c785bd086a1e84281835507b6064c47685a3010621b439f4435886a1e3c3d6863b0466279c1c785bd08220ed41d984a50f4a016c1b185db0c0e157a119c78f0f5a18ec21a844b0c621e84320838f0a0214b43dc851f032626b436582330c7d1906225846b0c7f28cc00e463b8a661522318c355090211bc19a838e886b1db43d681bb05921c22119c60b0f1e009414f8183086a1cfc41a81c3015208cc3ab430d8b0616ec2de830c8c5b016c1b183aa8b4b02b4202457f90d61d5a2a1c2ed1779127e29885a483df0f74322415d85ea05720a7c1ef0ff9036e11f849e803b1f4c06d85430de600743ba814f05b21cb20a7c14f05320954524454d847a200a2a5c05b06c62af22a1c01d0eea04042a5875f0afe15342a1872c8a9b15340a7457f829e153e07a81b28a87036c0a78775047a03643df809b01ea150a2a5c14f003a1dd4080854b0e5a153651d8b668a970b0406d43e7833e147a00ec01d0e5a0b3406d401d803a2f04369401d8fa6))) (q (q (ReplayFast.packedGroup 6 0x1be426689a903060a7c16b86dd047a19a417187910c221a62047c25d015e178404786ef097e108c06586e505921b7414386290de9032e0c1843509ba070c24984db0dc5023e2e580cb0d3e1b9c057859507a603f43728183086a070c37184db04ea2d0c12482f70a82064450b81a9011e194a057c59504e212640a782ed05fa0bec0a98053048e0d2451780550196059c16c80af08b6113c0ac814b033213220acc5950932014c123815300aa032c0b382d9029e0bb417e82fb04e228bc057844b02b20cc43724159829e01540a9815882cf059c0a9814f05da1dec02a80cb00a609c41238595145e0d2417d82fd0932052c0bb84c706e2132437c8451033312641e382730b5629b20b3c153029e0bb43bd805502b30b8c2f08219079d02be02f8167098d006602982470b2a054c0a782fb093200643e280af07a61264252834908aa113402ec05d06c229b433985b30aa101762f182dc80330154065805304e2091c2ca8a2f02a60d240a782f505da126458282d905e600643b886ef0eb6017c0bb844b063901562ca814f00aa01740e786ce80bb0bcc02e405580a605640fa814f00ba0b6417a86c30d760b8c02a80a9033106ce1af8b9b06d1006617d82fd05da126400c816707ae0dc456140558b2a014c24c805d160a14fc4a1805508090566029805d05b216540a781cf0147026c35d405d8b2a054c0a781cf0db1014e24c805d029e0bd40ad80a302a60b8c2528a1f00a602a43b289f30df10176051815b02a6053c17a82ed0bc2056402e81ed036602b4029820a83db07b437186ef04a6247a0f6c1ed0eb6095448e41ed96e608640a341b38d9e1b0c5b986ba80bb053c176815b0b2a073c14440538b2a1264582814f03660fec1a285ad01460bec17a82ed0032017c029805d08b6113c0f683fd05bb15dc2878361040f19d421541ed84f60d8433986790c7a154432c85110a1a0b7450e81ec839f126430e41598ef61d9437c83910f89028e0ad8153029e0bd4176837d02b2117c3bd87650f8a094c103808301462c7436c415982b60df42ca8153029e0bd41768499098e05640e78b050ef61d9436c87c504a62dea0e7c14f05fa12642ca8b8305f6017c263815907f60d1417681cf00330bec17e801886fb12640a782fb08b202ba0adc72302a61ccc179872902b61cba181c23b12790bce0a782fb05fa126422b8277894a017c00c415b82a61ccc208815b119a112c253415b82a61ccc1aa859d0dfa0f7416d8b10815f017c1e980ae82a7053c17a8069029e0bd40fa82ed02b6064c13b859509322e0c1fd83450606054c179871e82a712640a782ed02b616541fd834503ea0bd40c9827706060df45c1839b0e5e064c3cc802512ce17fc0d281ad047a250c49e8713015203940cb8195084a054c3e0439b82b6064c20881bb09ea147c299834b0a4a14b41cd83b111be23ba1d8c8df14410e6e2ca83fb068a053c17d849907a612943438987015e0d84226805d078e19cc569855086fb16545c1829f107e0bce0c9876b0eee06ec219870305e61dc2181c5951706064c35f86c90daa06ec28186bd0d9e0bce0cb819502a508c6039823084ef09dc4788289853a0a6436242778d8623943a8415b829e0bec17e849907f616541a2815b14da15b42da85b307fe006402f83610ce615441b8839b162d056e2ca8499029e2e0c1fd834503ea0bec17e82ed02b600640e7c3d704e5056e0a782f500d212640a7855b0992056c02984c50896155c2ae82e30b7e09dc0e787f484ef16fc0a782e303da0454283405f80be131a139c541158626dc1b884c508ba059a0fac14f05f60bf424c8595015a0a220d9c57504e610020b4cbc10d762664361414f893216544e3856511ae15b429f827707fe01560d2835f09d5014e02980550991017e02f84c480bb126402e412f819e05a406841178b5a254c2f382790a8204bc2b8899482171184229859905ea248c179895304ea28142a085710d1904262e582c105b21bb43b386fb02120e1c1c6836e8213042c08b810911622c6c2e480f907620466017825b0209045e085854f12a9042e07a81b302160ea458d843b0872045c468837d0231045e07a81b3064e045c33f410b821629543c8823d0d09042e193830301ea0ac40fa814f02160c9c33f468591fe07fc0ed868b16351a0e2398b848d03022c43643038efa1e44017830303c603d433fc77d02320ec404c87350d022c6c24184870cfd1a0648384710cff1f9401087c68cef0c045bb88f48c53210c173858b08ed012e314828f17821b6c0258005104a1f1a025c77d0c52012c3ef46298c521f1c3ef86090f3d19c60d088bc8c532f0436d80050efa0a643a787df0342199447886fb0ece18a404380050efa1e3435c82c70fca10d4337cb1d001518a65e086db000a1df433286fb05321f7c33786290fc919be04387df0f1a1ae401d85d90bb62d1c296844b163625e4005846a8cdb217c12180f10209199614c89c28caf11dc2eb465585a60b4415d86ef0e1a2e343ad45898eb6051c15a8728817302e42c4417d82fa0132133c03b100d051e3e081a104aa099c3e081470342147c20884f5074a1c3414c877105a21f1401d852d1442195416786ee8cab11cc2ed464f8f220ab2326c1a10c9910a623d85d6826b0a64129833b067a217c45181350b8e0ac421488f08c8f) (ReplayFast.packedGroup 6 0x7408588290b7616f44de8b2c82170074139825d15f21c0417e801d00261c0c139825d15f21c0438b82e3060e1c642d6801d00de1bfc0f68272803b082c36e801d04aa1bf416c82bf0e2e1c044c5824d06e9007636e801d0e020afc17986fc803b00741ec85c90b8e2cb42a5882a803b1b741ec820b00261c0c19886fd04ee103c1598105044e06141e5801d09c6042c290858d0812137a113c22d0542089a198c20b05b21c5c4c5824d0bb109de1ec807701d9082e009870304161c64303871700ae1c341ec83310dba0b1c16c87010dfa135420785c504ee148404e80ff07e90cc6009870304161c64303871700ae1c3413982c1091e1c0217ec25b055226f459685c70229082e10587010b6e01bc37f805b02ba1fc42c383308417178417e836300b60f8446f80ed0416102a198c0a901d90bf60098703086a14041b1805b0e2e004c381871308220d742b0855f035a284428a82e50dfa2be416c87010dba1fcc1e5802306ed054602b87168257054417e812a863b021c33741f583ea1c4a189c7130167004c3818435016600ec2ec42f380261c0c175c29910490ba61ec854b0fd608b213cc4350c3d09de2cf83d914b90936237831c845b016c11641ed87b2016c4ae402987b2105c1f9401380521c5c02b870d05e61c0419382d30dba1564009403f884218c2014c0290e2614b40f6831300de1bfc179870100061c64193803f17821bf416586dd08e603e44c581650d1617cc2f785a682cb0694541869902670b8c15840b383da11ac17040298626000c38c82f30e0216fc01486050bb100a617987010b7e1774189806f0dfe059416586dd00061c6417987010b7e1a842258473090e04cc59684cb09fa00a42ca824704f2001434c82e9075e190c0594029834a00a2059c1d90b2a091c34c80b305c609dc249824c84f3048c175827882cb0c4c193803f17821bf2099c1650cf904ae055812b093a04ca189c70d05e61c042df87130626177446f81ec86270c4c23784810baa2cb4470870686271c4c17987010b7e0c4c2eb870708de12044708b2c86270c4c18ec1ed0e250c4e17987010b7e2a6a179c2f305761c5a179c2b90dba0bcc15a84850dfa0294389870703420e22179c2b90dba1c34193803f056a2e7c37e427d88420832139c2730df9004e00986fc849b13f4301414181ba02a434d412587ee23ac1ad411780ee24a2085c47508d22cb202bc1170e32042c37e82c10e02015c04686dd0106022c35e80030e0605dc0108954822f042c37e8057011a1b7404586bd01060b0438085cb0ab228340bb8307053e00841f7410b80ae042c01f829d010629aa085c7130532015c04184a280af0bcc49a814100ae042c163824c8217050402b81170e320bcc03786ff0e0a1b7409286bd021609363808253122e1c4a092c14100ae210413e410b849a042c4b541178532140432381730e021edc1638a990db9015e0a085cb0dfa2be416c87010dba015c247871880af0c4c35e82f300de1bfc37e86a70b9a11841df82d902820c9c38286a1022e049417d812f00ae02a4387806f0dfe16543838713083a141208bc2470b2a2d3408b43138dfa01bc37f886d0326050416c86dd02fe091c14f806f0dfe16543838967134606620a0c5cb0e060b4c01f87030282256c506430b815a250a179c06f0dfe1c4c29282e50dfa21b42e7819309f10b96420851e85c300ec2ed42ab8076093a148c0a906d904de09b833a851323d41708512850f144c0f1821d0ced088612884ec80df0884383806f035306bc0d4422d87b21064143422180de01ec0d78b78832310d430541878c0e2d1a037c06f0e25031620b8aaa80df02e401f870d05121c0c037858307b60b2c36e855903da2052037c2e504ae0a4406285e105ca01bc189855306a501be05c803f0e1a0b9412b85a30b9208b459684630aaa01bc47540c5817200fc38682e504ae1c642d083170b8a0bcc1ee886b076613bc1568a8303c208844df80470556061c0628afd0322133a179c2e50e3217142d180b9007e1c342c3886f0e0d0b96144825d13661c0a16ec47708420f74572428985121c3420386fc852301ec11542898dfa0a4401f40e3811626b41f681930696038c389428786c603b4105880c8457132c1154273814a20f43894249869625ea105c145097507d601d85d90bb611cc0f6c52d10e9073e23788e283530a4c185830910be1252075c0eb08910666012842701c9064621c84b8817b02f400f82590665059e1f289010076226a068c5c5012604543dd8319063605d44cb40cf8102189a065c1a50a7e0e02030c0af00c21aec05680cb0dbe29fc34d82fd0d3e0bec097808300ae1bbc37a86e906aa108427b4057815a0f4c482808b10da0344067801100ae0ed2065c0cb0df2018435d80ad0fe21b8c1298167000a1bbc16886dd013a16ba0b3c0610d7602b43f886e50dc6056612989170de9032e03086bb015a1fc437180af0b7e032c37284350bb6112c25f897901060de2065c0610d760bb4047c2e506be0c8a030c0af011e1b7c03080cb0dca0a745e381a11136053e21184771015032e04780ca81fb109c4b740618df2023c36f80fd0dca018416886dd053a094c48f864481fb023c36f814f058a1b7407e8b66829f023c36f86e3012a0a6c5a040fd811e025436f40cb91ca1b7a047c0af011e)) (q (ReplayFast.packedGroup 6 0x210c00941bb8376004a104c20900250ee64858012876f266c009436f86de004a1dac1e50ab10ece5b58012876307945bf43af83ca237a1d4c8f300250e9e0f28a828737225400943959492004a1c8c83100250e2e33480128713197c00940d981b2004a1c0c1e509190df64a8801286ef211400943719096004a017c02f002507e60fc8012847308e4009403983ca00e20edc1db00250d6e0f2853c83f707ec00943518a62004a1a4c52f002507de0fb8012868b079429d423d847a004a01bc1e5006d07860f281e08403080400940338066004a199c53700250cc629c801283ff07fc0094205840a004a195c535002508fe11f80128483090400941378602214c09b862e862f11cc04043138b7e0ab2186c0af0015084e045856d0b660fac1cb80110c2908461e2898c841b0b5c0b8c597002502fe1068012808f0a7c0238171017d075e0eb801283bf181c0ef41318422084c34c410f8262043a0fec1fd00250c262d98a3c8213172c084840c860719ec07241ef88f207ba17ec1470e51070628081c085e72d0c2f381a50a89093606786c480b3016436486c5043f0a4c0ad4059843e1b0c06786db062e01644ab86ba80b3016416586be843f016415a86be84370f742d14059819e1b6c4cd801300b20adc36141c1843e05ca077c3090675028e0778605086a1b6c05186c482b706a40ad40ef8daa0b84133863281c3068407040cf81de028e1798013049a1b640e0832705760b4c10d86c301461aec35f847904a6033a179c24d0d8d09e621087e6849b093401d86d4849b070413c82f3038211dc36a852d0a660e3c12686c885e7070421086c8854327ec00940ef8daa0a8407742e987ce004a150c5e1064e162c0e082e104ce1a3a143c25b0b19061e41385bf060e181c0c38413131611bc1c742858efa0b2439a427988ee17720cfc19f0bfd07c6010822303e2149428e427788f2026c313427388d60e3a0a1c0ad158a050a0fac46d03e904662e4817f08da03e408c811c849b0f6c3f342499382004a11dc0050da908be3e887df06ba1e7a10ec6d1000a1ef2106c03b1091082e0cf801283eb07d423d865c83eb288c23f89ba82b70964006409185a21c7a007c979130e003c048405d893229b40ad85650ade15b402e83fe83c7116c51b405f966a017c22241b3800a1afa089c1d914d6095430381b30772044c2dc8827075210f404e87b700ea0614195858d0916134c44b41df853e06cc49e830f04760cea0dac48d03be087412241b3867a0d04188885e82fb176c58f81bc821b0f64086416f857e1d820adc497153d043620b828481c700ec23f89fa81670e341c389e704ce122c41c406f88ae04340c986a704922cda020c16f02f9006600c848500821e6401d89e70652026c059405784220fe2020c019090a06d4020882905c2177c2dd853a8083006402082790eee0c3413c8485007e015a020c01900821ddc1aa809b00dd010607181b500321214009815b0082026c0f188150a7612140f188150a2a145c0fa857d090a24fc14a88db0fbe1d243e58499036606bc1c541f583c61d2412c83b683c7160c2dd85bd111e0fda020c35500de12144f383a7007601ec12c8041049d056e00c80e3090a09c40f18355018e01bc0ad808307e221b20f1c01911b6078c3e5841905d1078e46d80af0fbd038e00c8485014a038c49f81e311b607d43ef80af0f95015602a86d083eb283c3a441e38032038c3bb41b5836a00620adc72b1402056c38d41b586a2121404d83dd07ed03a628a84ea8033006408587c080331f043b886070f8e10d43c9803b036a14fc07480190f7a016c1b1835d036e0eea0dac4110ac20d4c0a840e988221994394803b0c0e1f1c21a80190f7a158402d836306ba012411283bb034a06d43a181e313da1a6200cc01914da1d0c2db80e90eb505463de80190e85042e01d82e10652099c44c40e985260a1c18082570c69014e38d80530e55038e01d848513ce0ca405280b380de2d1407b88ee80df121447680fa80af0ca44f389e4803b16dc0ae40138e0e004c38180b30e1a0bac00e870f00de1bfc07180af0e32015c38b86fd05b21b7457c87010026123c38140e381661c3402b871708421c4c30486fd05b21b7423c820c8167054402bc01d0e1e01bc37f8057015e0c4a02bc31300261c0c38c86070166240402b86fd0bb62d1c0fa80130e061b7424582bf087e10e4380830710e617f2059c0570dfa007438780130e0601bc37f8279015e1c6430385b9104e236c2ed8b470dba11bc15f8b2d01d21c0202bc0130e06049c00e870f00261c0c03786ff01060a64412870d062602bc38c822f077100760098703003a1bf456c8712803b007420c870d083e1af420e83fb00de1bfc38286a100ae002c36e4057803a106438680570e2e01bc37f841f0d7a107400987030166181c38c871301c60bd402d83630822135a071c0570e2e1c1400981010e2600ec194808b13d21c0416f86670216150c2c2868701c6124c1ca8b2c821701bc37f85950a1616cc2a08b2d0bca124c1ca40b3803a1064386805703ea1c5a00ec01d0e1a054400e870d07f6042c36e820b0d7a01bc37f87050d421c4c00580b28417042c36e80130e06082c38082bf11ca1bf2116c581099617645a3853a8417082c0098703044f151c18181c28217082c0fa401d8416) (ReplayFast.packedGroup 6 0x596198838e82af09cc2ed4153842a013209ec01f0605042603b8079056504160f784cc80df0284030404b86a20e3a009c7df00de004c36d804b0e6a041400281090fca20e417080bf05aa229a082c7df020a1f1c208879f041621ba082c04b020a1cd2037c04b0e6a1f7c3cf806f0f8e140c105810580321b32037c0130db61e7c3ef841102a6012c39a82470116098c03781930fca13d40dd863b0696147c15e82d510ae14b43b38061045e2c6c07c816481670cc4119401985920062009c01302ae1f92046c355012e0f7454440138fbe004c04680b30656012c39a82c910720b82059c08d00761772046c01300961cd423f88a708ee11ac23d8b1b059602ca009c1570fca012c39a80130f8e02340828327003104163be858b056e0b3c3b38b4f00c102363ef815703761f92009c1570fca1f7c01d804b0e6a0f94046834b0c42018408280e3041208f40098358820b012c39a81570fca1f7c046834b0c4201841f2803b05921df4082832913ce112c1f6898701061f4409e8358811b012c39a87df02ae1f94046806102fe061c164877c830f055c3f287df02fe0cd4082c1570fca1f7c01d832902ee0a7c0a982710d062c6c0828083023604844b980f310be0ce44988036820b055c3f287df00760ca458d829f00961cd40a9886d057a064c3b380f904b60594082866d12b105fe01d82a1005a1a0a046c1570fca1f7c0a9804b0e6a023443682d503260cac28f415d85c6050200cc2d5003201820abc04b02121cd20a9c04b0e6a054c08487e482a71f7c3a7804b0e6a054c03082bf0ece18dc165877c82a7012c3a7879f043e0a1407140ff88f20182071c0bf016b162c07140ab82ae0182038c17f00c31bd403886ef01fe02ac37c803b037a177429989bb07b602d417086070df60184371815d0b461b82030c0ab0df201c437780ff037a02d40c386fb0c6e1b8403081e70de103fe37480ab0df214b403885090ddd02ae20880ab00e21bbc07f815304aa07020a9c6df134e03fc03886ef07ba1044055828681ff03fc03886ef0b06054c36f89a70b8e17244dd847504f21ba20a9c07102a61bba07fc6e903be01c43778509016a01c4377852506660d244dd80ff089610fc0fb40ff80e21bbc1aa821107ee031c1998349137602d40cb86df05821b8c2e480ff04b608c4438885d060a12f2108c07107ba1bba0fbc96b0ba21bec2d886e3060e0ac40fb850283bf02d416282d703bd079e06386e883bf1b7c21b86e2832f01c404e86ee82b3109414140b58dca056405a86f502b21b7c37282b50dc6065c26641c187ba1632055c07b0155065e03886ef07fe0b9c1fe8b88815702ac3704181813a0d320b4c59105ed056e1ec82f882b301c437786f502a7182437440cb847a004a038c6f500e205640f986e502d21b8c0ad81530dbe28d4370806104ea2d0c06586f082d301c40ac81f302d105660ad86fb02b21b9400286bb03021b8c37a81530dbe02541d9418182b21b9403882bb0df105660a986df02b21b8c0c082990381060603886f90b62056c0a986df0446149417286f482b701c437c82c50dc6056c00281698dca05660a981590dbd056e0a986df00e21be435d82d10dca0a6c0a9884f0dbd054e03886f902a61bec0f986e502b605a435d8183041905a60ad80710df2054c37d81f30dca022c16086e30c6e1b8443682d7041a064c11e814b0bea03540d6801b038d056e03886f902a61bec37a81f30dca0b5c4d48219047a151c4c7806e82a701c437c81530d76022c0ad8457166e1a9c16b834b0dea149406f415b82a61aec03886f905821b8c2e280050dca0c1c0ec85010bfa190424986f10d1218dc370415382b61b9403886f9041a0b0416b8181127a1b8c11e87b709fe054a0adc07104fd054e0eb82288227075c0264071822601c437081530c6e1b920a9c0710dc2001405c86ba8157076402d86fb00c21bc2038c113054601c400286bb02d21b7c37a82c9037501c608986e500e2089c0ef84350df6054c37886f500b616fc12d83e1049d01c608986e500e21b7c12386bb0116098c37a819302261b9c34f81bb09ca174c0cb819503d6079c1a583ed07d61894225856d1316181c21a86fb11ce161202bc69b01561a640c58595061208441a382131432179c22a823700ad01c62df825306f20a641cd823100ea01c418383b10df608ac030805b0de1044e37182970dca044c1d486e105261bd40ad839c87531bec0aec0610de2016c2db86f508220572089c6f507520af436f829902250a5e002829682d30a740b444018db200143e243e78d9200143c942778e721d0c00286c084771f0411d8776833f16ec1f3408181021002009c19f002507c60f8801283cb09dc00941198232004a0dac1e50369101644e801282bf07940af401983ca0062116c1e5045905960f2816481c7038c009417d82fa004a1a6c34d0025034606880128337066c00944018c4e004a1ffc629002506760ce8012819b079406642038406004a1fec49f00250fee311801287f3079457540db81b6004a1bdc37b00250fd62a6801287e3167400940df81be004a1f7c99d00250e4e0f2839287cf2c7c00943d78b52004a1eac3d500250f3e2b58012825b04b400942818502004a016c02d002500c60188012878f28c400940c18182004a1e2c1e514210b9e17380128777)))) (q (q (q (ReplayFast.packedGroup 6 0xd7c1b187ed0ee500e60808038806b040401a4061823a018208fc11f00c1046e08d8060856711fc03042a988da01820b5c16b00c105b60b68060805f00bc030417b82f601820bac17500c105de0bb8060854f121403040938126018204dc09b00c1026604c8060813f027c030403380660182150c48300c10a6e243806081f303e403040f381e60182078c0f100c103de07b806081eb03d403042978bc2162a10cc5e104310a562f08324851b178425d42858bc2154a009c5f900250a062fe8012849f17ec009424b8962004a124c501002508fe27e8012842312d400942098632004a101c31b002507f6188801283df0c3c00941e5863e004a0f0c4b30025077e25b801283bb13fc00941d9860e004a0dcc5f100250676303801283370764009418d8b86004a0b3c5c10025051e2cf80128287171400941378832205a097c59b028504b64f1812e821b166408641298076093a08ac5ad0bcd044601d89aa821721040fe4103851a04da07dc3150339005e235801681c7000c01640d7805a1dc2068c09d11d5033603c89d08183076c15840418082018205ac11500c101a62558012809712040cd404584ba0b2416682cb00c2011403480a1090a02d42df81030182082402540b5816a0c9c02282cb00c20b2415a80e30ec102d602282c904ba0b2c0308069056a0b344c280b506560d44198838f08e602843b080c1813604b205ac815014300b4002805f014501a602282cb00c20ad4164825d00d200bc0ba80a1120e02d41c3836e816b0b2c030806902ea0b24017804504ba0ad405089070b7e0f1a050c0b50372024c1be4069808a0b2c03082b5059209741938069016a06e4060801301c6226c4d280a10b16108c140897106622caa060c045056a0b2c030806904ba0b2405a81b9059a26141508760816b16ec1a88815005a017c23f80030bbe0206302801280d30114165806105920c9c12d806907de0d443dd81030026038c44d40698596018402285bf059201a407c83c680d30b2c030825b008a16fc1648327139a0acc3dd81d70026038c02688a1113501161658061059a0b2412e832711260114049825b00d203d40608ae300be07ba034c32711260b2c03082c9070e0e341b7404585960184164832711260b34200809b04b6020200bc4350779005600a801712861a92007c02d001e01140f982c9000a1b6416580610b1e0344009405f805a01141658061001e001415a805f0db21d940f980130592034202fc045056a0b24016805f02ce0b2c0308327016a121c239806907fa0e3a05ac2a10ec2034411d4045808a003c4c18732808b0114032c2b70e390116397804500ca0b3c0304065801e06ec3994045805a003c3998167000a1afc19380b50e5e011406b890713be176412d858b12ae0334032404582ce0ca412d804501f61eec02f40fb86260aa40ee89da819b0a9c4d840b5805a096c007873302ce03ec05a804301e203344e6889b0f76004a07dc02d02ce0114066889b00261eec4ab40cd865200dc124836e816b00b412d800f0e66059c026802f0e5e02d415980f902220f2205ac00f0e6600b400286bf04b6024c0f0831717462b3407d84e90e56112c223898680cb03d4159405f8006004a007c02d001e15a40de8295125e0b4c0418a87031a0182007c02d000a2a1c16982d1059a1afc351806108ae2e8c068800f0e56004c31c85ad0c1a126402f400f8d7e01845d1800f0e5500b605a87c1005a004c085872900ca033420881d904a6163403a83b2819b00b400987c1016a042c39482fd00ca04a4066864d0d9d04a620881d904a616341eb807f14960acc2f982450ce20e9a032c10b0e521f043ad80650f8a0adc1eb406580ca1f02085c7c1016a1044016801303b204a40a3810b1441051e3e082c9041600c2094c7c10f2618ec2a481df0665042e4008b5e816b00b400985c50f8200ec3e282bb0eb502ae094885080cb0b3432a8728805b0c9c01685cb0bc2183c16682fc805b00b403282c90e5101963e280b50eb61f04193810b028e279c1778533071e2f04067821104a600b41fc832d00ca02aa016c24b016a1d6c3e2810b0b7e0c9c3e0838304160794319823f005a2ca4101424b816a1d6c3e2810b0b7e11fc1c14065816a01943ad410b8f8a092c19385e10215092e030889b064e17843e280b50eb60b3c2c583ba84231f1405a875b05c60bb4328874283cb17841dd82e704160ee42c58632828f06840a386330baa092a05ac2b70572018419382a304221f143e085e10169070e257801282331e6405d87ca81fb046404a8327106e0a7c07e879882330c9c41b872f03861f7416b82c105b205c43b080610f8204640f241c3864e20dc14f843503860d04141c761057a08f20f8c3270b5a0b640f8806083fb08f40fe428187b6108c23483f282430484030427f8f9e02bc3a6427988e60182139c47100c109c61b8823d11fa07f2127cacd0cad08de2be85870b6e0bca08bc4a9022e11220d8c1b1048908ce17a85f6845f10043bd422b8fba09f43ce42298f7a02b43a1421d895a204210ac3e70ed508462c4877083ef08743b941f5842a07820f7c10103e9042e2c5810b1135079e38f8b550ef5077e16887c48123024439941bd8276286a0cbc5ad0445061e39c80030e850296052806081030a04040417f8a56088a0bcc17900c1) (ReplayFast.packedGroup 6 0x1f0400c817c80d7027c006872f057a1d840ec804f0daa022c4808017009214940af80650f96051c436806b050207a429f851505ce077c3cc8563068a217c1e083a506760d8c31681bf06e5027e480822a80cb022c056806509821a22027c2270ec2003439782bf009d005e00b800d0e5e0af416a8761010f0acc4c5406b83b2093a032c08b12f1013e006872f044e0a0c18740118022003439789e90f0e1acc15e819503d207ac3b086370c2a1d241e18687117e158c0878161026215fa024ca9500920e3c18383750ec2003415f872e809316f42ec4035817a1b52006c06b009e00343bb80350fba012421a829900ca0b0c3b0406b806a1f740068777009210d400bc017033e02cc1c740658b7e0e4c1ba4049809e00343bb87870d6601ac04f87c100ca1b5404389790f321f2c00580490e91027e412800d05321dda035c00d0eee0a6422c80e8806b00d436a8065801a23943bb4035801a1ddc14c803480a3050c0cd828080670a840198120800f0b1c0034035801a1ddc01a87490f3206a41104035806a01443c386b301062bd458e800b01d101460328b410ec100d6032876116822bd40068777006a092403287870d6603a4003c5ad08ca021c4b585270a5205341df83e91432150c0aa864901aa001c028810680cb0b1c027c00d0eee2bd40934035801a1ddc3c386b3006a01ac2d68591013e0b8c032876106021e443a4804f02560d1c08a81e3158501961628064813f019418a800d026a1dda035c065001a1ddc04f833b067a01ac162876104a6050c45181530c9d027e006877703b20c52032c00d0eee019404f81d903de1d8412082c702f60d0204fc00d0eee0cec19e8239071221a40b682c70ec2094c0a182ae80cb00343bb809f0e9201943b082c701df0dec0b6817b071203ba04fc0350f0e1acc057809f0ec2094c41287c100162bd4134410382f6013204fc7870d6609d4420826f104a020c3e08935166e115c1cc8938806b00343bb809f020600d411e8340806b00343bb8071030a04e4420810b01f60eb401a410386760cf411c85f4813f00343bb81730b9600343bb809f0f220c5a074c8250f81027e0c2849080cb0c045708103067a15e4144402b848607ba006c02b059e0c9c12a809f04da0c9c032823b013e00ac1ee811f036e06043ee800d12020a9c2ee83f7074a04941a2836901d10606168802a823f0c9c12a809f04d1019612a8327013e0a74134402b864e2104015809f00ca09b2015c2d3005502560a18203039101d60a1820900e900ae193811f0056025411d402b8056060415c8760823f0194420826c80571f740068901064e027c08f85dd054e00ac11d409f813e029411d411f8fba0cc41a8838f001a240411585d500ca09b40fd80f7023d08ae2ec85db168e0d4413c838e839303c415741638496217a032c255008a01944c1816280cb096c022806482c70114399825b150903863b980450e5502de208819b0a3e0d6c11f816709ce0c7c1b2407583ae0ab2000c79d016e058c36c8001034a06bc3a680750e660c2c3e7841d07c203b4054894280eb058c00081af0e9a1b643ce87dd082218240d080e10a3e08bc14c843704aa1d941ca826b06b601d428c85150b1a15840cd84fb0f9e0bd419141638fba19343ce80b70e66058c022877a82c70094213829f03060c0a000c7dd08221e7431687cf016e1b640b18733008a1dec10f874d00021f141aa822b07e20b5407f4001815a164c20883d301160e5c42b87ed06be0d841d5867303361984191834f05f6250c00082f082c7104430481a101c213d428f822f053207140e4823d06d603a41ad40b78f3a1f7420882dd0c5a1f3c05b86d902c6068427a886f045e087c14c874d039202bc1b5819b0755058e2c98733008a1dec10f874d04ca02bc056819b0ae6169c1af823f12ca100c19b87c507a20d5404d83f6816f104431687cf011a009405c864b0f8a1d34399805f02c61dec14f893d073e136442f8093016d0b763ce87dd034a06b40d7874d05ba0234012864d0e66017c3bd829f127a032c4a180a901ba0b5404942dd8f3a1f7416e877b045e011428181a10e650b7636c879d0fba0b741948733053215ec25143298db206bc3a681ad034a10444a18699015202b417187cf0ac21d340d283e106da0ca405a87651686077c0dc804d02f60f5205acb5301690ca615e83c50eca0c9607a82b085bb06bc3a687dd0f161adc18e87c50a06068410582d50e65058e20881ad0c5a1f3c057819b03ba169a006c00d02b3011439740cf852e176a006c7990fba0b7444d800d0e9202bc0a287ca801b0a3c128800d05c6226c0ac80cf05ba058c30d83b685bb0b7444d402d819e0014016431f8386051c009431b849a00144b5877a83df07f40f7804c8633104430c43178fba0c561628760862706340b3838e828b10640a24311874e0e0412242e78b02291a0d1c15b05ce068a187c29f02ee0d02183c29b0bbd0c1610585030e4504de1ec8417028e070c09b892885fb00bc03042638bd6098a148c49305210be6211806f01fe0fca17bc06f08f90bce139885a828b0f640ad81a30a960514146c7eb05190b9e0a2828c823b0a6c08e407f8b1a01fc157406d80460f2c017806c85cb0f2c03642cb86c6152c20584cf09a2046a164c03304090ad602680db0c7d047613c89e48203)) (q (ReplayFast.packedGroup 6 0x6ec00440bf817e002206fc0df001105ce174800882df0fc4004416b873a00220b4c4050011059e566800882cb0b840044163855600220afc5090011056e1338008807700ec004415986a6002201fc03f0011055631d800882a7169c00440a7814e00220a6c4110011052e2aa8008828f147c00441418ae6002209fc503001104f61ae80088273174c00440c381860022018c031001104d65598008826323bc004411182220022095c4e50011049e56e8008824b279c0044123922e0022090c3770011047e1a48008823314b4004411389ea0022087c33300110436299800882170d5c004410789e20022081c4f3001103f61aa800881f7068400440f18e6603ec38f82d10e3e0b4c078872281f703bc04e40f180120d54284840507b609cc07883f681df002410f8293073903ae00e8764818f0024208809f0a11027604e8000814b0634034846907b603aa04ec0a5018e027400481a103a5031e04883050011029605282eb00121c8c1aa82db07e1029607780c7014900be0ec802e814b00240cd841101f60b14052871d0286096c0e040fb80120bac18240c7818e029407f872304fa0022063c0af014a1cac0638722814b00240528a8a818f00240d18273018d03c60528b0e81df0dfc14c871a81db1cac074c0bb0e4501462ed827900a1039e20e836300b60f8455e40e58126012a06ac73901aa1d4206dc04d03ae0ac206ac217021a1dca060c36305ea136c3f88237052102f613984430235019e0a3818d03c20a02031c841047a0a641fa834103b207bc07d806300ce042c28d82708167066c265823f048902ae0bb8733017a0a7c1c5874d05c607bc00f80930281025611e830e80ef05b4081402b82ee0a7c0ce833d00560c3a03ac19b07be07841b1841480d702a423140578246126c2f6403582ea05ac026402f849200d40b1802e80a32d1c1c7404f847a00ba01ac24900a100ce14f813c805f01c419f40218336059c02b4017804a109c33d8198801b05e404a807501b6013401783cb0c01002e09d825f0b9a15da004c00d0e5e00243ee82d9001a1cbc00487dd05ae002c0108033002e002410c4021801a1cbc00487dd027e1ddc010817b02da01343c881d70649008600487dd001a1cbc09f803300421ddc00487dd079e013c01a8791065e112c13982a1071e00bc0ed84a7040100ce3bb800d0e5e00243ee803302f605b4026806b027d00ce00487dd001a1cbc09f802101361ddc010803303b202ac139839080d7096c03a404f80421ddc19f80ab04e60a841c4838f01e20302010c777002e1f0401080090fba003439781f1027d00863e0877700121f74006872f004204fc00b80090fba1f0422b800d0e5e050c0ec804f0daa2d5c4d686a7032614940b8823d02f605b408981fe809f05dc118804a802f002c00b877700e2092402787c100ee02cc3b080d500d61d2411e880480d70bd403540d581fa1dda059c04f0f8203fc3bb80710157026c0254077809e1f0407f80090fba1ddc038800d0e5e00d409f406b8daa00343978b4d0f96105c1ec805b0f3203b403b82ca806b00d43c8404f8eee01c40274057847e093a00bc00b002d012e07a811a802f005c0258760809f00243ee800d02e21cba025c0090fba0034160872e802f1ddc03880170f8203fc01a879107a900d607a82fc802f1ddc1e780090fba003439783d5065e0362008c281067e092c1c4400980121ddc005c00d02b10026004800d001610d40ce872f0f0e1acc00882bf0ec2021405486370e9202bc18687cb0f82056c3cc40118016067400b84348013003439780090e92004431b80b2802300243a48011047a0a4c3cc81a90672052c0bd816d009a0d9c0d580a901a6006c0e54011801200d43a44009801a1cbc00482bd0ec216fc02785dd04f20034397800b086a012c0048019011621b4225829b07da0e3c2858010809f0024006872f001610d40ce804b00321e6405787cb06c617540278345075a0e941d08373003624dc0a580f500c1013e28b85150ac1012e36a80930daa002c0ce8435015e0a7c0bb87cb01ce1e62004c00b033a10d405787cb001a1cbc00487c100961d842db82f503da10643cc404b854e16fc177804b06a20e3c07c804902f6096c3d34009801600343978435033a013c2e587870d66022c43680090ec20bd45a180570316058455c861680130034397800b086a0674027808b10da064c05787cb064e172c15185bf05be198c315823d077201ac1c783df04f203e422482ef092601240a580d515aa0022035c3310591013e005800d0e5e091c09d806b009e1d82035c435033a02bc2db82f516861fc44fa8169068e0c2405582a5031e07545dd865a809f002c21a800d0e5e067405786d502ee1f2c14f838b05c61e4434d801f0f3202a420f80e4809303e417e80610f2207e415840178daa02f43a480af0231002e006872f00161d2431b82930ec205bc15e80ee80170124074804f0daa002c00b87870d660c3403540e9801a1cbc3e08019153a0d440b2406b8016005c05787cb009201ac3cc822d013f0d8c02d83ab09ce06b428a828480d701241a88331071e16f4115400b809e1b5400b800d00921cbc3c386b300d60b5415f835106621d841c78637153a1d243e08065001501ae480800d0e5e027c03587490c6e0a4c07780b3857a1d8204fc00d0e5e) (ReplayFast.packedGroup 6 0x12c02a85dd08960e8c4c3813501761d1202ac019029605340a381930696012c14f817500760024057805500a60b540bb8093057a17743ae83a304b603d409a82af004a057202ac14b007600240a680bb026a0e8c2ee404b80961b0438d808b04c5012e02580530d020152025c14d00b60f8400e816304b61c7434086c28033002400c8728808b1dcc05d876a803f002400f804501c61dea022c00f0012035c2d680450445003e00480d7001e1dec38f85ad05ae088c2928172808b149401f401f8066007a01fc0fb028d00ce12a8122803f007c025803300021494004814d0b5a088c04f8792806700fc05d801f00ce00fc00f80330e660b540bb829f043202c201fc009003e00cc3e286d90e9a1ccc045886d0326051a019c0090b5a05fc014c2d70e51007e014800902e61494087811f003e065c510402b8012060411e803301bd00a61c2838d00520d6c01485250056002410c803f02a2065c13f403f808a01f401f879d05b20252022c29f07f500a602280290095019e039803e80530e34014806700e70b5c3ce406780121ca439984570a5625aa022c02b070a032c0048044807f00fc38e404586b2037a01fc71b00b6053400e402b8056112c01f852512d6000201fc14d02e6012c02d803f008e0b5c075874c807f0ebc0b9402b871a0e14022835b008a1494004803f07be01f4033842f0b9200aa01fc52500aa014c01f8049010a09fa024c0f9009205ec0b6879101b5019e022852500120f7c039807d085e00ae0158067010b16b41118b6280fb053404f4079801205340c0809f105901ce1ef805b029a0a1a022c173008a012a033c74d04661d92025c05305ae09fa022c173070a0f7c02284410b92011c004814d026a04f41b681a501520b5c4a1874c808f1ccc162871c808b164402d814d07be16341c28009026a158412d807d0a7e112424985e5160a2a0201fc2d9010a03243a640338d3a0812015c71b04661c72014c14d0ac204f4112814d050a1582004c0730011009e01d85dd024a00fa004c02b001200a4013836503360534273823f006604c40a5803f821a0e3a019c02b033600240a6802700520d941ee816309ce00ec237807d0cd606e42ed4027804e00240a6802b033600cc20d803b0c26011412d803f09020e3c08c823f0a4605340da403f81862aaa019c41b08de202a015c0090056053c013402b801200ac01d8297168e2a740ad838e805700240138033033a00ac211818300f204a2015c033007e00240ce819b008a00ec013814d011a00ac1b28b47075600e427383cd044a138411f81ef009a0e3c1088280807f00cc0138009033a011401d808d00562d1c1e6803909c207bc0338021071d00ce0048027008e11dc211803f086a060c09484e3039e00cc58c40478012009c04680470e7a02bc3ca4047804e025c20d805b12fa011c146404582ea0022018c1ad02a5002600080f10011007e087811f1445002600080090096007c01882c1008a1d42018c19b029a0604452803080f301a423484dc802309240a181d90021007e0cd8027029a0a7c0c0823d006207340e283db031a007c0d6858d03de013449e807d00f208440a440738172009a025c0270172012a014c08d004f009c014803b030900a60048027008a00a416b80ef0ef500a60048045004e0274077876a804f00a40398026803300640ba407382ea026c0cd80730076053407d81470272046452f813080e7066c391813f01f6057c07e8a4d07b623b4039816280df067405f4027804e0002014c02900de00fc39e802900de02f401f80a5014600fc17583650f2a1dac1768322817b02f401fc15f007e055408c838e814b11dc01d80c5014a030e0928130817b00ec391804503221daa052c3db082e045a037c02902ea01bc05283e50032208a052c1450149015602a86c0814b03ec1f280a500321c6a052c3e5015e0064395406f805204fc0ba806f0e46026e1f2801880df04e40a68103023204c4237803b05d6033a013c5cb00120b5c0c08027009601bc09f819b029a044c08583dd01360d9409b831300f2163204dc19b029a05ac273406f804e012c0cd814d006206341ed80a508d201a44444027801202f4004802700960ed403782d9013501be00482d9027e053401883dd031a09cc179842d01ee0784224404b800200a4004806f0096108c082404b80de00243938029001201bc16b8181027e012c169876a809702bc004814d006209cc17b82cd0ee500a6004806f008a1ce43bd80c705ae0934022877b0302011439c813f01aa0b6404d80ff008a00a40618773169a012c171804103ae1fd2063c009008a097405780e1018e1daa037c06f000105ae0a6814702261454085835a80df05ac037808d0e7901be0b5800900de0f7416c82f880df00240b5806f017b0b5c0c0406f80120b5c00482d9015e05340378031822600c4098406f82ee01bc13980bd08fa2dba0b5c027000102f61ed80f9017a24ca013c02701e30b5c004402780020604004809d05b2009a068c14d114a00743aa4027813605bc0188131047a09cc07b811b02da05ec013804d035a071a04ec0fd02dd002604e80f100120a3c0b5400982be04fc42083dd0012034428c835a80130c6400440b7816e0022094c1290011061610d8008811b0234004418184160022065c0cb001105f6195800882eb))) (q (q (ReplayFast.packedGroup 6 0x61c06b8003029a2f04051800d0ea2007410b805b03ed003601f8167075e05d2002c015000200340028081002e066c01d803100320044190824b002608fc1c7846b07c6087200cc081010e05d416a8175059e1c7a00bc03b021a10a2002c01500020034002806f010200ec004814d00622d1c2fa801103fa07bc42f8017026a04640ab40178072008c17240118102066c01d8281004201a41c7400d801200540008175001a035c001871f0012035c001876b0012035c00182d5008605541598125075e0e3a006c015000210d40ba800d0306089c14f8017000a0b0c3aa400d802a00040ba800d000a0b54391400d814610d40ba81bd001a044438d400d800a0b54006871d042e007a006c43506ea262c2358a4c800b10d401d82b30bb5000600080051782002400a80050032003406b814d01f6044c1a5801108ca261c0fb8009004a0852006c03f029a03ec08983a504920a6403180b715a200341ad40198002001400c800901c603ec0a68113069600fc292801b08ca261c01980450635006e01980d680330014008c0fb0132074a002c0050001001e0048792800b001c16c8004800f001c399800500220b4c38f4011802a00c42fa819b05b60044163871c800f001439982db0012038c38f87290e461a8c390871b0196001c35f400d83de0082005c1b30e3d001600287230f3a0b5c004814d030220b2002c0150032006c0028893000a002c1da800c801700141da8009004a001413b822f00160744362400b8302035c04580e1025621b44bc83d3001500960cd81c306c60f8401e40058012035c38f80910e66001435f82bb0e3a003612d800c8037005400c8031008200040178127049208f4027806d03dd006600480150032006c071877b0912002400d80e303ce06f4012817901c9009600480d7005a093413b822f0ed21aa42d682d700521dcc03c81728037002406b81f30e3d0066004801500e2009400c801b006e1d0c106874c803700d438d4019802a006400d874d05ae1c6a012c071004900de01b820d000100de004814d0eb61b3c17a8b4d0f7a016c1b184d6806b1c743998327037a00d402380ca806b16b4351872100121ca435f8029003f0304395401b802a006401b801f002a006400d873300fa1cac0de80710b5a1a8c39083270052009435f402987a602b4344808f12ca128417d8361025a19cc0448567025d007e00a80190036000416b80150a5601c400f4025853e005a00fc96b08960534083834b01ea046c04180e710ae1caa00dc00900521f1200cc071064e00240b9823d021e047c000801902d2036451040198552012200ac01b003e006400a819b0012053407d8113069600fc08c810d02ea00ec06b8025000a0adc5e086c304a6207c13683d114c100960a68a5f13c9006e00f801901f62f0400480d7029a006c117401f8012006400a805f0e3e007c012802b85aa05d2012c00900be1dac018800900be1c7c0de819b029a05540ba87390012035c01286c5006a02ec3b9802b12f2261c041834b020e046408e89e501ee046a015c175089604944f2802b00870af43a8402b829a2292012c00901ae053408082bd0282139c3a881a50d320b8c05a401f8032002402f871f01ae05343bd82d70302006e08981030696149422b89690445006601980150032006c00f871a8037005400c801b003f01bc16a819d0076056c028401b802a006400487290d461c840ce803b033600c45a3801b08b20c7435f893d0e460a7c004872900760534076802512f2020c06680dc803700ec0ad85db04f2276a00cc009002a00c400c87430e9a1c6c16b801e8033005400c801b005600dc0de8a7d064e053439987210e461cac22b82c5024e0b6c4c3897900ae050c0ec834b010614ac111856f020e010c35f829f02ee009419c80dd0212146c0fa404394c6248c056812f05fe069c13d402b806200ac00f87cf09b202ac03286d88063066c0ee803080571ccc3958457130e0d2c0b7401b803600ac391803785ae0002015c14d0ac2077400082db024e076405a401b837a006c01b802b0a4a010c16c80008087000422b81710d4e05dc04586c8806f05342b081dd0002007e16c807702e1006e3998723027a06940b9852502d2088c03a856f1311006600487c500121ca412381bd002a006416b80090f2608f400487bd0d5a0c9c0cd814d01961b3c491822904f6069410781210282091400d835f06d614fc56780d30b4a037c0b084c30a4a08d42b1401985ae091c0048173021e047c5108793027a268c03a4015802a006400480d7007e061c05780030ee601f43b540198012005400f805f0e7202bc3b9805b029a00743a883e104b6058a00ac033003e0064025810d0232005401b873b13aa10c4021874500fa1cf2021c59109322714343805d06c215041034037815e05f408c810d00a60b5402a838f04f21e540bb829f004a233c01b804304860ce41d78294806f00dc02680f300c1015602d80bb01a20e3a029c0e900a5005600f804b02fa046408680150e36275415e83af0e6d005600f804b02fa046408680af002a014c1c782bd075e1d7200ac01f009601f40be8119021a164400c8723002a0b540048343029a016c00e86c9071e1d54045843107be09e407c886d126606541098311092604cc2f4404b803e006401d8009029a051c0a581930696) (ReplayFast.packedGroup 3 0x94403d81af03120a3c4ec4003800202e40048005042a002400280d7001608bc0018001001a0024003813b01ae01ec0d780a7004a0d7c0fb896505ae02a40c082590516079415a400d800a002406b800b045e000402f86c5035e04f4130400780f605340ee81b0800b03bc0004003801200b400280030ef60b6438f4003800a000c3ce82d90e450016004802d000a1dec3b58001001200b438f80d70b220b043a88257035e0564053813d0a7e0d7c070811512ca0b8c0354005800a01c400187230f3a08340034005800203bc0074003843e00060008005029a00fc001819b0076297c0b34003802a000400280330012)) (q (ReplayFast.packedGroup 2 0x403d8155001600340d780b304b20e3c1f18162801b04ec00480d701161da4001803b0b96000403d814d001a0acc15e875104ae058c01383d10862222c1cb807f08ce0b8c184400d8012035c001800100f60af43a8825702c60f4414b888b08960592005c03b02fa17740a3844b13e1000e00180078002) (ReplayFast.packedGroup 1 0xe000405c8009000a000c050871f0056000400180590012085400480d70006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368967 : (runProg 6 (evenMask 217) (s2368967,get4 s2368967 0) p2368967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h28 h30 h44 h52 h56 h58 h60 h64 h73 h84 h94 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2368967 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z1126 u94 94),(R (R Z2193 u44 44) u171 171),Z3262⟩,⟨(R u73 Z436 73),Z1388,Z2372,Z3666⟩,⟨Z652,Z1580,(R Z2642 u116 116),Z4001⟩,⟨Z801,(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121),Z4085⟩⟩,⟨⟨Z185,(R u71 Z1171 71),Z2260,Z3324⟩,⟨Z479,(R Z1443 u124 124),Z2401,Z3901⟩,⟨(R Z704 u94 94),Z1600,(R u101 Z2745 101),Z4020⟩,⟨(R u84 Z905 84),(R u101 Z1934 101),(R u121 Z3038 121),Z4114⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1222,(R u101 Z2316 101),Z3425⟩,⟨Z529,(R u30 Z1507 30),Z2439,Z3943⟩,⟨(R u71 Z746 71),(R Z1658 u94 94),(R u56 Z2808 56),Z4040⟩,⟨(R u84 Z1010 84),Z2011,(R u121 Z3142 121),(R Z4134 u50 50)⟩⟩,⟨⟨(R u7 Z344 7),(R u30 Z1305 30),Z2346,Z3599⟩,⟨Z595,(R u30 Z1525 30),Z2486,Z3963⟩,⟨Z776,(R (R Z1788 u36 36) u51 51),(R u56 Z2875 56),(R Z4059 u50 50)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u121 (R u73 Z2106 73) 121),Z3211,(R Z4160 u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1135 7),Z2215,Z3300⟩,⟨Z455,Z1392,Z2376,Z3750⟩,⟨Z679,Z1584,Z2646,Z4006⟩,⟨Z809,(R u101 Z1895 101),(R u121 Z2943 121),(R Z4093 u51 51)⟩⟩,⟨⟨Z247,Z1177,(R Z2270 u124 124),Z3351⟩,⟨Z493,Z1488,Z2409,Z3909⟩,⟨(R u7 Z716 7),(R u30 Z1608 30),(R u56 Z2767 56),Z4025⟩,⟨(R (R Z940 u20 20) u51 51),(R u101 Z1939 101),(R Z3050 u124 124),Z4118⟩⟩,⟨⟨(R u71 Z331 71),(R u57 Z1242 57),Z2325,Z3449⟩,⟨(R Z544 u67 67),(R u30 Z1511 30),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3948 u36 36)⟩,⟨Z754,(R u37 (R u1 Z1678 1) 37),Z2843,(R Z4044 u50 50)⟩,⟨(R (R u84 Z1020 84) u116 116),Z2052,(R u121 Z3150 121),Z4140⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1337 u94 94) u122 122),Z2356,Z3610⟩,⟨Z599,Z1558,(R u121 Z2519 121),(R Z3968 u36 36)⟩,⟨Z782,Z1846,(R u57 Z2921 57),Z4065⟩,⟨(R u30 Z1087 30),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3234 u64 64) u191 191),(R u30 Z1087 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1148 7),Z2220,(R Z3313 u124 124)⟩,⟨(R Z461 u9 9),Z1423,Z2381,Z3756⟩,⟨Z687,Z1589,(R u37 Z2716 37),Z4010⟩,⟨(R u1 Z827 1),Z1905,(R u60 (R u57 Z3000 57) 60),(R Z4104 u36 36)⟩⟩,⟨⟨Z289,(R u56 Z1197 56),Z2276,Z3382⟩,⟨(R Z514 u9 9),(R Z1497 u94 94),Z2418,Z3925⟩,⟨(R u7 Z725 7),Z1639,Z2788,(R Z4029 u51 51)⟩,⟨Z961,(R u37 (R u7 Z1962 7) 37),(R u57 Z3112 57),(R Z4122 u51 51)⟩⟩,⟨⟨(R u7 Z335 7),(R u121 Z1265 121),Z2333,Z3495⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u30 Z1515 30),Z2471,Z3952⟩,⟨Z765,Z1749,(R Z2855 u120 120),Z4050⟩,⟨Z1030,Z2064,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4146⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1341,Z2362,Z3641⟩,⟨Z628,Z1563,(R (R Z2588 u116 116) u122 122),Z3972⟩,⟨Z790,(R Z1865 u116 116),(R u57 Z2926 57),Z4070⟩,⟨Z1105,(R Z2164 u122 122),Z3245,Z1105⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1163 71),Z2251,Z3318⟩,⟨(R u73 Z472 73),(R u84 Z1431 84),Z2388,Z3866⟩,⟨(R Z699 u94 94),Z1594,(R u101 Z2734 101),Z4016⟩,⟨(R Z885 u20 20),(R u37 Z1911 37),(R u57 Z3012 57),(R (R Z4108 u36 36) u50 50)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1210,(R u101 Z2304 101),Z3388⟩,⟨(R u73 Z522 73),(R u30 Z1503 30),Z2430,Z3937⟩,⟨(R u71 Z739 71),(R Z1653 u94 94),Z2799,Z4035⟩,⟨(R u84 Z999 84),(R u101 (R u71 Z1988 71) 101),(R u121 Z3132 121),Z4130⟩⟩,⟨⟨(R u7 Z340 7),(R u121 (R u73 Z1277 73) 121),Z2342,Z3506⟩,⟨Z587,(R u30 Z1519 30),Z2480,Z3958⟩,⟨Z771,(R (R Z1760 u66 66) u97 97),(R u56 Z2862 56),Z4055⟩,⟨Z1053,(R u121 Z2093 121),(R (R Z3206 u94 94) u122 122),Z4152⟩⟩,⟨⟨(R u73 (R u65 Z427 65) 73),(R (R Z1364 u28 28) u155 155),Z2368,Z3651⟩,⟨Z635,Z1569,(R (R Z2593 u116 116) u122 122),Z3978⟩,⟨Z797,(R Z1870 u116 116),(R u121 Z2935 121),(R Z4074 u51 51)⟩,⟨Z1112,(R Z2169 u122 122),Z3258,Z1112⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R Z1127 u94 94),(R (R Z2194 u44 44) u171 171),Z3263⟩,⟨Z440,Z1389,Z2373,Z3670⟩,⟨(R u30 Z664 30),Z1581,(R Z2643 u116 116),Z4002⟩,⟨Z803,(R u101 Z1889 101),(R u121 Z2940 121),Z4087⟩⟩,⟨⟨(R u84 Z186 84),(R u71 Z1172 71),Z2262,Z3325⟩,⟨Z482,Z1447,Z2404,Z3903⟩,⟨(R u7 Z710 7),Z1604,Z2748,(R Z4022 u36 36)⟩,⟨Z908,(R u101 Z1936 101),(R u121 Z3039 121),Z4115⟩⟩,⟨⟨(R u71 Z320 71),(R u84 Z1225 84),(R u101 Z2317 101),Z3427⟩,⟨(R u73 Z531 73),(R u30 Z1508 30),Z2444,Z3944⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1666 1) 37),(R u56 Z2810 56),Z4041⟩,⟨(R u84 Z1017 84),(R u56 Z2025 56),(R u121 Z3143 121),(R Z4135 u51 51)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2347,Z3601⟩,⟨Z596,Z1553,Z2487,Z3964⟩,⟨Z777,Z1799,(R (R (R u56 Z2883 56) u64 64) u184 184),(R Z4060 u51 51)⟩,⟨(R (R Z1075 u69 69) u81 81),(R u121 (R u73 Z2109 73) 121),Z3226,(R Z4161 u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1139 7),Z2217,Z3306⟩,⟨Z456,Z1393,Z2377,Z3753⟩,⟨Z680,Z1585,Z2700,Z4007⟩,⟨(R u1 Z814 1),(R u101 Z1896 101),(R u121 Z2944 121),Z4099⟩⟩,⟨⟨(R Z269 u5 5),Z1182,(R Z2273 u124 124),Z3353⟩,⟨Z499,(R Z1494 u94 94),Z2411,Z3918⟩,⟨(R u7 Z720 7),(R u30 Z1609 30),(R u56 Z2768 56),Z4026⟩,⟨(R u84 Z948 84),(R u101 Z1940 101),Z3105,Z4119⟩⟩,⟨⟨(R u71 Z332 71),(R u57 Z1244 57),Z2329,Z3469⟩,⟨Z546,(R u30 Z1512 30),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3949⟩,⟨Z758,Z1712,Z2845,(R Z4045 u51 51)⟩,⟨(R (R u84 Z1021 84) u116 116),Z2055,Z3158,(R Z4141 u50 50)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1338 u122 122),Z2358,Z3613⟩,⟨(R (R Z621 u5 5) u9 9),Z1559,(R u121 Z2525 121),Z3969⟩,⟨Z785,Z1848,(R u57 Z2922 57),(R Z4067 u36 36)⟩,⟨(R u30 Z1094 30),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3235 u64 64) u191 191),(R u30 Z1094 30)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1149 7),Z2221,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u73 Z467 73),(R u84 Z1425 84),Z2382,Z3757⟩,⟨Z691,Z1590,(R Z2722 u181 181),(R Z4011 u50 50)⟩,⟨Z864,(R u37 Z1906 37),(R u60 (R u57 Z3002 57) 60),(R Z4105 u36 36)⟩⟩,⟨⟨Z293,(R u56 Z1202 56),(R u37 Z2278 37),Z3384⟩,⟨(R Z515 u9 9),(R Z1498 u94 94),Z2420,(R Z3927 u50 50)⟩,⟨(R Z728 u143 143),Z1641,Z2796,Z4032⟩,⟨(R (R Z969 u67 67) u81 81),(R u37 (R u7 Z1971 7) 37),(R u57 Z3116 57),(R Z4123 u51 51)⟩⟩,⟨⟨(R u7 Z336 7),(R u121 Z1268 121),Z2335,Z3500⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u30 Z1516 30),Z2473,Z3953⟩,⟨Z768,Z1750,(R Z2856 u120 120),Z4051⟩,⟨(R Z1044 u5 5),(R u57 Z2067 57),Z3187,(R Z4147 u50 50)⟩⟩,⟨⟨(R u73 (R u65 Z421 65) 73),Z1353,Z2365,Z3644⟩,⟨Z629,Z1565,(R (R Z2589 u116 116) u122 122),Z3973⟩,⟨Z794,(R Z1867 u116 116),(R u57 Z2927 57),Z4071⟩,⟨Z1106,(R Z2166 u122 122),Z3246,Z1106⟩⟩⟩,⟨⟨⟨Z141,(R u71 Z1165 71),Z2253,Z3319⟩,⟨(R u73 Z473 73),Z1432,Z2389,Z3868⟩,⟨(R Z701 u94 94),Z1595,(R u101 Z2736 101),Z4017⟩,⟨(R (R Z887 u20 20) u50 50),(R u37 Z1913 37),(R u57 Z3015 57),(R (R Z4109 u36 36) u51 51)⟩⟩,⟨⟨(R u7 Z306 7),(R u84 Z1213 84),(R u101 Z2307 101),Z3390⟩,⟨(R u73 Z523 73),(R u30 Z1504 30),Z2432,Z3939⟩,⟨(R u71 Z740 71),(R Z1654 u94 94),(R Z2802 u120 120),Z4036⟩,⟨(R u84 Z1001 84),(R u101 (R u71 Z1997 71) 101),(R u121 Z3136 121),Z4131⟩⟩,⟨⟨(R u7 Z341 7),(R u121 (R u73 Z1280 73) 121),Z2343,Z3521⟩,⟨Z588,(R u30 Z1520 30),Z2483,Z3959⟩,⟨Z773,(R (R Z1761 u66 66) u97 97),(R u56 (R u52 Z2865 52) 56),Z4056⟩,⟨Z1058,(R u121 Z2096 121),(R (R Z3207 u94 94) u122 122),(R (R Z4153 u50 50) u51 51)⟩⟩,⟨⟨(R u73 (R u65 Z428 65) 73),(R (R Z1365 u28 28) u155 155),Z2369,Z3661⟩,⟨(R u73 Z637 73),Z1571,Z2633,Z3979⟩,⟨Z798,(R u37 Z1873 37),(R u121 Z2936 121),Z4077⟩,⟨Z1121,Z2170,Z3259,Z1121⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z1128 u94 94),(R (R Z2195 u44 44) u171 171),Z3293⟩,⟨Z452,Z1390,Z2374,Z3742⟩,⟨(R u30 Z668 30),Z1582,(R Z2644 u116 116),Z4003⟩,⟨Z804,(R u101 Z1891 101),(R u121 Z2941 121),Z4089⟩⟩,⟨⟨(R u84 Z187 84),(R u71 Z1174 71),Z2264,Z3327⟩,⟨Z485,(R Z1473 u157 157),Z2406,Z3905⟩,⟨(R u7 Z713 7),Z1605,Z2753,Z4023⟩,⟨Z917,(R u101 Z1937 101),(R u121 Z3040 121),Z4116⟩⟩,⟨⟨(R u71 Z321 71),Z1235,(R u101 Z2320 101),Z3430⟩,⟨(R u73 Z535 73),(R u30 Z1509 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3945⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1672 1) 37),(R u56 Z2815 56),Z4042⟩,⟨(R (R u84 Z1018 84) u116 116),Z2026,(R u121 Z3144 121),Z4138⟩⟩,⟨⟨(R u71 Z364 71),Z1328,Z2348,Z3602⟩,⟨Z597,Z1554,Z2488,Z3965⟩,⟨Z778,(R (R Z1813 u67 67) u97 97),(R u57 Z2919 57),Z4063⟩,⟨Z1076,Z2117,(R (R Z3232 u64 64) u191 191),Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1141 7),Z2218,(R (R Z3311 u120 120) u124 124)⟩,⟨Z459,Z1421,Z2378,Z3754⟩,⟨Z682,Z1586,(R u37 Z2703 37),Z4008⟩,⟨(R u1 Z821 1),(R u101 Z1901 101),(R (R u121 Z2945 121) u122 122),Z4101⟩⟩,⟨⟨(R Z270 u5 5),(R u56 Z1191 56),(R Z2274 u124 124),Z3372⟩,⟨Z503,(R Z1495 u94 94),Z2412,Z3921⟩,⟨(R u7 Z722 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2784,Z4027⟩,⟨(R u84 Z950 84),(R u101 Z1941 101),(R u57 Z3106 57),(R Z4120 u50 50)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u57 Z1248 57),Z2330,Z3488⟩,⟨Z547,(R u30 Z1513 30),Z2463,Z3950⟩,⟨Z759,Z1730,Z2847,Z4048⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z2058 u120 120),(R u30 Z3168 30),(R Z4142 u51 51)⟩⟩,⟨⟨Z386,(R (R Z1339 u94 94) u122 122),Z2359,Z3632⟩,⟨(R (R Z625 u5 5) u9 9),Z1560,(R (R Z2537 u81 81) u97 97),Z3970⟩,⟨Z787,Z1851,(R u57 Z2924 57),Z4068⟩,⟨(R Z1099 u150 150),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3236 u64 64) u191 191),(R Z1099 u150 150)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1158 71),Z2222,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u73 Z469 73),Z1426,Z2383,Z3823⟩,⟨Z693,Z1591,(R u101 Z2729 101),(R Z4012 u51 51)⟩,⟨Z869,(R u37 Z1907 37),(R u60 (R u57 Z3003 57) 60),(R Z4106 u36 36)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z1203 u20 20),(R u37 Z2291 37),Z3385⟩,⟨(R Z519 u9 9),(R u30 Z1501 30),Z2424,(R Z3929 u51 51)⟩,⟨(R u71 Z733 71),Z1650,Z2797,Z4033⟩,⟨(R u84 Z997 84),(R u37 (R u7 Z1973 7) 37),(R u57 Z3117 57),Z4128⟩⟩,⟨⟨(R u7 Z338 7),(R u121 (R u73 Z1271 73) 121),Z2340,Z3501⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u30 Z1517 30),Z2475,(R Z3954 u50 50)⟩,⟨Z769,Z1752,(R Z2857 u120 120),(R Z4053 u36 36)⟩,⟨(R Z1046 u5 5),(R u57 Z2070 57),Z3198,(R Z4148 u51 51)⟩⟩,⟨⟨(R u73 (R u65 Z422 65) 73),(R (R Z1362 u28 28) u155 155),Z2366,Z3645⟩,⟨(R u73 Z631 73),Z1566,(R (R Z2591 u116 116) u122 122),(R Z3974 u50 50)⟩,⟨Z795,(R Z1868 u116 116),(R u57 Z2928 57),Z4072⟩,⟨Z1108,(R Z2167 u122 122),Z3247,Z1108⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R u71 Z1167 71),Z2254,Z3321⟩,⟨(R u73 Z476 73),(R u84 Z1434 84),Z2392,Z3895⟩,⟨(R Z702 u94 94),Z1597,(R u101 Z2738 101),Z4018⟩,⟨(R u84 Z901 84),(R u101 Z1932 101),(R u121 Z3036 121),(R Z4112 u36 36)⟩⟩,⟨⟨(R u7 Z315 7),(R u84 Z1219 84),(R u101 Z2310 101),Z3413⟩,⟨Z525,(R u30 Z1505 30),Z2433,Z3941⟩,⟨(R u71 Z742 71),(R Z1655 u94 94),(R Z2803 u120 120),(R Z4038 u36 36)⟩,⟨(R u84 Z1002 84),(R u101 (R u71 Z1999 71) 101),(R u121 Z3137 121),Z4132⟩⟩,⟨⟨(R u7 Z342 7),Z1288,Z2344,Z3524⟩,⟨Z593,(R u30 Z1521 30),Z2484,Z3961⟩,⟨Z774,(R (R Z1763 u66 66) u97 97),(R u56 (R u52 Z2866 52) 56),Z4057⟩,⟨Z1064,(R u121 (R u73 Z2100 73) 121),(R (R Z3209 u94 94) u122 122),(R Z4156 u50 50)⟩⟩,⟨⟨(R u73 (R u65 Z430 65) 73),(R (R Z1366 u28 28) u155 155),Z2370,Z3663⟩,⟨Z641,Z1572,Z2640,Z3999⟩,⟨Z799,(R u37 Z1879 37),(R u121 Z2937 121),Z4078⟩,⟨(R Z1123 u94 94),Z2185,Z3260,(R Z1123 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1129,Z2211,Z3294⟩,⟨Z453,Z1391,Z2375,Z3746⟩,⟨(R Z674 u142 142),Z1583,(R Z2645 u116 116),(R Z4005 u36 36)⟩,⟨Z806,(R u101 Z1892 101),(R u121 Z2942 121),(R Z4091 u50 50)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u71 Z1175 71),Z2267,Z3328⟩,⟨(R Z492 u66 66),Z1487,Z2408,Z3907⟩,⟨(R u7 Z714 7),Z1606,(R u56 Z2755 56),Z4024⟩,⟨Z928,(R u101 Z1938 101),(R u121 Z3041 121),Z4117⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1239 57),(R u101 Z2322 101),Z3443⟩,⟨Z538,(R u30 Z1510 30),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3946⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1677 1) 37),Z2821,Z4043⟩,⟨(R (R u84 Z1019 84) u116 116),(R u56 Z2031 56),(R u121 Z3149 121),Z4139⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1336 u94 94) u122 122),Z2353,Z3604⟩,⟨Z598,Z1557,(R u121 Z2516 121),Z3966⟩,⟨Z779,(R (R Z1814 u67 67) u97 97),(R u57 Z2920 57),Z4064⟩,⟨(R u30 Z1081 30),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3233 u64 64) u191 191),(R u30 Z1081 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1146 7),Z2219,(R (R Z3312 u120 120) u124 124)⟩,⟨Z460,(R u84 Z1422 84),Z2380,Z3755⟩,⟨Z685,Z1588,(R u37 Z2712 37),Z4009⟩,⟨(R u1 Z823 1),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2999,(R Z4103 u36 36)⟩⟩,⟨⟨Z287,Z1196,(R Z2275 u124 124),Z3373⟩,⟨Z512,(R Z1496 u94 94),Z2414,Z3923⟩,⟨(R u7 Z723 7),Z1637,Z2786,(R Z4028 u50 50)⟩,⟨(R u84 Z952 84),Z1958,(R u57 Z3111 57),(R Z4121 u50 50)⟩⟩,⟨⟨Z334,(R u57 Z1250 57),Z2332,Z3491⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u30 Z1514 30),Z2464,Z3951⟩,⟨Z764,(R (R Z1735 u36 36) u50 50),Z2850,Z4049⟩,⟨Z1023,(R Z2060 u120 120),(R u30 Z3178 30),Z4145⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),(R (R Z1340 u94 94) u122 122),Z2361,Z3633⟩,⟨(R u73 Z626 73),Z1562,Z2577,Z3971⟩,⟨Z788,Z1853,(R u57 Z2925 57),Z4069⟩,⟨Z1103,Z2145,Z3244,Z1103⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1161 71),Z2250,Z3317⟩,⟨(R u73 Z470 73),(R u84 Z1428 84),Z2385,Z3854⟩,⟨Z696,Z1592,(R u101 Z2732 101),Z4015⟩,⟨Z881,(R u37 Z1910 37),(R u57 Z3011 57),(R Z4107 u36 36)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u84 Z1209 84),(R u37 Z2294 37),Z3386⟩,⟨(R u73 Z520 73),(R u30 Z1502 30),Z2427,Z3935⟩,⟨(R u71 Z736 71),Z1652,Z2798,Z4034⟩,⟨(R u84 Z998 84),(R u37 (R u7 Z1974 7) 37),(R u57 Z3118 57),Z4129⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z1274 121),Z2341,Z3505⟩,⟨Z579,(R u30 Z1518 30),Z2477,(R Z3955 u51 51)⟩,⟨Z770,Z1755,(R u56 (R u52 Z2860 52) 56),Z4054⟩,⟨Z1051,(R u57 Z2076 57),(R Z3205 u122 122),Z4151⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R (R Z1363 u28 28) u155 155),Z2367,Z3649⟩,⟨(R u73 Z632 73),Z1568,(R Z2592 u122 122),(R Z3975 u51 51)⟩,⟨Z796,(R Z1869 u116 116),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4073 u50 50)⟩,⟨Z1109,(R Z2168 u122 122),Z3257,Z1109⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R u71 Z1169 71),Z2258,Z3322⟩,⟨Z478,(R u84 Z1437 84),Z2394,Z3897⟩,⟨(R Z703 u94 94),Z1598,(R u101 Z2742 101),Z4019⟩,⟨(R u84 Z903 84),(R u101 Z1933 101),(R u121 Z3037 121),(R Z4113 u36 36)⟩⟩,⟨⟨(R u7 Z316 7),(R u84 Z1220 84),(R u101 Z2311 101),Z3424⟩,⟨Z526,(R u30 Z1506 30),Z2435,Z3942⟩,⟨(R u71 Z745 71),(R Z1656 u94 94),Z2806,Z4039⟩,⟨(R u84 Z1004 84),(R u101 (R u71 Z2000 71) 101),(R u121 Z3138 121),Z4133⟩⟩,⟨⟨(R u7 Z343 7),(R u30 Z1293 30),Z2345,Z3545⟩,⟨Z594,(R u30 Z1524 30),Z2485,Z3962⟩,⟨Z775,Z1765,(R u56 Z2869 56),Z4058⟩,⟨(R (R Z1070 u69 69) u81 81),(R u121 Z2102 121),(R (R Z3210 u94 94) u122 122),(R Z4157 u50 50)⟩⟩,⟨⟨(R u73 (R u65 Z431 65) 73),Z1385,Z2371,Z3665⟩,⟨(R u73 Z644 73),Z1577,(R Z2641 u116 116),Z4000⟩,⟨Z800,(R u37 Z1880 37),(R u121 Z2938 121),Z4082⟩,⟨(R Z1124 u94 94),(R (R Z2191 u44 44) u171 171),Z3261,(R Z1124 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2368967 ok2368967)
