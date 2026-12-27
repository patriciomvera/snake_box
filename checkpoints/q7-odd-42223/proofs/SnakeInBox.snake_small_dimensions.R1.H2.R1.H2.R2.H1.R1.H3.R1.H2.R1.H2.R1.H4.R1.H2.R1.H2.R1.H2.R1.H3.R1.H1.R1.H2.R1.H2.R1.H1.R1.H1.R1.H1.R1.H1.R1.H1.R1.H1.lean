import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1157564759124345024) (lf 286725) (lf 286725)) (node (lf 97867944738979) (lf 1867876) (lf 97867944738979) (lf 97867944738979)) (lf 106115691405471) (lf 1008928926708973726)) (node (node (lf 11879587985) (lf 3178789) (lf 11879587985) (lf 11879587985)) (lf 10994736874783114616866) (lf 5436399625) (lf 57731273498665)) (node (node (lf 1261021641035644936) (lf 3195211) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 62125695688745) (lf 14698602707) (lf 69826572574767)) (node (node (lf 4228112407) (lf 3359091) (lf 4228112407) (lf 4228112407)) (lf 105015777091751) (lf 14967070875) (lf 8389615723))) (node (node (node (lf 2751537157) (lf 3449251) (lf 2751537157) (lf 2751537157)) (lf 56628540153895) (lf 9371810785588483047582) (lf 123710025212065)) (node (node (lf 7748434236364146507923) (lf 3309867) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 59926672416811) (lf 1925339) (lf 16846266603)) (node (node (lf 10404368998033204142098) (lf 3424599) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 132503030849709) (lf 121510599237781) (lf 1144046262788374702)) (node (node (lf 35736342749213) (lf 3359103) (lf 35736342749213) (lf 35736342749213)) (lf 34638710399027) (lf 68725987057693) (lf 16846119099))) (node (node (node (lf 9887797112474236461060) (lf 3326223) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1035927981531660455) (lf 141300197744801) (lf 6913024035)) (node (node (lf 117108525703317) (lf 3424567) (lf 117108525703317) (lf 117108525703317)) (lf 96768634470540) (lf 15906480325) (lf 62129722466349)) (node (node (lf 15944730714125) (lf 3408225) (lf 15944730714125) (lf 15944730714125)) (lf 1466419) (lf 1540282755446259734) (lf 132507192107185)) (node (node (lf 88521357631641) (lf 131951865233436) (lf 88521357631641) (lf 88521357631641)) (lf 35738222026781) (lf 139103322218701) (lf 2089087))) (node (node (node (lf 3288473613) (lf 3424537) (lf 3288473613) (lf 3288473613)) (lf 10920940892388331913224) (lf 55531042086981) (lf 1892455)) (node (node (lf 118207768879251) (lf 3408193) (lf 118207768879251) (lf 118207768879251)) (lf 91277957943850287122169894) (lf 132506252353741) (lf 139104396091565)) (node (node (lf 121506572230797) (lf 3506535) (lf 121506572230797) (lf 121506572230797)) (lf 12416606357) (lf 119311374647448) (lf 1666398938913718322)) (node (node (lf 7084274890716363292816) (lf 123157516910646) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823350956091) (lf 69825498701855) (lf 9445881521099734106302)))) (node (node (node (node (lf 1327250) (lf 3162371) (lf 1327250) (lf 1327250)) (node (lf 24741763391493) (lf 138554572243056) (lf 24741763391493) (lf 24741763391493)) (lf 140200686117047) (lf 1843297)) (node (node (lf 1543675923) (lf 3227943) (lf 1543675923) (lf 1543675923)) (lf 129204361732267) (lf 7046995977) (lf 7584161893)) (node (node (lf 88520954912905) (lf 3440973) (lf 88520954912905) (lf 88520954912905)) (lf 62125695672361) (lf 1744981) (lf 13503521126143666995246)) (node (node (lf 10805829787) (lf 3539315) (lf 10805829787) (lf 10805829787)) (lf 9076653869361651925142) (lf 1810525) (lf 8523833435))) (node (node (node (lf 2751668233) (lf 3522821) (lf 2751668233) (lf 2751668233)) (lf 10847144912193109426215) (lf 35738356260897) (lf 141302345474265)) (node (node (lf 46731190509587) (lf 3440941) (lf 46731190509587) (lf 46731190509587)) (lf 33538393350157) (lf 5436448781) (lf 1941613)) (node (node (lf 102814874558611) (lf 3359067) (lf 102814874558611) (lf 102814874558611)) (lf 106114751766697) (lf 990910679573217428) (lf 62129856946281)) (node (node (lf 18143888220177) (lf 3473791) (lf 18143888220177) (lf 18143888220177)) (lf 94905178124558541550665770) (lf 68725718491165) (lf 1711436586065690716))) (node (node (node (lf 112711552966797) (lf 3490065) (lf 112711552966797) (lf 112711552966797)) (lf 57727112241189) (lf 869299194036617376) (lf 55531981545509)) (node (node (lf 1237015) (lf 3359035) (lf 1237015) (lf 1237015)) (lf 129753983303820) (lf 15906480269) (lf 68726792233005)) (node (node (lf 51129505521685) (lf 3514795) (lf 51129505521685) (lf 51129505521685)) (lf 3959840803) (lf 122609976631447) (lf 1153054011731837136)) (node (node (lf 123705863954585) (lf 102265856147496) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860061) (lf 121510330736797) (lf 1720444884832075838))) (node (node (node (lf 5435957257) (lf 3195163) (lf 5435957257) (lf 5435957257)) (lf 96768366002312) (lf 125908377247941) (lf 13208364209916567371814)) (node (node (lf 118209782210711) (lf 3522881) (lf 118209782210711) (lf 118209782210711)) (lf 16040468655) (lf 123159329734800) (lf 130307497500845)) (node (node (lf 8117288054694580748428) (lf 3178861) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1458324) (lf 6376104027) (lf 2056403)) (node (node (lf 8265006124671490523280) (lf 117660227125306) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 69823350956079) (lf 12913288357932669026334) (lf 9408965512754617893054)))) (node (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (lf 10773096719422698307588) (lf 105015911309471) (lf 12986944728738600452128)) (node (node (lf 82814444134824463330082835) (lf 3375401) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102816082649251) (lf 1477237857751449608) (lf 1925227)) (node (node (lf 7969822190145161576596) (lf 3375445) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737416572945) (lf 1531274456545771588) (lf 132507192090799)) (node (node (lf 10671579287) (lf 3219847) (lf 10671579287) (lf 10671579287)) (lf 12416639145) (lf 68725718605909) (lf 17114833147))) (node (node (node (lf 11275534473) (lf 3195149) (lf 11275534473) (lf 11275534473)) (lf 100617059377319) (lf 1441187619047702560) (lf 9445746397716005191840)) (node (node (lf 46731190509573) (lf 3457327) (lf 46731190509573) (lf 46731190509573)) (lf 59926403915789) (lf 7315628109) (lf 68726792478821)) (node (node (lf 120409073901723) (lf 3162463) (lf 120409073901723) (lf 120409073901723)) (lf 132504104607917) (lf 1761367) (lf 13577312605488510992464)) (node (node (lf 53328528777233) (lf 125354526933016) (lf 53328528777233) (lf 53328528777233)) (lf 94905178124557991190806554) (lf 139103322218715) (lf 1711436585126035516))) (node (node (node (lf 385041) (lf 3490067) (lf 385041) (lf 385041)) (lf 26940786647049) (lf 9445602264933327044768) (lf 13134550210374361710628)) (node (node (lf 30238650343447) (lf 3195197) (lf 30238650343447) (lf 30238650343447)) (lf 4228259887) (lf 7583965261) (lf 132507057873069)) (node (node (lf 85837127537679366701088780) (lf 3424613) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1532083) (lf 9076798002144061571222) (lf 1153054011731607728)) (node (node (lf 123705863938201) (lf 126455112319016) (lf 123705863938201) (lf 123705863938201)) (lf 68723570745373) (lf 8265136760400524181660) (lf 141304358887615))) (node (node (node (lf 82209907429036952849055752) (lf 3375389) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1400875) (lf 6912925767) (lf 135805726941351)) (node (node (lf 963870386419851410) (lf 3342663) (lf 963870386419851410) (lf 963870386419851410)) (lf 12819226791) (lf 6107603027) (lf 9298240007368015970476)) (node (node (lf 990879889489035404) (lf 3342703) (lf 990879889489035404) (lf 990879889489035404)) (lf 34638307680279) (lf 6107586587) (lf 17114783975)) (node (node (lf 6644080675) (lf 1572928) (lf 6644080675) (lf 6644080675)) (lf 69823216705591) (lf 140202833862875) (lf 141304358904033)))) (node (node (node (node (lf 13745036271621) (lf 3326211) (lf 13745036271621) (lf 13745036271621)) (lf 30239321546787) (lf 140200551833775) (lf 1585320401323032608)) (node (node (lf 10403111059) (lf 3506473) (lf 10403111059) (lf 10403111059)) (lf 1053944579064430763) (lf 876635) (lf 7449960491)) (node (node (lf 1269787) (lf 3490133) (lf 1269787) (lf 1269787)) (lf 91882494582086001678942224) (lf 1531274456545656852) (lf 140203773485287)) (node (node (lf 14966579351) (lf 3441021) (lf 14966579351) (lf 14966579351)) (lf 12953526425) (lf 68725987057749) (lf 17114816747))) (node (node (node (lf 42334217707533) (lf 3211535) (lf 42334217707533) (lf 42334217707533)) (lf 127005875298467) (lf 106115691389105) (lf 6913040483)) (node (node (lf 10537312403) (lf 3195187) (lf 10537312403) (lf 10537312403)) (lf 90673421238059478307651596) (lf 14832771277) (lf 62129722662989)) (node (node (lf 981886983952621714) (lf 3293535) (lf 981886983952621714) (lf 981886983952621714)) (lf 132503030800529) (lf 1540282755446358086) (lf 13577312605488242360368)) (node (node (lf 53330676293657) (lf 100066027552796) (lf 53330676293657) (lf 53330676293657)) (lf 1126004372998013082) (lf 139103053766813) (lf 140754468946156))) (node (node (node (lf 1433759) (lf 3277079) (lf 1433759) (lf 1433759)) (lf 10920940892388331929636) (lf 6778626117) (lf 1933541)) (node (node (lf 47832446984211) (lf 3277119) (lf 47832446984211) (lf 47832446984211)) (lf 7449468971) (lf 6510223377) (lf 139104396091621)) (node (node (lf 85837127663781805736230924) (lf 3359079) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12282388643) (lf 123709622509781) (lf 1007667)) (node (node (lf 106113677861009) (lf 100067101294636) (lf 106113677861009) (lf 106113677861009)) (lf 1564735) (lf 53332690034775) (lf 140204310388927))) (node (node (node (lf 14026940557) (lf 3359007) (lf 14026940557) (lf 14026940557)) (lf 58827831877675) (lf 5436399685) (lf 135255433986214)) (node (node (lf 18143619768329) (lf 3457353) (lf 18143619768329) (lf 18143619768329)) (lf 1450033) (lf 12470404365078758055954) (lf 69826572574827)) (node (node (lf 6375612447) (lf 3457393) (lf 6375612447) (lf 6375612447)) (lf 1396149973036711958) (lf 16846135515) (lf 16577781943)) (node (node (lf 6644129827) (lf 138552827412566) (lf 6644129827) (lf 6644129827)) (lf 69823216672799) (lf 140202833862815) (lf 141304224686273))))) (node (node (node (node (node (lf 286739) (lf 1157564759124213952) (lf 286739) (lf 286739)) (node (lf 24741763391523) (lf 131956831289446) (lf 24741763391523) (lf 24741763391523)) (lf 140200686117051) (lf 1144037465621479582)) (node (node (lf 14027071633) (lf 3227941) (lf 14027071633) (lf 14027071633)) (lf 10994736881380318601250) (lf 7047012361) (lf 7584161895)) (node (node (lf 1261025489527685128) (lf 3244363) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 62126769446959) (lf 14430134419) (lf 69826438324327)) (node (node (lf 6375596055) (lf 3391859) (lf 6375596055) (lf 6375596055)) (lf 105015777091735) (lf 14698569883) (lf 8389615707))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (lf 56628540137507) (lf 9371806279240076607646) (lf 123710025179345)) (node (node (lf 1220629) (lf 3326251) (lf 1220629) (lf 1220629)) (lf 59926403964965) (lf 15705260236) (lf 15906726059)) (node (node (lf 10404369013426501148690) (lf 3473751) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106114751783081) (lf 119311307415701) (lf 1144046262788341934)) (node (node (lf 35736342749209) (lf 3383707) (lf 35736342749209) (lf 35736342749209)) (lf 34638710399019) (lf 68725718556749) (lf 9372081034554964132026))) (node (node (node (lf 9887797121270329483268) (lf 3375377) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1035927981531652258) (lf 106115288670369) (lf 7181459491)) (node (node (lf 14295441557) (lf 3473719) (lf 14295441557) (lf 14295441557)) (lf 129754184655018) (lf 13758931085) (lf 68726792429645)) (node (node (lf 51129237069845) (lf 3440993) (lf 51129237069845) (lf 51129237069845)) (lf 3959873587) (lf 119311441748167) (lf 141303419363505)) (node (node (lf 106113677910173) (lf 1277980) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311931) (lf 123709890863261) (lf 69827243663455))) (node (node (node (lf 5435957261) (lf 3473689) (lf 5435957261) (lf 5435957261)) (lf 101716705222823) (lf 46734412128261) (lf 57731273252903)) (node (node (lf 118209782161559) (lf 3440961) (lf 118209782161559) (lf 118209782161559)) (lf 11879702699) (lf 123709085556881) (lf 132507057627309)) (node (node (lf 88521223348365) (lf 3539303) (lf 88521223348365) (lf 88521223348365)) (lf 1507506) (lf 123159866687640) (lf 2056439)) (node (node (lf 8264866511433774596240) (lf 131953610063926) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356211759) (lf 69825364451415) (lf 9445881521099733975230)))) (node (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 55528357437477) (lf 139654083887216) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117039) (lf 53332690051153)) (node (node (lf 1812111379) (lf 3260711) (lf 1812111379) (lf 1812111379)) (lf 102815948431523) (lf 7047094281) (lf 62129454227497)) (node (node (lf 119309428007061) (lf 3457357) (lf 119309428007061) (lf 119309428007061)) (lf 35737416605713) (lf 51132995624981) (lf 13503584177088541573166)) (node (node (lf 10805829783) (lf 3252619) (lf 10805829783) (lf 10805829783)) (lf 9076626847213796245654) (lf 53332555817045) (lf 8523833403))) (node (node (node (lf 92919001391241) (lf 3547567) (lf 92919001391241) (lf 92919001391241)) (lf 10847144912193109418018) (lf 35738356162593) (lf 123709890896033)) (node (node (lf 15944596496389) (lf 3457325) (lf 15944596496389) (lf 15944596496389)) (lf 59927477755949) (lf 6241755205) (lf 62129722712165)) (node (node (lf 120407060603027) (lf 3490139) (lf 120407060603027) (lf 120407060603027)) (lf 97318390276241) (lf 972894631594852500) (lf 62129856946257)) (node (node (lf 35736342732825) (lf 3506559) (lf 35736342732825) (lf 35736342732825)) (lf 94905178124558541550665754) (lf 105180088500219139439820828) (lf 1711436586065690684))) (node (node (node (lf 112160656195725) (lf 3358995) (lf 112160656195725) (lf 112160656195725)) (lf 26940786663433) (lf 1153027620231119024) (lf 59930162274341)) (node (node (lf 17044108140563) (lf 3391803) (lf 17044108140563) (lf 17044108140563)) (lf 129754184654988) (lf 8707854109071898083468) (lf 110016824868412175078228012)) (node (node (lf 51131384602653) (lf 3539297) (lf 51131384602653) (lf 51131384602653)) (lf 3959840787) (lf 122609976533143) (lf 1153054011731837104)) (node (node (lf 123708011454623) (lf 105564391079976) (lf 123708011454623) (lf 123708011454623)) (lf 35738221912093) (lf 139103053717661) (lf 1720444884831944766))) (node (node (node (lf 3288604689) (lf 3244315) (lf 3288604689) (lf 3288604689)) (lf 101166412513416) (lf 14228750533) (lf 13208337187768711561254)) (node (node (lf 819742003801809042) (lf 3547567) (lf 819742003801809042) (lf 819742003801809042)) (lf 11745452199) (lf 131955422757008) (lf 139104127393965)) (node (node (lf 990879889489084564) (lf 3211631) (lf 990879889489084564) (lf 990879889489084564)) (lf 1507476) (lf 6241869907) (lf 2056371)) (node (node (lf 1335331) (lf 1523770) (lf 1335331) (lf 1335331)) (lf 69823350956063) (lf 12913288357932668993566) (lf 141304359002353)))) (node (node (node (node (lf 4630814725) (lf 3260675) (lf 4630814725) (lf 4630814725)) (lf 10773348921001831055364) (lf 140200551866551) (lf 1585320401457348640)) (node (node (lf 10134659219) (lf 3408169) (lf 10134659219) (lf 10134659219)) (lf 129205167055019) (lf 1477237857751433224) (lf 7449976939)) (node (node (lf 7969822186296669536392) (lf 3391829) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 62126769446953) (lf 1531274456545771540) (lf 140203907735783)) (node (node (lf 12819095707) (lf 3375485) (lf 12819095707) (lf 12819095707)) (lf 12416639129) (lf 51133398294557) (lf 16980599019))) (node (node (node (lf 1155085) (lf 3244301) (lf 1155085) (lf 1155085)) (lf 127005338443943) (lf 11806208975238779502624) (lf 9445746397716005126304)) (node (node (lf 86321931657363) (lf 3178801) (lf 86321931657363) (lf 86321931657363)) (lf 90671650296583557193433100) (lf 7315496973) (lf 59930565189677)) (node (node (lf 120409073868947) (lf 3211615) (lf 120409073868947) (lf 120409073868947)) (lf 132503030833297) (lf 52232641470487) (lf 13577312605488510992432)) (node (node (lf 53330676293661) (lf 1245208) (lf 53330676293661) (lf 53330676293661)) (lf 855786745484361882) (lf 123709890977949) (lf 141304224768237))) (node (node (node (lf 148437157003280) (lf 3522835) (lf 148437157003280) (lf 148437157003280)) (lf 57727112224777) (lf 1153027619828400288) (lf 13134568224772871192612)) (node (node (lf 47830836387863) (lf 3244349) (lf 47830836387863) (lf 47830836387863)) (lf 7449485359) (lf 62128917192781) (lf 139104127639781)) (node (node (lf 85837127663781805736280084) (lf 3457381) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1466531) (lf 9076770979996205891734) (lf 1153054011597390000)) (node (node (lf 106113677893777) (lf 131952670539816) (lf 106113677893777) (lf 106113677893777)) (lf 11658630518499585654812) (lf 9298167940976811278492) (lf 140204578824415))) (node (node (node (lf 9731940489) (lf 3391773) (lf 9731940489) (lf 9731940489)) (lf 25841543503907) (lf 179227241136199) (lf 135255904018630)) (node (node (lf 1253401) (lf 3375433) (lf 1253401) (lf 1253401)) (lf 16040452263) (lf 5704933395) (lf 9298226494919463764140)) (node (node (lf 1302559) (lf 3375473) (lf 1302559) (lf 1302559)) (lf 30239992635415) (lf 104576584825608357357961242) (lf 17114783959)) (node (node (lf 2886000675) (lf 1736788) (lf 2886000675) (lf 2886000675)) (lf 69823216705583) (lf 123710025195679) (lf 141304358904001)))) (node (node (node (node (lf 1140924421) (lf 3350935) (lf 1140924421) (lf 1140924421)) (lf 56627600613411) (lf 140200551833759) (lf 123710025212121)) (node (node (lf 12013723795) (lf 3522857) (lf 12013723795) (lf 12013723795)) (lf 1053944579064422562) (lf 181426532859980) (lf 7181459499)) (node (node (lf 32437673631771) (lf 3539285) (lf 32437673631771) (lf 32437673631771)) (lf 91882494649641645491191824) (lf 121510330785941) (lf 140203773485231)) (node (node (lf 14966841503) (lf 3473789) (lf 14966841503) (lf 14966841503)) (lf 12416524441) (lf 53332555767837) (lf 17114816731))) (node (node (node (lf 24740957888517) (lf 3244303) (lf 24740957888517) (lf 24740957888517)) (lf 127005875364007) (lf 106115691389089) (lf 7181475939)) (node (node (lf 117108525670547) (lf 3227955) (lf 117108525670547) (lf 117108525670547)) (lf 90673421238057828838834188) (lf 15906513101) (lf 62129722662957)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (lf 132504104607889) (lf 12617996332616565440534) (lf 13577312604388730732592)) (node (node (lf 53330676293649) (lf 105563585773596) (lf 53330676293649) (lf 53330676293649)) (lf 1126002723126591642) (lf 123709890928845) (lf 140754468946140))) (node (node (node (lf 11678236816) (lf 3326231) (lf 11678236816) (lf 11678236816)) (lf 89464347790445215167578120) (lf 6778691653) (lf 15839568068)) (node (node (lf 47832447049751) (lf 3326271) (lf 47832447049751) (lf 47832447049751)) (lf 4228243495) (lf 7583965201) (lf 132507057823949)) (node (node (lf 88521223397525) (lf 3408231) (lf 88521223397525) (lf 88521223397525)) (lf 12282388627) (lf 119311441764505) (lf 811091)) (node (node (lf 123705863905425) (lf 1409068) (lf 123705863905425) (lf 123705863905425)) (lf 35738356244535) (lf 69825498701915) (lf 140204310257855))) (node (node (node (lf 10805715081) (lf 3522847) (lf 10805715081) (lf 10805715081)) (lf 32438747488291) (lf 7047012421) (lf 1108016365720617126)) (node (node (lf 10330320810210796666888) (lf 3490121) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 26941189365801) (lf 14430150867) (lf 62129856929839)) (node (node (lf 2080595991) (lf 3482023) (lf 2080595991) (lf 2080595991)) (lf 1396146124410372118) (lf 14832853147) (lf 16577650871)) (node (node (lf 87650737709102135901454371) (lf 1835104) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 96114251522628260181950494) (lf 140202699612375) (lf 141304224555201))))) (node (node (node (node (node (lf 141839281831940) (lf 1157564758318907584) (lf 141839281831940) (lf 141839281831940)) (node (lf 55528088969251) (lf 1884262) (lf 55528088969251) (lf 55528088969251)) (lf 106115691372719) (lf 1144037465621446814)) (node (node (lf 14027202705) (lf 3309861) (lf 14027202705) (lf 14027202705)) (lf 96218878664867) (lf 7047094341) (lf 62129454243881)) (node (node (lf 1261025489527668744) (lf 3260747) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35737416605737) (lf 14698569875) (lf 69826438324271)) (node (node (lf 6375858207) (lf 3424627) (lf 6375858207) (lf 6375858207)) (lf 135802505322663) (lf 16846119067) (lf 8389615675))) (node (node (node (lf 1677860873) (lf 3490053) (lf 1677860873) (lf 1677860873)) (lf 56628540203047) (lf 1581121) (lf 123710025113761)) (node (node (lf 15944596496403) (lf 3375405) (lf 15944596496403) (lf 15944596496403)) (lf 33538393350181) (lf 1679437) (lf 16040943787)) (node (node (lf 102815008792731) (lf 3490135) (lf 102815008792731) (lf 102815008792731)) (lf 132503030849705) (lf 121510330671253) (lf 1144045712696983726)) (node (node (lf 53328528793625) (lf 3408255) (lf 53328528793625) (lf 53328528793625)) (lf 34638710399003) (lf 51132995575837) (lf 2072701))) (node (node (node (lf 95118293082253) (lf 3440913) (lf 95118293082253) (lf 95118293082253)) (lf 1384489) (lf 141300197695665) (lf 1876069)) (node (node (lf 14295474325) (lf 3506487) (lf 14295474325) (lf 14295474325)) (lf 1062946280693907596) (lf 15906611405) (lf 68726792429613)) (node (node (lf 18143888187405) (lf 3473761) (lf 18143888187405) (lf 18143888187405)) (lf 3691405347) (lf 122610110881991) (lf 141303419347121)) (node (node (lf 123705863954589) (lf 94569274638376) (lf 123705863954589) (lf 123705863954589)) (lf 33539064438813) (lf 139103322218653) (lf 69826438225983))) (node (node (node (lf 2214731785) (lf 3490073) (lf 2214731785) (lf 2214731785)) (lf 828759099802173576) (lf 55530505150469) (lf 61029808136231)) (node (node (lf 100615985488019) (lf 3473729) (lf 100615985488019) (lf 100615985488019)) (lf 11879702695) (lf 132505178579089) (lf 139104127590605)) (node (node (lf 121506572181645) (lf 3359083) (lf 121506572181645) (lf 121506572181645)) (lf 12349489300) (lf 123159866671256) (lf 2023635)) (node (node (lf 8265006124671624773784) (lf 1490998) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 35738356211743) (lf 69825364418591) (lf 9445881521099197104318)))) (node (node (node (node (lf 2483101701) (lf 3195139) (lf 2483101701) (lf 2483101701)) (node (lf 55528088969221) (lf 2064508) (lf 55528088969221) (lf 55528088969221)) (lf 140200686117023) (lf 53332689952801)) (node (node (lf 1812127763) (lf 3309863) (lf 1812127763) (lf 1812127763)) (lf 129204227498147) (lf 1477237857751449668) (lf 7047258153)) (node (node (lf 119309428072601) (lf 3178833) (lf 119309428072601) (lf 119309428072601)) (lf 62126769446957) (lf 46734814781461) (lf 132507192090855)) (node (node (lf 12819112095) (lf 3449251) (lf 12819112095) (lf 12819112095)) (lf 9076653868811560468630) (lf 68725987057755) (lf 8255266875))) (node (node (node (lf 10201727113) (lf 3383707) (lf 10201727113) (lf 10201727113)) (lf 100616656707747) (lf 11806208975238779502624) (lf 9445746397716005191888)) (node (node (lf 46731190542357) (lf 3522861) (lf 46731190542357) (lf 46731190542357)) (lf 59926672416781) (lf 7315497029) (lf 68727060930667)) (node (node (lf 120409073885339) (lf 3195229) (lf 120409073885339) (lf 120409073885339)) (lf 132503030833321) (lf 990909030104334484) (lf 62129856716849)) (node (node (lf 53328528777241) (lf 3539327) (lf 53328528777241) (lf 53328528777241)) (lf 94905178124558541550600218) (lf 105181121531399715726917660) (lf 1711436586065559612))) (node (node (node (lf 112161730035853) (lf 3391763) (lf 112161730035853) (lf 112161730035853)) (lf 57727649128487) (lf 1153027620231119008) (lf 13134568226422340206660)) (node (node (lf 30238247673875) (lf 3440955) (lf 30238247673875) (lf 30238247673875)) (lf 3288719403) (lf 1712209) (lf 132507057873125)) (node (node (lf 51129237020685) (lf 3375461) (lf 51129237020685) (lf 51129237020685)) (lf 11289668611578869858322) (lf 9076798002144061571270) (lf 1085498367919390896)) (node (node (lf 88521223381137) (lf 123156577386536) (lf 88521223381137) (lf 88521223381137)) (lf 68723839311917) (lf 139103053652125) (lf 1720444884026638398))) (node (node (node (lf 5436088337) (lf 3277083) (lf 5436088337) (lf 5436088337)) (lf 828759099802173576) (lf 15302492357) (lf 13208364209916567142438)) (node (node (lf 963857191877664914) (lf 3211591) (lf 963857191877664914) (lf 963857191877664914)) (lf 12819226795) (lf 1728595) (lf 9298240007368016167116)) (node (node (lf 990879889489084556) (lf 3285391) (lf 990879889489084556) (lf 990879889489084556)) (lf 1499191) (lf 6241869851) (lf 1728691)) (node (node (lf 2617548835) (lf 138550948364346) (lf 2617548835) (lf 2617548835)) (lf 34638576148527) (lf 12913288357382577635358) (lf 141304359002337)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3285391) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10773348923200854310916) (lf 140200551866543) (lf 12986944728738600452128)) (node (node (lf 10403094675) (lf 3424553) (lf 10403094675) (lf 10403094675)) (lf 129205167022243) (lf 745549) (lf 7315742763)) (node (node (lf 7969822190145161576584) (lf 3424597) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 62125695639569) (lf 1531270608053633044) (lf 132507192058031)) (node (node (lf 14966579355) (lf 3391869) (lf 14966579355) (lf 14966579355)) (lf 106115288719513) (lf 68725718605853) (lf 16980599003))) (node (node (node (lf 24740152582149) (lf 3326221) (lf 24740152582149) (lf 24740152582149)) (lf 127005875314855) (lf 1441187619047604256) (lf 9445746397715736690848)) (node (node (lf 10268876947) (lf 3211569) (lf 10268876947) (lf 10268876947)) (lf 90673421238059478307651620) (lf 100344827939109294114897932) (lf 68726792478765)) (node (node (lf 837756402579759250) (lf 3244383) (lf 837756402579759250) (lf 837756402579759250)) (lf 106114751733905) (lf 47834326425623) (lf 111225344864161882050265136)) (node (node (lf 35736342700049) (lf 138548666662936) (lf 35736342700049) (lf 35736342700049)) (lf 1126004372998078634) (lf 139103053766869) (lf 141304224653533))) (node (node (node (lf 1302673) (lf 3211543) (lf 1302673) (lf 1302673)) (lf 57727649128457) (lf 1613893) (lf 13134568226422339960868)) (node (node (lf 47832447000599) (lf 3277117) (lf 47832447000599) (lf 47832447000599)) (lf 3154468903) (lf 53331750395921) (lf 130307900350637)) (node (node (lf 85837127663781805736280076) (lf 3506533) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1466515) (lf 9076798002144061472918) (lf 1007715)) (node (node (lf 123705863938193) (lf 1376296) (lf 123705863938193) (lf 123705863938193)) (lf 11658900734477227884572) (lf 9298154428528259072156) (lf 140204578824383))) (node (node (node (lf 10805715085) (lf 3440925) (lf 10805715085) (lf 10805715085)) (lf 32438747504683) (lf 1753287) (lf 135255904018598)) (node (node (lf 18143619768341) (lf 3408201) (lf 18143619768341) (lf 18143619768341)) (lf 16040583343) (lf 6107619411) (lf 1957999)) (node (node (lf 2214846487) (lf 3408241) (lf 2214846487) (lf 2214846487)) (lf 34638307581975) (lf 14967087323) (lf 17114783927)) (node (node (lf 3422871587) (lf 131955757547606) (lf 3422871587) (lf 3422871587)) (lf 69823216705567) (lf 140202833862871) (lf 141304358772929)))) (node (node (node (node (lf 22541666164741) (lf 3391749) (lf 22541666164741) (lf 22541666164741)) (lf 30239724216359) (lf 7084410014100092207262) (lf 123710025212113)) (node (node (lf 14161207443) (lf 3195179) (lf 14161207443) (lf 14161207443)) (lf 1417261) (lf 1794253) (lf 109412288176133265261609002)) (node (node (lf 32437539397651) (lf 3359063) (lf 32437539397651) (lf 32437539397651)) (lf 97318524526761) (lf 117112149942421) (lf 140203773452463)) (node (node (lf 1318945) (lf 3506557) (lf 1318945) (lf 1318945)) (lf 864792845495894168) (lf 68725987057741) (lf 17114816699))) (node (node (node (lf 42334217674757) (lf 3260687) (lf 42334217674757) (lf 42334217674757)) (lf 819750800968704162) (lf 141300197744825) (lf 6778806307)) (node (node (lf 14295408787) (lf 3359031) (lf 14295408787) (lf 14295408787)) (lf 90673421238059478307602444) (lf 14027432077) (lf 68727060930637)) (node (node (lf 18143888236565) (lf 3342687) (lf 18143888236565) (lf 18143888236565)) (lf 8855234388183685070992) (lf 1540282755446358038) (lf 141303419363565)) (node (node (lf 87046200935750735069642768) (lf 117658213859356) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9224227823600260169882) (lf 139103322218709) (lf 139105000063196))) (node (node (node (lf 1187857) (lf 3375385) (lf 1187857) (lf 1187857)) (lf 10920940888539839889416) (lf 5704818693) (lf 1876164)) (node (node (lf 10256777031044749778962) (lf 3350935) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 7449468967) (lf 62128917192721) (lf 132507057823917)) (node (node (lf 86322065875085) (lf 3424615) (lf 86322065875085) (lf 86322065875085)) (lf 12550824099) (lf 123709622509721) (lf 811059)) (node (node (lf 123708011454617) (lf 102266795671606) (lf 123708011454617) (lf 123708011454617)) (lf 35738356244527) (lf 69825498701911) (lf 140203773386943))) (node (node (node (lf 11879456905) (lf 3178785) (lf 11879456905) (lf 11879456905)) (lf 58827831894059) (lf 4765294601) (lf 62129454243941)) (node (node (lf 10330320810210796666888) (lf 3539273) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35737416622125) (lf 14698586323) (lf 69826572574823)) (node (node (lf 4228112411) (lf 3506545) (lf 4228112411) (lf 4228112411)) (lf 1396149973036613654) (lf 14967070931) (lf 2056315)) (node (node (lf 11476983971) (lf 126459138850916) (lf 11476983971) (lf 11476983971)) (lf 106115691405495) (lf 140202699612319) (lf 141303419248833))))) (node (node (node (node (node (lf 1335443) (lf 1157563658807279808) (lf 1335443) (lf 1335443)) (node (lf 55528357404707) (lf 1966192) (lf 55528357404707) (lf 55528357404707)) (lf 106115691372703) (lf 1144036915530088606)) (node (node (lf 7674638256168252833928) (lf 3211559) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816082665643) (lf 5436383241) (lf 7047274537)) (node (node (lf 88520954929301) (lf 3342667) (lf 88520954929301) (lf 88520954929301)) (lf 26941055115281) (lf 981902380739747986) (lf 69826438291503)) (node (node (lf 86441664369572614550798358) (lf 3506547) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9076653869361651925158) (lf 9224371956933029675162) (lf 8523833451))) (node (node (node (lf 2751602697) (lf 3514795) (lf 2751602697) (lf 2751602697)) (lf 10847144907794660253730) (lf 35738356260913) (lf 123709890961617)) (node (node (lf 46730922074131) (lf 3391789) (lf 46730922074131) (lf 46730922074131)) (lf 59926672416805) (lf 6241787981) (lf 1126030764565946538)) (node (node (lf 120407194837147) (lf 3539287) (lf 120407194837147) (lf 120407194837147)) (lf 132504104607919) (lf 990910679573217476) (lf 1974385)) (node (node (lf 53330676293663) (lf 3441023) (lf 53330676293663) (lf 53330676293663)) (lf 67624193466427) (lf 68725718556701) (lf 68726792364093))) (node (node (node (lf 112710479126669) (lf 3457297) (lf 112710479126669) (lf 112710479126669)) (lf 26940786663461) (lf 141300197695649) (lf 59930162520133)) (node (node (lf 954848893111279762) (lf 3522871) (lf 954848893111279762) (lf 954848893111279762)) (lf 1062946280693907596) (lf 14832738445) (lf 59930162339885)) (node (node (lf 33537319477269) (lf 3490145) (lf 33537319477269) (lf 33537319477269)) (lf 3691405331) (lf 122609976631495) (lf 132507057660081)) (node (node (lf 106113677910169) (lf 100066832859176) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 139103053717709) (lf 1720444884832075870))) (node (node (node (lf 3288473609) (lf 3522841) (lf 3288473609) (lf 3288473609)) (lf 101166882300070) (lf 55531042021381) (lf 13208364209916567371846)) (node (node (lf 118209782145171) (lf 3506497) (lf 118209782145171) (lf 118209782145171)) (lf 12819243183) (lf 132506252353681) (lf 139104127590573)) (node (node (lf 720662262378037388) (lf 3539307) (lf 720662262378037388) (lf 720662262378037388)) (lf 12349489300) (lf 1794139) (lf 2023603)) (node (node (lf 8265006124671624741008) (lf 139650191573046) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823350956087) (lf 12913153249393756520478) (lf 9445881518900173848766)))) (node (node (node (node (lf 2483134469) (lf 3227907) (lf 2483134469) (lf 2483134469)) (node (lf 55528357404677) (lf 2080894) (lf 55528357404677) (lf 55528357404677)) (lf 105015911309487) (lf 1585320401457348688)) (node (node (lf 3422740499) (lf 3326247) (lf 3422740499) (lf 3422740499)) (lf 129205167038635) (lf 1477237857080344584) (lf 7584161833)) (node (node (lf 7969714099905612644488) (lf 3277139) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 62125695672337) (lf 51132995510293) (lf 140203907735787)) (node (node (lf 14966595743) (lf 3187075) (lf 14966595743) (lf 14966595743)) (lf 12953526455) (lf 53332555816989) (lf 8255135803))) (node (node (node (lf 11275468937) (lf 3178765) (lf 11275468937) (lf 11275468937)) (lf 127004935774371) (lf 1441187619047702576) (lf 8302034753247350751392)) (node (node (lf 46730922074117) (lf 3359023) (lf 46730922074117) (lf 46730922074117)) (lf 59927477723173) (lf 5167947789) (lf 62129722712109)) (node (node (lf 102815008776339) (lf 3277149) (lf 102815008776339) (lf 102815008776339)) (lf 106114751766673) (lf 990910679573102740) (lf 62129722499121)) (node (node (lf 35736342732817) (lf 105563317338136) (lf 35736342732817) (lf 35736342732817)) (lf 94905178115550791936065562) (lf 123709890978005) (lf 14020088513050138345532))) (node (node (node (lf 253969) (lf 3424531) (lf 253969) (lf 253969)) (lf 57727112241161) (lf 1153027620231053472) (lf 13134568226422340206628)) (node (node (lf 47830433718291) (lf 3522875) (lf 47830433718291) (lf 47830433718291)) (lf 3288719399) (lf 6510223437) (lf 139104396091627)) (node (node (lf 85835946946058649289785356) (lf 3391845) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1499315) (lf 8191327264458147414166) (lf 9445818464107209818288)) (node (node (lf 106113677893785) (lf 125355600674856) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 9298167940976811344076) (lf 141304358985919))) (node (node (node (lf 5436219409) (lf 3326235) (lf 5436219409) (lf 5436219409)) (lf 101166882300040) (lf 1630279) (lf 13208364209366475784230)) (node (node (lf 963870386419859607) (lf 3227975) (lf 963870386419859607) (lf 963870386419859607)) (lf 16040452267) (lf 5839167571) (lf 8855504637150434525356)) (node (node (lf 990878240020267148) (lf 3309935) (lf 990878240020267148) (lf 990878240020267148)) (lf 34638307680295) (lf 6376087579) (lf 137455463973042)) (node (node (lf 3422855203) (lf 125357211287616) (lf 3422855203) (lf 3422855203)) (lf 34638576148511) (lf 123710025195735) (lf 141304359002305)))) (node (node (node (node (lf 1122313) (lf 3293443) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 140200551866527) (lf 1585320401457250336)) (node (node (lf 14161191059) (lf 3457321) (lf 14161191059) (lf 14161191059)) (lf 1053937981860438178) (lf 876621) (lf 7449960547)) (node (node (lf 7969822190145161560200) (lf 3473749) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 62126769446929) (lf 12544200348022960848916) (lf 140203907735727)) (node (node (lf 12819095703) (lf 3416479) (lf 12819095703) (lf 12819095703)) (lf 12953526441) (lf 53332555767885) (lf 16980598971))) (node (node (node (lf 24740957921293) (lf 3162383) (lf 24740957921293) (lf 24740957921293)) (lf 127005338427555) (lf 1441187618913386528) (lf 9445746396616225063072)) (node (node (lf 117108257235091) (lf 3309873) (lf 117108257235091) (lf 117108257235091)) (lf 90673421184014633310388236) (lf 14027432133) (lf 68727060930661)) (node (node (lf 981871590655615122) (lf 3277151) (lf 981871590655615122) (lf 981871590655615122)) (lf 132504104607913) (lf 52232641372183) (lf 13577312605488510795824)) (node (node (lf 53328528744465) (lf 92369446043676) (lf 53328528744465) (lf 53328528744465)) (lf 1126004372998078618) (lf 121510733455517) (lf 1153060609606910172))) (node (node (node (lf 1433745) (lf 3227927) (lf 1433745) (lf 1433745)) (lf 10920688686960707141640) (lf 5704884293) (lf 15839568068)) (node (node (lf 30238650327059) (lf 3326269) (lf 30238650327059) (lf 30238650327059)) (lf 4228243499) (lf 7584096337) (lf 139104127639725)) (node (node (lf 85837127663780156267462668) (lf 3539301) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12550856883) (lf 9076798001593970114710) (lf 1007699)) (node (node (lf 123708011454621) (lf 139649252048936) (lf 123708011454621) (lf 123708011454621)) (lf 11658900736126696652828) (lf 1826911) (lf 140204578693311))) (node (node (node (lf 11879456909) (lf 3522845) (lf 11879456909) (lf 11879456909)) (lf 32438613270563) (lf 1884359) (lf 130857387475110)) (node (node (lf 13745439023113) (lf 3424585) (lf 13745439023113) (lf 13745439023113)) (lf 8781505959783715651750) (lf 5839151123) (lf 62129856929895)) (node (node (lf 4228128799) (lf 3441009) (lf 4228128799) (lf 4228128799)) (lf 1396149973036711974) (lf 14832853203) (lf 16577781975)) (node (node (lf 6644097059) (lf 1753174) (lf 6644097059) (lf 6644097059)) (lf 69823216672815) (lf 123710025162911) (lf 141304224686305)))) (node (node (node (node (lf 1677795333) (lf 3424517) (lf 1677795333) (lf 1677795333)) (lf 56628003282983) (lf 9371810785588751483038) (lf 141302345490653)) (node (node (lf 14161240211) (lf 3244331) (lf 14161240211) (lf 14161240211)) (lf 26941055131685) (lf 1925325) (lf 16040960235)) (node (node (lf 50031738724379) (lf 3408215) (lf 50031738724379) (lf 50031738724379)) (lf 106114751783085) (lf 121510599237829) (lf 1080995317913796782)) (node (node (lf 18144022470681) (lf 3539325) (lf 18144022470681) (lf 18144022470681)) (lf 1531963) (lf 53332555702301) (lf 16846250171))) (node (node (node (lf 42334217805837) (lf 3293455) (lf 42334217805837) (lf 42334217805837)) (lf 1035923583082487970) (lf 141300197744817) (lf 7181492323)) (node (node (lf 10537345173) (lf 3408183) (lf 10537345173) (lf 10537345173)) (lf 130303739125901) (lf 14832738501) (lf 68727060930605)) (node (node (lf 33537319477275) (lf 3375457) (lf 33537319477275) (lf 33537319477275)) (lf 8855301943827497287824) (lf 1540278906820018198) (lf 132507192107217)) (node (node (lf 87046201075363972919820304) (lf 123155772080156) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738222026797) (lf 123709890928797) (lf 140754468831452))) (node (node (node (lf 1140957193) (lf 3408153) (lf 1140957193) (lf 1140957193)) (lf 10920940892388331929608) (lf 6778560517) (lf 15839568068)) (node (node (lf 10256777044239291965458) (lf 3375425) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 7449600047) (lf 12396716473473078755344) (lf 139104396091597)) (node (node (lf 121506572230805) (lf 3457383) (lf 121506572230805) (lf 121506572230805)) (lf 12550824083) (lf 123709622493337) (lf 679987)) (node (node (lf 123708011454609) (lf 117659958689846) (lf 123708011454609) (lf 123708011454609)) (lf 35738356244511) (lf 53332690001951) (lf 9445881521099734106334))) (node (node (node (lf 14026940553) (lf 3359011) (lf 14026940553) (lf 14026940553)) (lf 10994520702001000833058) (lf 7047094343) (lf 7047274597)) (node (node (lf 1261025489527685140) (lf 3162443) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 35737416622121) (lf 14295916691) (lf 62129856897071)) (node (node (lf 6375596059) (lf 3539313) (lf 6375596059) (lf 6375596059)) (lf 11437260579116744491030) (lf 16846151899) (lf 8523849851)) (node (node (lf 12013854883) (lf 131956697071716) (lf 12013854883) (lf 12013854883)) (lf 106115691405487) (lf 140202699579551) (lf 1157564759124345056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xefc1ed830d085d 0x28464f589db140e 0x284e2c785d90c25 0x2856269859f0c31) (w 0xf9429e875f06f1 0x19a250bc0db0bbe 0xdda50cc2250dfe 0x28763348a1b8eba)) (q (w 0x116c2884a1f8442 0x288e11a826c9443 0x7160ea81c500b5 0xc6441b898f1165) (w 0x22f41bc48b380a6 0x1440d8818944b 0x139c19c87509033 0x28a63c287aa944f))) (q (q (w 0x114a515c6a90cb1 0x16f43db4a2d83b2 0x203c4c58902945f 0x1eea518c0050936) (w 0x28c1b44a338b62 0x196251bc513146b 0x265c4894a398db2 0x23a251ec8e11477)) (q (w 0x14042ab48e99056 0x29064bd8952947f 0x14407c811101d 0x10c08e88331023) (w 0x20e2521c15902a6 0x14029880d1322 0xec08e811b148b 0x238a523c15902a6)))) (q (q (q (w 0x268c45e4a49931a 0xddc526c8df1497 0x293e1828221085a 0x2534528c9a312b1) (w 0x884327866914a7 0x1dba52ac6390416 0x1ec1374a57869e 0xae015826e94b3)) (q (w 0xd9a52dc3970895 0xd3c1c98a5d8186 0x2986273863294bf 0x2384531c9971329) (w 0x299e21887ad14cb 0x10c2534c99711c1 0x6e45334a6b94ca 0x29b617c875294cf))) (q (q (w 0x209c48c4a6f885a 0x29c60dc8430904f 0x144a539c6dd0cb1 0xa842174a3d947a) (w 0x1eba53ac3a90f56 0xcc42274a778d52 0x29ee2d0861294f3 0x2106029881b1081)) (q (w 0xe6c1b548f191e2 0xda253fc0c314fb 0x2fc1b44a81818a 0x2a164c087609507) (w 0x14a2543c5a70f59 0x264a05bc0b709fe 0x1eb44c08a899346 0x265c42f49818ec2))))) (q (q (q (q (w 0x2a3627d854c9517 0x19a2547c9a311bd 0x13f43b74a918442 0x2a564c689209527) (w 0x26344604a97934e 0x10da54cc9a71183 0x17743094a9b8356 0x64404c80ea953b)) (q (w 0x2a863cb876e953f 0x269a551c34f06c5 0x2682552c95d131a 0x6cc3094aa79346) (w 0x20ac4634aa98b36 0x25764c6895c918f 0x1f244d0ca8f1341 0xd5405e8364951f))) (q (q (w 0x2ab655389729557 0x2502557ca6312e9 0x26564ca8ab1932e 0x25244a34ab38c26) (w 0x184c55ac8e7128f 0x2ae65328436956f 0x14a255dc7910f71 0x1b5432c4abd8b7e)) (q (w 0x2b0622a852a957f 0xe1c1c5819701d9 0x2b164c889009587 0x2b1e029849b1072) (w 0x2172564c6ff0dee 0x1f2a45ec8bd1346 0x268c4b94acb87e2 0x2b3e1a98362959b)))) (q (q (q (w 0x2242568c7930edd 0xd4c1b44ad39496 0x2b5e553893e95ab 0x10ba527c3db149d) (w 0x25b44454a8f951e 0x2b661cd89d49117 0x2b6e1cc839b1395 0x22a44a8c98d12a1)) (q (w 0x2b7e1a8836295bb 0x1ef2534ca6910e5 0x17cc2c34ae18ed6 0x22764c8889c95c7) (w 0x992572c6e70f71 0x244a132c329072e 0x2b9e30c8ab19562 0xd92574c98d1151))) (q (q (w 0x2bb61aa8aeb816a 0x21a2453c997114d 0x2bbe42a88699322 0x2bc62fa87730aa1) (w 0x250a579c4ef0a29 0x1b843dc48219042 0xaf456e865495eb 0x265c4a74add8d8a)) (q (w 0x195457bc975129f 0xc8c02d4af98e76 0x266c4bd88aa8647 0x21de41588769157) (w 0xb9c57dc18d00b5 0x2bfe4a4899c95fb 0x2c064a9897b122d 0x12a581c40100b5)))))) (q (q (q (q (q (w 0x2c1616082c30992 0x1eaa583c97b1335 0xeda455c2bd1156 0x2c2e1c48b098ec6) (w 0x21d648a898d10e9 0x1eb2586c7570f59 0x1b143d54b0f8f0a 0x2972589c77f1623)) (q (w 0x1c4c3f04b158736 0x2c663c887b6962f 0x2c6e26084bf0f6d 0x562439c99710e5) (w 0x1b9c32c4b1d94d2 0x2c86176805a963f 0xb0a136c32504d9 0xff41c44b238516))) (q (q (w 0x25665668958964b 0x264a566c5990c31 0x2ca63e58b27954e 0x1e4c595c7950945) (w 0x2ba65748914965b 0x2c8218ec31d00b5 0xedc1dd8b21831a 0x2cc62ee87ca965f)) (q (w 0x241a581c3ff1605 0x13ec294481b9036 0xeea599c0c10b96 0x1dcc3f14b358516) (w 0x2ce63f68b378bea 0x2cee20a841700b5 0xeaa59ec40f0769 0x126a59fc34307b6)))) (q (q (q (w 0x1bf43984b419202 0x2cf61438b3c9687 0x16c0928411076d 0x1d643d64b3d967a) (w 0x2d1e2768550968b 0x24525a4c3f106f1 0x2d2e4cc8915931a 0xf6c3d68a650865)) (q (w 0x1d643e54b4d8f0a 0x2d463c583a8969f 0x180a5a9c4ef0a79 0x1932301c1950b02) (w 0x10d25aac6930d2e 0x7a2032c06700ca 0x287a0f2c1e500aa 0x7a61f386fd0d0a))) (q (q (w 0x1eec36786df1655 0xbbc1da4b2b8f7e 0x2d5e34f872105ea 0x1cea5acc77f0f55) (w 0x2d7618b8b5b89ba 0x29125afc9911019 0xddc06c82250446 0x23fc24d4b6186f2)) (q (w 0xba402d48ff9016 0xc9c02d4b638102 0x1e4458b43278676 0xc96192805a962f) (w 0x23225b2ca4b1325 0xf9c2174a899512 0x2da6386867296cf 0x2dae38786cf0e91))))) (q (q (q (q (w 0x149a5b6c4fd0a59 0x25b446c4b6f88d2 0x236602983fb107a 0x202c43e80290379) (w 0x98416d8053106e 0x2b7a405c06d04b2 0x15ec09b4b718732 0x268c48e4b73812a)) (q (w 0x2db62da8b6c923b 0x2dd60dc8ab90f55 0x2cac3dc84bf1659 0x884343825c96ef) (w 0x1e840c8813696f3 0x2a3a5bdc3b50766 0x88412c4a8f8eb2 0x1d543d54b7d8d02))) (q (q (w 0x29942174b7f8c9e 0x1e141ed87ab1703 0x2ca659487aa9707 0x2e1618686bf1705) (w 0x12425c3c22106ed 0xb225c4c68f09ae 0x11bc33d4b8b851e 0x2e3639c848d0dea)) (q (w 0x2e3e3d787550c9d 0x21925c8ca4910c1 0x64409c4b939292 0xbac0fe829a972b) (w 0x2e6602482ca972f 0x205624d88151209 0xefc2174905925e 0x2e7610482609737)))) (q (q (q (w 0x19625cfc22d070d 0xcdc3a94ba18dca 0x4640ce816c9747 0x2e9e0148104974b) (w 0x2e9a5d4c4550a31 0x38c1c44bab835a 0x2ebe22d8518975b 0x14525d8c45b15e5)) (q (w 0x2eba5d9c6510eb6 0x2645ca4bb58b36 0x2ede0dc80fe972b 0x2ee622d86890ca9) (w 0x19325ddc4c70595 0x13bc2884bbd8c72 0x2f064a78892977f 0x218a489ca8b1225))) (q (q (w 0x10c2545c89712f6 0x240c24d4bc38356 0x2f161e08bc29207 0x283a5e3c4d70c31) (w 0x292444a4bc98f22 0x2f2e13084351493 0x2cb25e6cab50c31 0x2b45d54ba19742)) (q (w 0x2f46261865e979f 0x22525e9c39706c5 0x29241304895931a 0x12ec25c87be97ab) (w 0x2f6611a838697af 0xb22411c823112d 0x35451248978092 0x18e4333482d905a))))))) (q (q (q (q (q (q (w 0x14a5eec47117b7 0x20ac43348399072 0x21864c688609057 0x2192433c6b70f55) (w 0x2c1c4a9486595fe 0x2c1e0d6861892a7 0x16a5efc9530c99 0x19aa5f0c32f063e)) (q (w 0x3541bc4be388e2 0x2f9e1168ac297cb 0x1eac5f4caaf0e75 0x2fb64a8864c97d7) (w 0x1ebc5f7cb4b0a25 0x2fce2eb855697e3 0x2ef25fac75f0a25 0xf0c5c14bbd88b6))) (q (q (w 0x3440668a449707 0x2fe63ab851297ef 0x10b45fdca4d17c9 0x144a5fec3db0686) (w 0x19045184bff8b32 0x2c04326463f8c7e 0x3006277845b0a2a 0x1d743d789530c9d)) (q (w 0x250c30c4c038eb2 0x301e3b68368980b 0xe2c1c482f115f5 0x302626c849095f7) (w 0x14a2605c5b50b0d 0x1aa43de4c0d8b96 0x2df45e0864e981f 0x10da608c6390d02)))) (q (q (q (w 0xda2609c1031722 0x29342184c1586a2 0x241c24d4c1797ca 0x30661cb836a920f) (w 0x1e1460dc5a10f59 0x14bc27d8562983b 0x4240164c1f8a5a 0x2084490410980f6)) (q (w 0x1dc43b748218c26 0x1dc438986729243 0x308e06681009843 0x12612c0d50201) (w 0x1f2a404c98f1012 0x176429c4c278efe 0xa2c1004c2989ea 0x30b614582c09857))) (q (q (w 0x1542617c6a5052d 0x1c4c33a4c318192 0x135c39d4c338ee2 0x30de277853e986b) (w 0x30e63d687570a21 0x246648c8aff0f61 0x1f963f387630fc9 0x1f9e20c841b00b5)) (q (w 0x16a191c3350645 0x144a57fc407080a 0x3842a84c3b89de 0x1d6c2868650987b) (w 0x310622a865a987f 0x310e38786d10e9d 0x1d422eac13b0ba9 0x1b8c3a74c458e26))))) (q (q (q (q (w 0x31260228166988f 0x312e2bc857b076d 0xece1dc876b0765 0xdda1dcc96d1079) (w 0x1dfc3d6483d842e 0x153c3b28554989b 0x15564d18a248a9f 0x21f641b898f10f9)) (q (w 0x11e630784790a71 0x144243ec87d00a5 0x178c5634a25987e 0x7fc3b74c4f8bca) (w 0x12e4262874e98a3 0x314e38787e08973 0xd5c3cf828f0769 0x315e5f787ac98ab))) (q (q (w 0xb1a62cc5f50fd1 0x1f8a62dc4c5098e 0xe2262ec5790aea 0xa0262fc77b01d2) (w 0x228a001c1210006 0x206e140849b1036 0x1c24480899112d5 0x203c43549018936)) (q (w 0x802407c121000a 0x1e7c1da486b851a 0x318e14583b498c3 0xc86199832100b5) (w 0xe22542c9a31509 0x20457e4c6581ce 0x23264d188c895fb 0x1fa2467c8eb119d)))) (q (q (q (w 0xa341614c678bae 0x1be418a8ac698d3 0x972635c7310e76 0x116c2474c6d8442) (w 0x2036406800498df 0x126e24d8ac51265 0x2d7c42a4ac58bce 0xee40294b5f800a)) (q (w 0x13bc06a853c8773 0x31ce5fc87ac98e3 0x1bf463ac6390cd1 0x2dce0af8b7298ef) (w 0x2d22617c2ef185d 0x1fac5b54b498686 0x2e2e36b8b8a96d7 0x2c2a605c4fd1815))) (q (q (w 0x1a0452a4b0b86ae 0x293e1df8a4e94ab 0x2cf25c2c3cd1709 0xf0c5a64b3d86ae) (w 0x291e1e28a46969b 0x12409c8130009 0x207400a4005902e 0x20764128014902f)) (q (w 0x5240fc81f0029 0x20ec02940159052 0x20a641b8052904b 0x1c2029c83f00a5) (w 0x212403848379086 0x20fe42380709077 0x242038c84500e1 0x21440484843909a)))))) (q (q (q (q (q (w 0x211e4278090908b 0x242424c84b0121 0x21e40c3409190a6 0x61e43d81869097) (w 0xb820fdc87f03f5 0x22bc170484d9162 0x213e45c834c85c3 0x12d21a6c8bb0699)) (q (w 0x242425a48519216 0x13e648784f8896b 0x15ca429c92b0ae5 0x259c34e45739252) (w 0x1a764b2869c90f3 0x1d8243dc9830ec1 0x26243b0487f930a 0x1d864c38760915f))) (q (q (w 0x212a424c9a31091 0x268c0fd484b9346 0xb864d182e083f7 0x1a722b9c9a30ae5) (w 0x25ec47c469d9346 0x22e64bd895e9163 0x20fa45dc97b12f1 0x25ec426483f92f6)) (q (w 0x21464bd8850909b 0x249247cc94911f5 0x252440e48fb9292 0x20ee4a4883a903b) (w 0x214a422c9491089 0x265c46548539292 0x205e4cb88169197 0x21ea421c9971085)))) (q (q (q (w 0x263447b487b932e 0x207e4c6881e91ef 0x21fa423c98d108d 0x23ac456487f931a) (w 0x226e475889a915b 0x24200ac8eb0029 0x23ac0c3409191d6 0x23ae4c78930830f)) (q (w 0x20c2414c98f1051 0x264446848319322 0x24264c8892c91a3 0x2d02406c9911019) (w 0x2644427490b9322 0x23be4c588ee909f 0x220a42bc98b10ad 0x262c44448839316))) (q (q (w 0xd364c5834c9113 0x24e2409c96d1025 0x24ec002490f9276 0x14e49d8052800b) (w 0x216a41ac8dd1069 0x2374437485b91ba 0x223e46e888e90df 0x235a451c8dd1145)) (q (w 0x237446d48d791ba 0x23763ca8c0a91b7 0x202a492c343149d 0x1b44251480b82ee) (w 0x24ae2ee8c269253 0xeea496c1330011 0x1e84004892d06be 0x24e63b6852c9263))))) (q (q (q (q (w 0xeea49dc7690a55 0x1e84498894986ba 0x4941d949318af6 0x2a124afcb0300b6) (w 0x205427c88190c7a 0x25962ed85dd120e 0x2a124b3c7671611 0xcbc4af496d8c76)) (q (w 0x16bc571495f863e 0x25e627e87a10262 0xd5c209879d0769 0x49420883b292f7) (w 0x1e8449683b69307 0x1314260852c930b 0xd7c1ae8008930f 0x15443bb84769313))) (q (q (w 0x17bc2c3498b8a9e 0x161a4c6c7a10266 0x3184251498f8f42 0x210449e49918516) (w 0x139c3f88752932f 0xc0c3568ac69347 0x2b8e3b48528949f 0x2c260c8809901e1)) (q (w 0x2d061a1821d06ed 0x20ea605c20b04c1 0xcf241dc03709b2 0x21845d34c7980aa) (w 0x41263ec8e318f7 0xa421b8c7f9722 0x1964260846a9903 0x1e2c3e54c838cba)))) (q (q (q (w 0x32162eb85f5141e 0x11ca643c30d0e75 0x80c12e48f191e2 0x22544bb4c898432) (w 0x1cea646c73b1917 0x21846024c8f8612 0x22f45a44c0589ae 0x8645fb4c918202)) (q (w 0x292c1bb8b411927 0x3256011801d0686 0x291a64bc2751489 0x2d040ac8219006e) (w 0x217c525887306ee 0x2d0264cc34310ba 0x2f243dd4b4187da 0x32760148c909937))) (q (q (w 0x3214130889b1359 0x159401486330d1e 0x324a642c20b0ac2 0x82440b4c93843a) (w 0x2c401d845d0042 0x327e0148b8888bb 0x8c650cc9306ed 0x2b408280ff003a)) (q (w 0x6ac63e8bc49947 0x270c1ed8ca5815a 0x329e4f989b313d6 0x864654c11f1035) (w 0x32b61aa83629957 0x2d22657cacf0012 0x32861f883431942 0x1e4c3ca86eb0945)))))))) (q (q (q (q (q (q (q (w 0x2f3a658c7bb0f7e 0x30160d6859b180a 0x23825cdc3051735 0x10bc1d58cb39196) (w 0x1dba65ac305077e 0xcc15e4cb786a6 0x464470816d114e 0xc141df8cb5085e)) (q (w 0x124c28786189973 0xa434784d7174e 0x32f637a86749977 0x4e265dc1b91975) (w 0x32fe0b8816d0172 0x330600288a10501 0x1a346374cc38d32 0x331e2378029198b))) (q (q (w 0x2d22664c4d3158d 0x22c44314ccb8192 0x333e1a98008999b 0x1a64029896f0e11) (w 0x334e35d8bb899a3 0xdac66ac0b90011 0xe746538cd7959e 0x412653c36d084a)) (q (w 0x28c1b54c95992a 0xddc54c87c899b3 0x20e266dc21d0e02 0x6940db83d711a2) (w 0x1a6400143d7835a 0x2d443e587c90ade 0x230446589a70756 0x28c2001c78b117e)))) (q (q (q (w 0x1dac1b44cdd8df2 0x3386279851299bf 0x3284011831504c1 0x338e345865508ce) (w 0xaf2651c1ad1945 0x2122672c307006e 0x2952673c4f3019a 0x7412e4ce98dea)) (q (w 0x9dc32081fa99d7 0x17843058c6a99db 0x269c28987cb0b16 0x193c46084610eb6) (w 0x1e2c66d8ce30caa 0x2444448868b0686 0x2fda635c973129a 0x338e08280ff0046))) (q (q (w 0xee4450886d0005 0x6dc1eb8ca100a6 0x8141068ce3034a 0xd0c3c58cdb18d6) (w 0x4ac004400390ba 0x1b5c56a816b0946 0x14043b7412b8dd6 0x27dc502877707af)) (q (w 0x128c5258be5170e 0x4ac05183610006 0x283c1a189c319ae 0x281c3fd89fb0fde) (w 0x1ecc35489f10ff2 0x1b9c50086eb0dae 0x1fec4fd8c0513b6 0xe4f887f9140e))))) (q (q (q (q (w 0x1114635cb990945 0x1ef43ca879319ae 0x178426e8ac6888b 0x176c4d387c90df2) (w 0x285430986191182 0x336c42e893f1946 0x270a651c59b035a 0x276c0018445180a)) (q (w 0x1fe450387fb13f6 0x1a3c130400393e2 0x33be44884458052 0x94c3e5860d0e75) (w 0x2fdc4608c91134e 0x80c67181b71942 0x1e2c66d8cef0412 0x25cc42e83090686))) (q (q (w 0x8c0db883e84a7 0x1784483882509a6 0x23044d387cb0bb6 0x137441b460d9186) (w 0x2d2465080f501ee 0x2064408860c99c7 0x232c1d8827704f2 0xcc08c8ce3117e)) (q (w 0x29c057817102d6 0x1e2c66d82530146 0x12d2129c3090686 0x165c01e8463103e) (w 0x210400e890709a6 0xf65a480d11942 0x20fc01c80351461 0x6dc26e810510c6)))) (q (q (q (w 0xf201cc3090046 0x33401c8ca10412 0x251430c40399692 0x1374483883f0b2e) (w 0x5c465088190066 0x28c05780f501ee 0x8642ed86f90072 0xddc3e587c9019a)) (q (w 0x94c5258aa71692 0xc241a1878b19b6 0x326464a80fe8073 0x2b40d6859b1946) (w 0xf63c58343078a 0x94e01181b70209 0x18362ed85e1158d 0x34400e88f11711))) (q (q (w 0x2f945c38b491942 0x18343e589ad118e 0x207e1a1878b19b6 0x20dc051803302e1) (w 0x8c0db84dd04a6 0x207e42e88f3103e 0x175c41bc5650aa1 0x2d243e589f70192)) (q (w 0x207c5258aa717ca 0x1b043de87690ec6 0x270c01c86a90d5e 0xd0c0018309007a) (w 0x283c3c587f9140e 0x27c43fd89fb0fde 0xec2001c9f31366 0x228443682810242)))))) (q (q (q (q (q (w 0x276a40fc0530772 0x1aa43df4b899962 0x2e2401e89c30072 0x280464286368073) (w 0x1e5425186e50976 0x27ec3dd87bf0f26 0x32c44ed83090072 0x1efa01cc9f31366)) (q (w 0x1e543dd403d8dc2 0x32565958a06990b 0xe0018c9b0072 0x283c5e487ef0f75) (w 0x329c4f8800307e2 0x35464e400393d6 0x326631c866a8073 0x23dc4bb4c9d8442))) (q (q (w 0x8843408c989947 0xe0018a0c9933 0x1832653c6fd0f91 0x18ca671c4d9099e) (w 0x26846534cef899a 0x33c63c583e1085e 0x241a679c6f50e65 0x194267ac58b0b2e)) (q (w 0x135c57c4cf788b6 0x33ca57cc3090d76 0x2a5c29c4cf39176 0x218465d4cf98f8e) (w 0x239c4a388e311ee 0x33ee3c58ca69977 0x1dba67ec78b1661 0x166c289409d813a)))) (q (q (q (w 0x251c4be4cff815a 0x340657b873292fb 0x10d2681c91d10b9 0x341618981b91976) (w 0x341e0dc81ab137d 0x65c684c09301d9 0x1c7a685c3870716 0x3240804d0d8d3e)) (q (w 0x85c1b3838b0146 0x193a687c34f04be 0xf845984d118416 0x28ec5d74d138f16) (w 0x255c3284d1590be 0x34664a788f49a2f 0x2b42cd8d15179d 0xfa41f588249a2b))) (q (q (w 0x237c55387cc9a37 0x347e37a86729a3b 0x211608e80cb1089 0x348610b80c90719) (w 0x2032691c11d075d 0xf845e24d25823a 0x4e40b680c69a4f 0xa6c19f800700aa)) (q (w 0x130c16482cb05c6 0x1e4c3ca865f0946 0x34a637383690f7a 0x283c695c7ed13f5) (w 0x10dc1f081b91a5b 0x2812697c3bf1736 0x1dd43bc8a0f19e2 0x238c44a84449a63))))) (q (q (q (q (w 0xae2699c3131a5e 0xcc1008d3584e2 0x24063816d0472 0x1dbc25180970b06) (w 0x130435487b30da6 0xd3c1b4865d0cb2 0x21040658818812f 0x1bfc37b8567120e)) (q (w 0x1cec39984a309a6 0x1b943698b5d176e 0x1fb43de89fb0d52 0x1a146788a0f1792) (w 0xda40518097140a 0x218447088a7069e 0x34bc47288bb11c6 0x80c18983bf1a62))) (q (q (w 0x25e4d98d330412 0x34c63c986d30f79 0x276a699c0170209 0xd3c4f58d29012e) (w 0x5b204bc727084a 0x8043b782bf0b06 0x4ac2518cd50472 0xd3c3de86d70dd6)) (q (w 0x8e40c9838c8257 0x335405c8b950272 0x128c024817102da 0xd3c09587930f2a) (w 0x123c33287328257 0x226c47c897504be 0x19344ab8955129e 0x18e4345802908b6)))) (q (q (q (w 0x2ab65568732857f 0x34a61f086fd19f6 0x26cc3de86a9057d 0x280450289f30626) (w 0x16402a833e857f 0x2e409c8c6b1a6f 0x128c024817102da 0x34e63c987950f66)) (q (w 0x34e404b812b057d 0x2812095c4250e4e 0x1dd43bc8a0f1a52 0x34e43de86a90256) (w 0xc4c393842513d6 0x4ae04b8a010d16 0xf040d580ad1901 0x27ac4f9812b1386))) (q (q (w 0x2112095c3131366 0x20340298041014a 0x8ac443888d1062 0x1d743ad863908ce) (w 0x12a4031827704ea 0x193c32a82590e76 0x225445d82bd056a 0x239447388a7129e)) (q (w 0x1aec10588e111c6 0x4ac4ed83bf1a5e 0xc4c04b8a010d16 0x26cc4f289eb13e6) (w 0x64c0fe838c812f 0x2e45ca8139112e 0x1240b8816d19aa 0x1e542518763069e))))))) (q (q (q (q (q (q (w 0x132a095c7bd0f26 0x18640198455099a 0x28ec4a381590a32 0x2f1447088e710e6) (w 0x270c1e080ad0b36 0x1e4c3ca84a30256 0x6e44f586e10f7a 0x1b7c1eb84a28257)) (q (w 0xda215fc7bd0d9e 0x331c33c484599aa 0x8c3064c818472 0x1f2c13087030e0e) (w 0x320450286810f92 0x1964500820b108a 0x1e543d984a3094a 0x2f3c4e182bf0f26))) (q (q (w 0x23dc68989f70ef6 0x238c5538861112a 0x276c1828d2f11be 0x283c1f0878b0256) (w 0x281c3fb87eb13f6 0x27ac4d989f3012e 0x226204bc9e5069e 0xe3c1b1412b928e)) (q (w 0x25c640c9f1057f 0x270a04bc9e5069e 0x32e465a88871a4a 0x9d4008875d0456) (w 0x1954327825904ee 0x253c44a82bd056a 0x2e6c47088e3114e 0xc241f083bf1a52)))) (q (q (q (w 0x2804640820b0d16 0x32c435486e513b6 0x1df44f2834f0f7e 0x1e4c3ca84a31792) (w 0x32064f580970f76 0x329265ac4550995 0x320464a4ca587c2 0xfd43e54097812e)) (q (w 0x1be435587329903 0x13c42c58512992b 0x1aac31d864e9973 0x349637e87c6998f) (w 0x8aa001c003012d 0x1a3c61a40979112 0x6e465d84369a53 0x101c1934cbb8626))) (q (q (w 0xe0018a0c9a5f 0x21b269cc3e119f5 0x15bc09082271116 0x33406882dd03e6) (w 0xeac69c87cb0f92 0x2a9c5a4837716a2 0x10c446f8a4b1192 0x222e3c583db0686)) (q (w 0x275269dc35506d1 0x118448540038006 0x203269eccc70caa 0x1f2269fc51508ce) (w 0x35063c583f30e02 0x81431e8c3f1509 0x3516046880e9a87 0x1f2a0dfc87d037d))))) (q (q (q (q (w 0x32026a3c17702f2 0x3512640c78b0306 0x2d7c06f4d458ade 0x162c2ed857296bf) (w 0x15a42894d4989e2 0x60c07f4d4b89e2 0x1b9c3de4d4d8346 0xbfc1ee842e9a9f)) (q (w 0x68c1ef84309aa3 0xafe1a782be9aa7 0x16b26aacd4b0bcd 0x1452497c815125e) (w 0x242c255c5130956 0x96432587329aaf 0xdac1a7839c9ab3 0x35762128d5b86d2))) (q (q (w 0xd3c6afc38f06c9 0x358e2c586129ac3 0x240a5cdc3e11735 0x203440888390df6) (w 0x964006825e8df7 0x359e0518d5a9acb 0x10c2497c4ab125d 0x18626b4c3c10366)) (q (w 0x1b9c32f4d6b8362 0x35be0f6822a9adb 0x35c601181b50209 0x20e26b9c2050c9d) (w 0x4126bac3f907ee 0x18ca6bbc0230352 0xc1c1304d7989c2 0x35f636c87b69af7)))) (q (q (q (w 0x14526bfc5d70f95 0x241c40c84f3014e 0x1aae35c86ab0c96 0x242a6c0c0a71461) (w 0x34f66638d3d0d72 0x333a6c1c3ef06f1 0x36161b48ccf86aa 0x97a6c3cd2104bd)) (q (w 0x1a641404d898456 0x9840f6825e9b17 0x7410682609b1b 0x36461a48a849b1f) (w 0x20926c9cd870205 0x220410a4d95836a 0xddc6498378842b 0x80c10c82589103))) (q (q (w 0x2e7600e8b9c9b2f 0x11326cccd971022 0xe3c697c4531a5e 0x367601281049b37) (w 0x1aa43d38ba90cbd 0x35ce31e8d729753 0xda26cfc3f106ed 0x1af43d44da18682)) (q (w 0x33544df4da38b46 0x36960bd83aa937f 0x2f822d5c9050b55 0x1f22482c44918be) (w 0x3440814da78df2 0x6d421b4da9834a 0x13c42884dab8622 0xc6e45b831a9b5b)))))) (q (q (q (q (q (w 0x1f226d7c43d06d5 0xd0c5c34db187e2 0x119c1068bb29b67 0x19d26dac94f1476) (w 0x10ba6dbc7790472 0x10da6dcc2ff07d2 0x36f61828dbb8372 0x36fe064846f0aad)) (q (w 0x3706481863d1021 0x370e38787990fbd 0x19aa10ac8090429 0x3446c148098eb6) (w 0x18ec3264d838686 0x371e0ba81009b8b 0x37263c283c9150d 0x372e16e82d304b1))) (q (q (w 0x37361a4863d10f5 0x5d60ba81830c25 0x309a388c7110e9d 0x1140b84dcf8bae) (w 0x374e31d8d109ba3 0x2dd26eac4550cb9 0x24542884b75860a 0x28ac3d54dd79332)) (q (w 0x266448a85189bb3 0x352608f8d489bb7 0x14146eec3550edd 0xfbc1f688248a0b) (w 0x2e1c54c8cfa87df 0x299a6efc34307e2 0x28c28a4a678b32 0x2544326875b06d6)))) (q (q (q (w 0x23dc4cc4de1922a 0x37963d484931bc7 0xd0c67e8a9917c9 0x134c5644de787e2) (w 0x1cec3998ac989ba 0x135c0d68acc9bd3 0x46c0cf81529bd7 0x13740db8acc9bdb)) (q (w 0x37244ca8dea959b 0x2a6e1898a9a9bd7 0xd9a6f7c8b1122d 0x376c3d44df1869e) (w 0x2e41b44df38b32 0x37de47d88c49beb 0x37e635f830917d5 0x13c42c88dd70f59))) (q (q (w 0x2b40d58ba69bf7 0x21be43789069bfb 0xea41d586950242 0x38061d5808d1bff) (w 0x380e326875b0a21 0x3442702c45b0d1a 0xcc42294e078d8a 0x382e1838bf69c13)) (q (w 0x32241bd825f0412 0xa4343822116f2 0x169c6ed8dc896f3 0x83440c4e0d815a) (w 0x13cc61f89071a86 0x144436186b10ebe 0x1a345d78e051bf6 0x254448a899308b6))))) (q (q (q (q (w 0x350e2cc87ad1332 0x1eaa707c5dd0f8d 0x1b14708ca411336 0x21844a14e139c0e) (w 0x385e55787329c2b 0x1dc65f4e1996b2 0x387655c87b09c37 0x1fc4209877518a5)) (q (w 0x17d45464c538f3e 0x38860618c149c3f 0x311e19984e5188d 0x23ec5c3875f0a71) (w 0x19ac4b18961118e 0x37dc29c4e238442 0x388c3ae875b170e 0x82c6084e238d0e))) (q (q (w 0xd141a3880c9c4b 0xc2435d8c109c4f 0x33c5224e298416 0xd6c0044e2b81a6) (w 0xa541004e2d86b2 0x13d427b8a309c5f 0x374e3598dd29c63 0x412719c7590f91)) (q (w 0x3c271ac01d0156 0x11b4293409b8136 0x38e645c88c29c6f 0x20e271dc18b01d5) (w 0x5640be80431062 0x35407f4e3d82a6 0x2c961ab8b249c7f 0x22c4333872b0919)))) (q (q (q (w 0x2bcc488891714a2 0x116c31c84711802 0xc9619c83249803 0x31c2720c1fd052d) (w 0xeda6fbcbe51bee 0x318a721c35f0252 0xbac7204c6386ba 0x2ebc58086549c83)) (q (w 0x1f82722c45b0d1a 0xdda723c2f105e6 0x2fbc6e44e499496 0x23925f7c0ad0b4e) (w 0x69c2184e4b9176 0x2662727c3e51c9b 0x2f5421b4e5190fe 0x3242eb898a97ab))) (q (q (w 0x395666783669ca7 0x11b272bc3e51489 0x12fc2364e599636 0xc4c2224e5b8a52) (w 0x397e45889449cbb 0x398630c897d0e75 0xa41308a8b0205 0x238c2164a8b8d1a)) (q (w 0x399647d89609cc7 0x399e5c38a4d0869 0x2dde36c8b770cad 0x3fa711c4711c45) (w 0xe445f34e69835a 0x13ec3b74be786a6 0x39b650c8bf69cd7 0x340e29e8d0301fd))))))))) (q (q (q (q (q (q (q (q (w 0x1ce421a87c50c2d 0x218445d88e31286 0x135c347810510c6 0x39be0dc83130052) (w 0x166c26b81b31cc1 0x39c61898b669cc3 0x6ac289891301fd 0x255c44d84449ce7)) (q (w 0x193458085109ceb 0x39e61828e249cef 0x231273dc5091905 0x22f40804e7d904e) (w 0x1e4c3dc4e7f86f6 0xcd619a84529d03 0x269c29c87571c1d 0x199c4b0895d11f6))) (q (q (w 0x3a160dc84349d07 0x1862743ca3b0a25 0x30c2944e8989ba 0x3a3635d87329d17) (w 0x3a3e26b868f0e71 0x199a748cab50869 0x1d7c4404e9388e2 0x3a5e723841c9d2b)) (q (w 0x3a6629e87571661 0x1d4c3a482e90e49 0x3a763ad86529d37 0x3545f2875f0a79) (w 0x332626e8cc89d3f 0x199a750c5b50a51 0x11642464ea38eb6 0x3a962ee860d11e2)))) (q (q (q (w 0x1832753c789158d 0x1bf465387cd0f0e 0x3aae27d85269d53 0x3ab61f483030869) (w 0x3a9a757ca5111e5 0x20bc0204ea78f0e 0x269c74c4eb19052 0x3a6646288c111f6)) (q (w 0x1cb466487870f91 0x329c3aa86669d67 0x66404980ea9d6b 0x185a75bc5530a9a) (w 0x1b942354eb989ae 0x150275dc65d0cb2 0x8e41c64ebd9cca 0x10ba75fc3590ef2))) (q (q (w 0xf9c5354ec1879a 0x3142944ec396b2 0x2f7637e8bdc9d8b 0x31da763c0c31ca9) (w 0x1bf45ed4c778cfa 0x26543074bdb8cfa 0x11c42484ec98f52 0x2a943364ecb8d06)) (q (w 0xfa410f8ca71d9b 0x26543d84ecf8dfa 0x3a1e7438940932b 0x29ea6f7cdef0925) (w 0x2e440814ed1835a 0x2a9c6134ed38862 0x2ace55987ac9dab 0x3b5e38086f9158d))))) (q (q (q (q (w 0x2b1c76cc7810f55 0x3b62527c303149e 0xfac5634ed98d5a 0x1d543d44edb87d2) (w 0x1ec276fc64d1dbb 0x2b1a5f4c5a117d2 0x247a770c5df0bb2 0x6ec21b4ee394c6)) (q (w 0x6ec5634ee58622 0x10bc21b8e4f07c6 0x1ea45578b429dcf 0x16344814b438efe) (w 0x3ba63d687ab0962 0x1eb2775c7830f59 0x3b8e3c18c291dc6 0x34663268d190919))) (q (q (w 0x3bb665386fd1559 0x2042777ce2706f5 0x328c2494ef1814a 0x16445634ca38e76) (w 0x29c057880c9de7 0x193277bc1011deb 0x1f2277cc9a5129e 0x31455e4aad955a)) (q (w 0x3bf6064898a9df7 0x35477fc471186d 0x1f2454c837c9e03 0x1ac41028a309e07) (w 0x1f2c56b86129e0b 0x3c1e3af853e95af 0x26b2784c2f10479 0x6e459881031056)))) (q (q (q (w 0x3c362cc86129e17 0x13b45ff4f0f8372 0xdec3ae866a9e23 0x249c49188c71172) (w 0xdec71c866a9e27 0x3c4c29f875f0eb6 0x154a789c0d508e2 0xdec33580c908de)) (q (w 0x3aa78aca4b14a2 0x38540814f178332 0x87410c8a449e33 0x3c7645d88629e37) (w 0xb278fc703158d 0x2a9c6e74f2180ae 0x16645868bfe9b9f 0x3bb2586ca631476))) (q (q (w 0x24dc2f64f238cfa 0x1e0435a87aa9e4b 0x2c9e59387c89e4f 0x1eba794c19d0209) (w 0x28ec2888f2b8eae 0x13343a84f2d94c6 0x202640485389e5f 0x1dc43ef819b0fc1)) (q (w 0x1fc43ef4f318e26 0x130c2354f338bea 0x3cde0e1805a9e6b 0x99a79cc32d1731) (w 0x3cda79dc337072e 0x1b4414d4f3783a6 0x1ef279ec2cb0582 0x22d279fc5cd0dbe)))))) (q (q (q (q (q (w 0x1dc458b48b5901a 0xb3c3344b178fd6 0x1dcc2a64f4185a6 0x6144124f438bea) (w 0xb4430c861300de 0x3d1e2c487be9e8b 0x3702775c5951dd5 0x176c3094dc18c76)) (q (w 0x1d6c326458f8b1e 0x1eaa7a5c5151e93 0x1ea27a6c7810d62 0x1b446344f4f97f2) (w 0x3d461e283aa98d3 0x2bae1aa839915d5 0xf5a264c4c917a1 0x8021ebc79b0ee6))) (q (q (w 0x128a5e8c2ed05e2 0x3d5636f8f538d9e 0x3d5e36986e50945 0x13ec2ac85bd1c6d) (w 0x1d543ad8cf89eb3 0x33e623885dd1d06 0x2eca741c351076d 0x306a7adca3b129e)) (q (w 0x16845594c1b8efe 0x99c03e826a9ebb 0x2e1c5b287ac9ebf 0x1f8a7b0c3430786) (w 0x20927b1c5f10f36 0x3b213ec90304fa 0x6e45d340ed8322 0x3324396869c9ecb)))) (q (q (q (w 0x18e433e86689ecf 0xd0c1f8837e9ed3 0x264c5288f6886ff 0x219407e4f6b8dfa) (w 0x1dfc7b587a881fb 0x3a1c3094f6b8d6e 0x18e433e864e9d0f 0x20e42f087ca9edb)) (q (w 0x1adc7b64f6f9aea 0x3dce1fe844a9ee3 0x2214bc2ed052d 0x3dde2948f75817a) (w 0x210435886c3120d 0x3dee1f88cfa9ef3 0x1eea7bec3cd1625 0x335c4dc4f7f8b12))) (q (q (w 0x3e0e3cb8e829f03 0x1974051845515e5 0x169c48c85129f0b 0x2bdc3274919815a) (w 0x33f61f88cfc95ef 0x3c8e3bf86b71e45 0x3a1e0d9859b1d0d 0x1f227c3c4c10ea5)) (q (w 0x1ea27c4c3e90e0e 0x85c7b44f8b955e 0xf644b9838714a2 0x1adc33e8f230e66) (w 0x2640764f8d8dfa 0x3b635f8b588133 0x1cca7c7c2350715 0xd645cf495992b2))))) (q (q (q (q (w 0x1adc7088f70973f 0x3e46732853e9ee3 0x8c61188419070d 0x16844cac9950c31) (w 0x396c2954f93835a 0x3e564a987b09cb7 0x30e651d8a631871 0x26562d081b31329)) (q (w 0x3e562cc8f951779 0x380a7cbc5b30b0d 0x1ebc4cc891512a2 0x3e4e26b8f929c07) (w 0x11c406a8ebd0ccd 0x3e66283876e9d7b 0x13bc2d380ad17e1 0x14fc47d87609f37))) (q (q (w 0x1fe03f826e9f3b 0xe2e1c58197070d 0x14e2135c02d04d5 0x3e7e2ee8b310eae) (w 0x3e8622c845f1461 0x2d627d1c4d90925 0x3e9e5318fa59456 0x2f8a774cf4d1dd1)) (q (w 0x5ba5f1c67f0c72 0x136430b4fa98252 0x13640dd86189f57 0x140c07385569f5b) (w 0x9ae7af826a9f5f 0xf3c7ae4fb1845a 0x3ece13c869c9ebb 0x19d27daca630f61)))) (q (q (q (w 0x2b45da4fb7845e 0x6b42cd8ae71f73 0x3eee04c838895cf 0x33ea6f7cdef0a21) (w 0x3a927dec95d134e 0x186437c8701036e 0x23dc45d89470e62 0x26644cd899d0bc2)) (q (w 0x1dfc35b87a91d92 0x1ee2752c68909ae 0xd5c1c34ec98da6 0x3ebc0044fbf87fa) (w 0x3a8c29f4fc188ee 0xeea751c91d14a2 0x1c2508985052e 0x37da099c13306be))) (q (q (w 0x19fc32742978bba 0x13ec4fb49858c72 0x39f45f24fc393e6 0x1cbe3978f669f8b) (w 0xba7b3c6871e25 0xbe088811300f6 0x3fa7b3c2211ecd 0x1afc7c94fc79722)) (q (w 0x3f2e4a987ae9f93 0x3d863c283db1ec1 0x1ee2734c0d51cd1 0x1b3432c4fcd8dae) (w 0x3f4614783ba9f9f 0x40a560c0a31581 0x6dc2488ccd999a 0x169c7394fd389b2))))))) (q (q (q (q (q (q (w 0x3f5646388ae9ce7 0xc4c12c4fd797ca 0x244c67f4fd98d0a 0x3f6e0fe823e9227) (w 0x3f760b581290011 0x3f7e3c282770761 0xf27f0c4c30095 0x1b6432b4fe38ff2)) (q (w 0x3ebe3bd8fae9fcb 0x37d24c6c5031319 0xd747174df586aa 0x3cce3b98f329c5f) (w 0x2ef2118c7750461 0x1e840994bbd8cfe 0x339e1a38ce68267 0x3522676c34919d9))) (q (q (w 0x1e0c6fd4d498f1e 0x3ce63718f389bf7 0x30725eec67d17b9 0xd247ef4c1d8792) (w 0x26461ae89909fbf 0x20ea494c6e31251 0x914001483b8362 0x30063418c009fcf)) (q (w 0x26525f3c00717cd 0x19fc7ca4995879e 0x2be63478af89f2b 0x293a7e0c77b1f81) (w 0x251c23c4a4f862e 0x266448a8511133a 0x264c48e84ef0bba 0x3fa62cc877f0f5a)))) (q (q (q (w 0x3f4a673c0a719cd 0x82c57c4fd3804a 0x39ce0568e7295f3 0x3fae05f839906c9) (w 0x4b44c74fed8ece 0x1b4438686a6931f 0x85c65e4fef851e 0x3fc651a8514997b)) (q (w 0x30aa605c68d1815 0x2d3c5c34ff386ba 0x3fde3ce89ea9feb 0x3fe61ec83db0fc6) (w 0x398a7fdcbc11771 0x22f41bc4e63912a 0x6f643e81bc917b 0xe1c10082ed083d))) (q (q (w 0x177456b42ed8716 0x2b1a1c5c5a10366 0x2d643d686c30b1a 0x1ec220fc77f1e9a) (w 0x237a43ec6c30b3a 0x384a76aca711daa 0x216406f4ffd8d02 0x22406f4fff8772)) (q (w 0x400e1a88a80a003 0xd9261ec5031879 0x1b3c3dc500586a6 0x31863518c60a00f) (w 0x40263d0812d076d 0x2522805c1650595 0x298c7a749498f3e 0x116c7014f4f9476))))) (q (q (q (q (w 0xa4c1da500d8d8a 0x25ba149c79f07fe 0x8c08143ff80a6 0x1f1a808c1b7201f) (w 0xda2809c7cb05be 0x82c45550159272 0x166428c48ab8d8a 0x4066096816ca02f)) (q (w 0x252280dc45b1e95 0xc4043501d852a 0x408623b8556a03f 0x1d2a811c7690ec6) (w 0xb1a812c7510976 0x116c57c50278092 0x326e2e28c9a95f3 0x3382680c6fd1a01))) (q (q (w 0x2bc6da4ce1814e 0x1e844c48b349b6b 0x1e543de4b35825a 0xd441b250298dce) (w 0x27ec3f88a06a057 0x2b841b4502d941e 0x1ee426287ba95c3 0x40c635b8654a05f)) (q (w 0x273c4e9867d13a1 0x1a043458a02a067 0x27f434289fe9407 0x128a4fed0331406) (w 0x1b5c25149ff8dd2 0x2f442104a038dd6 0x25243cf8193167a 0x1142518b031676)))) (q (q (q (w 0xa2c59a835d0092 0x27fe36a89fea067 0x98c10050358592 0x275c79189d084c7) (w 0x28324e7c9cf13a6 0x27465008a070d6e 0xc76616832b0639 0x2642791c22f1fe5)) (q (w 0x3fce59a80492066 0xb02819c0d50bcd 0xa2c7f9903792be 0x25e04b8d1aa073) (w 0x40ee1458ff30591 0x5b2174c2e90e41 0x280c5064721898a 0x96a81dcb352076))) (q (q (w 0x80281ec2dd05a6 0x40fe1ae828b0472 0x30541b180bf0739 0x40fc81c8f2306ba) (w 0x8342339030a073 0x3e34502503f8d16 0xe041c28a01141e 0x8045e8824112f6)) (q (w 0x40d4189828b06ba 0x49418e89912076 0x128c7f9828b1292 0x273a1c0d039166a) (w 0x2f4417c824112f6 0xa2c1ae82c10402 0x2fc1b5438587b2 0xc741c089d49323)))))) (q (q (q (q (q (w 0x3fcc1458949024a 0x1b445038b350946 0x257c4f88b350946 0xb247f9828b0582) (w 0x9021c0c28b1fe6 0xb04100894985ca 0x9141458ff306ba 0xa2c7f982c092bf)) (q (w 0xbe419089ce9f1b 0x271c4eb83e70582 0x1e74092831d1396 0x3fcc81a8c630766) (w 0x257c81d8b350516 0xe1437182c8938f 0x40d481d838112be 0x271c7f98b350516))) (q (q (w 0xb240928720870b 0x30b457e8385063a 0xe041458ff3138e 0xe161458ff3206e) (w 0x1c8619086e3058d 0x283a4afcd011ed9 0x1ccc4e3ca050dfa 0x28147b48a00939f)) (q (w 0x273c4e3897314a2 0x8043548217140e 0x27f47c682f90592 0x25ec4c1831d0e42) (w 0x40d41c0835d070a 0xc7659a828b1fe6 0xc721c0c39d06c5 0x2994589431da072)))) (q (q (q (w 0x38721c2c3cd1d82 0x2b3a390c3cd0b32 0x1cbc398497b872e 0x16e4251472f8e66) (w 0x232c45f49838b9a 0xd1c066837a938f 0x27f65328b58939f 0x168470e4b3596ce)) (q (w 0x6ac5fe4d018366 0x3db61c883629ed3 0x20e2551c3911545 0x3e3648582fd0616) (w 0x2b7a7f9c30b158d 0xe4456f5035872e 0x40e61888432a06f 0x358281dc15b1829))) (q (q (w 0xd0c6cf5041818a 0x410e111880c9b3f 0x411605f839306d5 0x18ca823c22106f9) (w 0xd445415049833a 0x412e1ed8d689507 0xd8a5d6c77b1759 0x413e1a7904d8726)) (q (w 0x1502828c3cd1c25 0x7f411e50538192 0x415e31e81faa0ab 0x25f639d897d1d71) (w 0x14445a5cb4b0f51 0x27aa82cc45b0d6e 0x1afc70c505b95be 0x13bc2ee8e86a0bb))))) (q (q (q (q (w 0x417e3cb87bc9d0f 0x2972830c589181d 0x10f456f4a5d8732 0x41961e78a9aa0c7) (w 0x2b1a833c6bf0f55 0x3c6c1bd5069894e 0x41b61ec8c62a0d7 0x2fc837c39906d5)) (q (w 0x41ce35482c4a0e3 0x41d635e85a90f61 0x193283bc313085d 0x7b41bd507988c2) (w 0x41f635e87b0a0f7 0x84282ec30d20b9 0x2d0a108c005110a 0x221626b86830b32))) (q (q (w 0x35aa5a1c77b14ad 0xc5c21b4d6b89ba 0x1ae4306507f8376 0x3a662ee8e98a103) (w 0x281c3cb86e10f79 0x37a841ca0d13b6 0x129c30b508590ae 0x172c50644a78c26)) (q (w 0x37a843c9f31386 0x2bbe046812115de 0x128c844c7931f99 0x422e65885c10b62) (w 0x11aa846c68b0c9d 0x14044c7508f8992 0x424e3cf8feea123 0x2ffa2bfc57f0edd)))) (q (q (q (w 0x29043264b4b9696 0x396672c8526a12b 0x425e2da85c70945 0x276a84cc5011ead) (w 0x1e84251509ba116 0x11a43b7879f213b 0x16ae36185aaa13f 0x14ba850c2010011)) (q (w 0x15ec09c50a388aa 0x1532852c16702e2 0xb545634f179e2e 0x42a61868dbaa14f) (w 0x40a855c0a301fd 0x11dc2a650ad8302 0x42c638b805aa15f 0x1f9c3f187e10bfe))) (q (q (w 0x2d2e2cc8b4aa167 0x35f285ac4fd0945 0xd5c3b750b78fd6 0x8e456150b98f3a) (w 0x310e62184a29587 0x28263f687f11411 0x128a85dc7131e65 0x42f63dd902f0b6a)) (q (w 0x42fe23486e90cb5 0x295a860c4690945 0x14042c34a5789f6 0x62c03a81e6a187) (w 0x19720b7c16b02de 0x43163cd81e7a182 0x431e20983570719 0x128a864c7eb0f75)))))))) (q (q (q (q (q (q (q (w 0x1b4c32f50cb8db6 0x2bbe0bd8aeea19b 0x19ea867c18511b1 0x1fb43ef50d18e32) (w 0x3d8c25150d38f22 0x38b46328008a1ab 0x435e6eb8c4c98cb 0x270a86cd0c10cad)) (q (w 0x168429490db8182 0xc4c74750dd8b12 0x385e70b87aaa1bf 0x3b82870cab5086d) (w 0x175c3f250e38d22 0x1f9c62f50e58dea 0x8e433c4c5f80b6 0x43a623a8c20a1cf))) (q (q (w 0x1d2a875c5bb0945 0x43be3a490ed810a 0x43c63268b010a2d 0x25ba879c0b30011) (w 0x73402d50f5800a 0xf8c181842ea1ef 0x43ee1ed89eaa1f3 0x13a287ec9831385)) (q (w 0x1d2c58d90ff810a 0x1f7a880cfe50e92 0x128a881c79b0bf6 0x276a882c6db0d9a) (w 0x71c02d49299252 0x1e74721510783b2 0x1e6c2fd87e8a213 0x1b5636a865ea217)))) (q (q (q (w 0x282880c6d92201 0x1c561510d8252 0x36966d28e009587 0x39c05086031f5d) (w 0x3d543de40a18a06 0x443e3b485011c03 0x344e6b489a11a25 0x24043e3511187c2)) (q (w 0x29246e55113a026 0x1952524c9011b72 0x1dfc1c54dcb92a6 0x6cc3bf8f5c8717) (w 0x1e5c3dc4f5d8bba 0xf0450689eb222b 0x1aa44748433079e 0x1a3c5e38e611296))) (q (q (w 0x6cc50388050626 0x445e4fd859b13e2 0xd9c88cc0b50011 0x11ac7f2511b8472) (w 0x447e0d38612a23b 0x3f9436988050f71 0x28ec5128baea243 0x2012891c45b129e)) (q (w 0x11b2892c7bd0dc2 0x44943dd44c38986 0x12fe25f911ca24b 0x209468d82ff0869) (w 0x2c41028810a23b 0x28ec5da91230152 0xfac72651278b36 0x6840d78824a253))))) (q (q (q (q (w 0x44b61888d1aa257 0x8fa7d5c1b11f55 0x44be1c683b505d6 0xed2898c5b902d5) (w 0x16a899c38d03fa 0x44ba624c1291892 0x1b64402512fa266 0x6f289ac7bd0f76)) (q (w 0x6f621784310622 0x270a7edc2eb1fb5 0x1f0c3345045a08a 0x1c0c30647c38eaa) (w 0x28289bc7c91f12 0x70487b40a186b6 0xd6e238848e8383 0x123a0f6c1ed0cd5))) (q (q (w 0x1b841654eaf9d5e 0x358e2ed8d62a1ef 0x144a897c357225d 0x2b8c8924b47968e) (w 0x44ee57187bca273 0x2bea89ec5dd0a79 0x38c089811100f6 0xf3c4e141138ef6)) (q (w 0x18e43408e0695f7 0x129c5098ac6a27f 0x10c48968436a283 0x141a896cdb92256) (w 0x60429e51438b06 0x451e1388200a28b 0x30328a4c31319e1 0x31844c140c18182)))) (q (q (q (w 0x123a606c7bb0f72 0x140c886514b91ea 0xee41888d64a21b 0x45363b383689acb) (w 0x27761f383e113b9 0x3fd65258aa71fe9 0x19428a7c10b06d1 0x389c1bb515188ce)) (q (w 0x86010824b22a7 0x453a125c31d0011 0x85c33b514f999e 0x3c6a8abc6f522ab) (w 0x45661bb837901b2 0x425648b87552129 0x215442c8d651019 0xd1c0c1870701ba))) (q (q (w 0x3fd48238a1f068a 0x292c1f38221170e 0xd445504d6594a2 0x44c60969130a2b7) (w 0x28128aec3051d81 0x368c76b515f8d0e 0x38488651618efe 0x44368a7899081c3)) (q (w 0x1442070c35f01c1 0x430429647a78f4e 0x453e69887690f2a 0xf0c7385163a26a) (w 0x305453989eb140e 0x2d9c188841e9ce3 0x13a28b2c3c31682 0x279225bc657096e)))))) (q (q (q (q (q (w 0x3c6c8a95167a09e 0x4462054c0b10152 0x27ac60a810b159e 0x82c891410b9ad2) (w 0x166c51c8a010d1a 0x29cc4ed515393e6 0xbfc10e82e0a2d3 0x209448186930d2a)) (q (w 0x280434691271c0a 0x1784267915322d2 0x163c55486191f5a 0x239c51d894f128e) (w 0xf9c08588df11c2 0x445c0d989f30b36 0x270c4f9916707ce 0x29ac626410ba21a))) (q (q (w 0xf9c1e781b305c3 0x279450689c30b36 0x4434827810b13e6 0xb861e782e08217) (w 0x42e4f8810b13a9 0x45ae18283cb085d 0x45b618881af0869 0x367a085c10b13f5)) (q (w 0x1e4c8904a4d949a 0x147e8b1851f212e 0x44861898e911d71 0x1e5c8418fef212d) (w 0x35a48b589eb13b6 0x40f27f7ca070f4a 0x45642408ea7041a 0x1f347d58617094e)))) (q (q (q (w 0x285c7cf8b31169e 0x24745538895128e 0x237c47188e71496 0x147c500868d1fde) (w 0x6cc1f385dd2242 0x27dc2ee8e23140a 0x270c4f280c307ce 0x413c085855b221a)) (q (w 0x27dc1c58a0c894f 0x270c4f283e7094e 0x413c886810b0ab6 0x42e4fd89f113aa) (w 0xde2070c0b301c1 0xe2e1a0876d1862 0x22253c0bf1b09 0x8348a8451f9bea))) (q (q (w 0x389c3358a531863 0x3742a7885508de 0x2e1c82383470192 0x18e434082210a62) (w 0x27ac070824a8a9f 0x45743d689db0786 0x26b44d288e914c6 0x30544f540e1941a)) (q (w 0x276a529c3c30cd7 0x1d9c1c54e238496 0x6ec18584349f3f 0x3fbe7aa88049f57) (w 0x129c4e1503d8f7a 0x35b622a8d6c894f 0x276a886ca651835 0x445a890d16b163e))))) (q (q (q (q (w 0xf9c1708a0d22a6 0x27cc0d9859b11c2 0x28c6b68518a22f 0x3e7c88b89db06d2) (w 0x237c5258aa90bae 0x239c4a388e11476 0x6cc1708a0d2242 0x459c1f389f30b36)) (q (w 0x35b64fb84a70216 0x35b488bc5dd1551 0x283489088e7128e 0xf9c4f9859b05c2) (w 0x35b625381b322ce 0x1f3428884611201 0x1e245538ff51476 0x24fc4a087570f0e))) (q (q (w 0xf9c0d98aa915ae 0x448618982ff0b36 0x1a042a79127117d 0x23d4010848e8a9f) (w 0x1a34893845b117e 0x447441c854f11e2 0xbfc89085d70bc2 0xf9c0d9916d086a)) (q (w 0x2eba010c9f713e6 0x2aa42eb8f9f146a 0x239c5258a3b128e 0xf9c01088df11c2) (w 0x3cc4fb89f30b36 0x2804253810b22ce 0x448474840219ada 0x280401085dd222e)))) (q (q (q (w 0x459c1f389f31ada 0xc62010c4a70366 0x1bc0298eb3116e 0x22de71983768a9f) (w 0x2752554c2cf05a6 0x8846cf40218042 0x31d61108c749adb 0x128a010c02113e1)) (q (w 0x3a461af81291fa2 0x26a446388b903d1 0xf9c37e87cd135a 0x1a143e18ca683d3) (w 0x269c46188b90442 0x2a643e547c39182 0x287a759c78b1b3e 0x1a1465387c3154a))) (q (q (w 0xd1c06e4f9f8dfa 0x3e7c3ac8b86a22f 0x347421a47c38f86 0x4da68ec3130dfa) (w 0x29346b441938326 0x306e5318c1a949b 0x3e7e1e7910d0861 0x443627784f301b9)) (q (w 0x1f343e587891dad 0x3b5c75387c8a243 0x28862768a20a24f 0x45466b489a119f5) (w 0x27aa8a9c5b52181 0xf9c1108e21149a 0xe2a526c9c313ca 0x237c5258aa71afe))))))) (q (q (q (q (q (q (w 0x456c4f5878b1ad2 0x2934502877715a2 0xf9c0618529212e 0x2ccc27d89e51386) (w 0x2754010810b209e 0x293687f874a8717 0x1542599c1b31f3d 0x264c3bb8a4b1996)) (q (w 0xf0c7b08c4d140a 0x309c2eb900313d6 0x2ccc4e190dd01c2 0x279450683e70efe) (w 0x394c61340e189f6 0x332e5258aa706f2 0x84085904f01c1 0x1eea070c9d50716))) (q (q (w 0x172c3b484fd207a 0x135442040c18182 0x3324384890112e2 0x35fe71089ea8717) (w 0x27dc06089c31a26 0xf9c07080210216 0x44a48b240c1a2ce 0x280471089eb0786)) (q (w 0x45744ed80c31ce2 0xf3c218410b87ce 0x298c0854d138366 0x26b44d288e9118e) (w 0x28344fb83e71256 0x38406089d513ca 0x2a82010c021209e 0x130437740c186ba)))) (q (q (q (w 0xed40c983ba81c3 0x1eb43848b268217 0x64e3bf83e71ec2 0x1e2c5a48e530f95) (w 0x8601089f09257 0x22e434384711011 0x20264d589a911f6 0x7a2010c02113f5)) (q (w 0x2cd20f4c3e70f86 0x10c23e1c3130d6e 0x32ba550c1b30796 0x394e0108b278736) (w 0x29f2738c2f904d1 0x2ad42194a7d817e 0x44641b54433978e 0x18627cfcacf1ec3))) (q (q (w 0x40f60dd843500de 0x153a86ec2cf0a9d 0x153e21a861905a6 0x186287fc5e1223d) (w 0x321a86ec43521ba 0x321e34486bb09ae 0xe6c4c8c9911385 0x245474e8510a23f)) (q (w 0x44a64cc8e9d92a2 0x12a8b2c46d1d55 0xa3c5c582c30656 0x13f47504b8b8dae) (w 0x29445538eb49d43 0x389c5b04eb58dfa 0x118c058851696c3 0x45ae27d8ccaa2cf))))) (q (q (q (q (w 0x3f628b7c6c51d85 0x394c5074fd98442 0x393c7c68ee69ca7 0x1e242ed87ca9dcf) (w 0x45c62f08b4e9f1b 0x89a86ed0ff21b9 0x2a9c1bb87c90e06 0x1ef28b9c7871496)) (q (w 0x45de2e691758dd6 0x18628bcc5e11dad 0x17428bdc59709a6 0x16e480c517d9896) (w 0x1b5c14782c2a033 0x4606817917ca2ff 0x460e27884f30241 0x12fe6be84bf1fc9))) (q (q (w 0x1f348408af70e61 0x3aa426987870eaa 0x1cc637e867d194e 0x9a200ec01d0209) (w 0x41410b8af7802e 0x238c525886106ee 0x169c1704ea991be 0x3fce7938ff2a103)) (q (w 0x45e63e491790f95 0x1ef28c2c7970f75 0xb6c33451878dca 0x462e72989b2a313) (w 0x1d228c6c34f06d1 0xc1471e518f899a 0x36e46d58011095e 0x56428c84370862)))) (q (q (q (w 0x21844398a3b11c6 0x42428c8c0ad10be 0x1bd43a650918b72 0x28c6c251938f92) (w 0x26b44158105232b 0xbe436c91930372 0x1d328cbc1b9086a 0xc1417c89db0dc2)) (q (w 0x1e2c3e486f5099a 0x29c65080dea333 0x231c0828103015e 0xa48cc89ad1056) (w 0xbfc41288570bba 0xf540dc84350622 0x184c30c83b911aa 0x29c409d87a521fe))) (q (q (w 0x10d418882ff060a 0x20c25b51998372 0x1df43cb91971fce 0xa43d286d9226a) (w 0x1e1c67a44b79ca6 0x466e6b38f64a32f 0x465c3e589ad1056 0x19428cece5311ae)) (q (w 0x143c5008dc10d1a 0x253c7b280af014e 0x358c4d689a51056 0xf52287c5970372) (w 0x1e948ce87cb0f16 0x1a5c4788d18a33b 0x44dc346845b0d26 0x465c3e48a010c1a)))))) (q (q (q (q (q (w 0x17842ee860b1082 0x4ec25b850f233a 0xc4417f830514e2 0x165c2c481b9086a) (w 0x302a25bd18b2332 0x394c8cd450f860a 0x12dc47188610c17 0x1a3489144b7a316)) (q (w 0x252c415860a8c1b 0x241a25bd18b096e 0x1e241ea860b91ae 0x153c3e4878b0f0e) (w 0x12dc4ea43d5a1fe 0x1a4479f84a2896f 0x27ac67187972122 0xf5446bc3bf05fa))) (q (q (w 0x4ec3d28a71086a 0x27dc30c84cf0bae 0xf560dc86130bba 0x2c7c5009195175d) (w 0x448e3ab8a36975f 0x1ddc5688a211401 0x448c89b8a051472 0xd448488f3f0946)) (q (w 0x17744fb85d70f2e 0x3a743af8dfe9443 0x2804670845b0a22 0x27ac3c583bf1472) (w 0x28ec5d789db1442 0x237c47088e31192 0x18647d684cf07aa 0x4ec6b190ff0c26)))) (q (q (q (w 0x462c0dc84b7048a 0x133c22b885087ab 0xd448918ad71442 0xaac7d583bf13d6) (w 0x10d45d789db0552 0x25144748a3b14e2 0x6e41ea894b1282 0x235c4ed42a9a316)) (q (w 0x17744fb85d7175e 0x29c421a86130c32 0x26ac4748a3b128e 0x6e415489ad134a) (w 0x3ce459642a9a316 0x209c7f842aba24a 0x1aa41a8865312aa 0x1d5c3c587bd13d6))) (q (q (w 0x28e4500877d0eaa 0x2a7c1a08f6c87ab 0x142c6e0816f10fe 0x3fc00f80a3014e) (w 0x3242c488610206 0x1e5c8488e0082df 0x29c41df89eb11af 0x443c4c5816f11c6)) (q (w 0x1f2c59885d713ee 0x6e422d856507aa 0x28e4500858b0b2e 0x4120b7c9db0b12) (w 0x17c13c82771b02 0xf5615e82b5006a 0xaac8c58e5302dd 0x5be25b82a90b12))))) (q (q (q (q (w 0x39040518d3304d1 0x3d5409683bb06d2 0x1e5c1a887bd0d9e 0x10d41df82f913d6) (w 0x26b4474882b14e2 0x162415589db02de 0x12dc8c581b90552 0x32c4844898282df)) (q (w 0x10413982b68553 0x1aa405788351032 0x33843dc8513120e 0x45e43be87570f0e) (w 0x43fc30c84dd224e 0x229c46f8aa7061a 0x45ec6b188e11476 0x9ce0dc88e7128e))) (q (q (w 0x1aa48bc83bf07a9 0x46143df877d13d6 0x45ec13985890f76 0x229c43089471ac6) (w 0x238447188e7154e 0x4ec0dc843511be 0x281c15489db061a 0x5be8c5816f100a)) (q (w 0xbe417f8ea72325 0x2794724891084e7 0x1f241c887592246 0x27542a790dd06c6) (w 0x10d44ed86e104e6 0x358c69389eb06a2 0x1864266903d21fe 0x186426781b90b36)))) (q (q (q (w 0x9ce4e181b90b36 0x178416980291165 0x1945fc8ad70f92 0x25044158a3b020a) (w 0x6e421a82731296 0x270c2cd918b015a 0x1862032c72702de 0x251c28c8105090e)) (q (w 0x239c51d886104e7 0x1941eac8e111c6 0x166c8c580ad0372 0x9ca032c16f1386) (w 0x26944d5882b1476 0x2b40dc8065135a 0x5bc4e1859b2316 0x10840cb883680cb))) (q (q (w 0x28141dd8777050e 0x312c2bd857713ee 0x174474387310aea 0x2b9481783911402) (w 0x27543cb835106c6 0x3ab4189831713d6 0x2b40dc84351a4e 0x3b5a139ccb11386)) (q (w 0x18648bd87c900d2 0x2fe40828d6321fe 0x239c51d8861128e 0x394c13988e111c6) (w 0x166c8c580ad0372 0x20144ed816f1386 0x2f1a034c065140e 0x1a44d58273928e)))))))))) (q (q (q (q (q (q (w 0x462c0dc8065140e 0x1960b789c30b36 0x6e403283d51541 0x270c2cd918b015a) (w 0x29cc500406582de 0x2a8c4ea8d1500d3 0x17444e1902f100a 0x3e0c892857b1306)) (q (w 0x27ac4ed8c550f2e 0xf841f383d913ca 0xed20b7d18b00ca 0x29a40a943d586a2) (w 0x2225bc3cb086e 0x201479f84a3052a 0x270c6068e43025a 0x4640dc8a35096e))) (q (q (w 0xc143cb83b51f06 0x27ac1a78aa313aa 0xf841f383d913ca 0x5be0b7918b00ca) (w 0x3fba2a7c00b1d61 0x3e0c60687bd025a 0x27ac4e1834f0f2e 0x5bc2c4859b13ca)) (q (w 0x1941f083e707b2 0x5be55189d480cb 0x389c440473193ca 0x4142438518906f) (w 0x23844718a3b10c2 0x28ec5fc49458c32 0x178487f8ad71282 0x28e622b8ed69443)))) (q (q (q (w 0xc5c26e8bcd0869 0x2cc618e8cd494d3 0xec24dbc9b7138a 0x25406349c584e2) (w 0x251c0dc8944975f 0x2f36550894591ce 0x2f32658c4d715cd 0x2f125e6c59b015a)) (q (w 0x166c05683e1128a 0x24be4978bf89a67 0x27ea6b1c9970bcd 0x3f1c21a406580ca) (w 0x38062e691869b03 0x243e2f3890f1119 0x298c2ed8da322f1 0x238456b8a69154e))) (q (q (w 0x3a143bf859911be 0x27540dc8313141a 0x147e18e851e9c93 0xf0c4f54e8793b6) (w 0x270c5388e87141a 0x1bd4354918e9d0f 0x16643e487a90c32 0x251c5068a070efe)) (q (w 0x23844738aa714c6 0x39240dc8e8711be 0x166c1708a0c9c93 0x299a724c1b91c92) (w 0x2834743c77f079a 0x200c4d98e491d3b 0x1ea2401ce5300ca 0x2112724c45b2252))))) (q (q (q (q (w 0x27944f5831d069e 0xf841f389c313b6 0x2c3442f8dfc908b 0x21140568a0d079e) (w 0x2ae4626484593aa 0xc145068599079a 0x26cc42289d50372 0x200e72980651006)) (q (w 0x276c4f5851f1385 0xb8455cc3c3108b 0x28343bf859914ce 0x26ca756c9b30372) (w 0x217a74ecead1d3a 0x40dc4f24ead90e6 0x3ce61f083e713d6 0x394c03288031d3a))) (q (q (w 0x200e5cf8c6480cb 0x319628180e70aa1 0x2d3a00ec0af0039 0xa5c6388a97952e) (w 0xb4c78142978bba 0xf8482d4e9d859e 0x109428480649e07 0x1f048c540658f82)) (q (w 0x25147424fab884a 0x2cc44e14fc784a2 0x3fbe4f58b3193b6 0x40a81ec4252315) (w 0x36ec67082511ffe 0x23a441589151b56 0x3fa4626899f1332 0xe444ea81b90b32)))) (q (q (q (w 0xfac1f483e713ca 0x9147f78d5a9fd3 0x26e27f7c3e1084a 0x26dc1c889d90a3e) (w 0x277228fc35106d2 0x3fbc28f89c90722 0xf341e783e707c2 0x10943e08e531fd2)) (q (w 0x147e7d58caf00ca 0xda24dbccd51385 0x2ae24e4c3511662 0x147c5998a671d0e) (w 0x2228fc77f1f56 0x2543cb89d998c6 0x27761a883691f06 0x28044e1815f2269))) (q (q (w 0x276c182820b096e 0x1e5c0dc842513ba 0xda40518f830232 0x82c50049dd86a2) (w 0x16242cd91351662 0x28343cb836913ba 0xf64212903d06a2 0x27763e080650a3e)) (q (w 0x27744ea839113c9 0xf844f58f0307ce 0x280c14682c893bb 0x5960b285b91306) (w 0x1462743c1b9178d 0x2a9c51d87c91472 0x176c743893f1282 0x28e60dc8a6915ae)))))) (q (q (q (w 0x29a65fc8ab11d0d 0x276c503845b00d1 0xa941898a3b0a32 0x4145388e8510be) (w 0x1a60dc8fc7128a 0x29c474282a51661 0x31f405180690b36 0x9146ad80a30372)) (q (w 0x3eac21287c11ca6 0x281a558c06513ba 0xa9418989db21ee 0x31f45388e8505f2) (w 0x2ac47f381e502c6 0x356c05180690b12 0x394c50681b9048a 0x19428f89dd1f56))) (q (q (w 0x1a63e084250a12 0x25402a84211f05 0x31c263804b050e 0x79655182cb0586) (w 0x1b845038a691471 0x276c3cb912503ca 0x142450689eb13aa 0x1a46998bcd0276)) (q (w 0x10943e08e530a3e 0x2774051859b1442 0x10d2210cfab0372 0x166c21082f9128a) (w 0x28c7d581b913ba 0x843 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66498742336053757865033852),(2,222653386473476),(10,130868728892618215167950853),(14,10330559509787811454981),(16,9371954901325375021183),(21,828759099802067089),(23,7969822194543208087700),(28,38386604771975919095193620),(30,1153060609002799277),(41,222654191878160),(50,8264713355506573910052),(52,8264713355506573910057),(56,126940162754778232313184264),(63,941353489002733713),(72,130869245464505973024653331),(75,2576118579079145463128063090114576),(76,117658147291287),(77,963870387829194903),(78,1126035158719455379),(80,76775054655256758290907283),(84,65304613050379671332276131156623269904),(91,990910679572750483),(96,1139545959749345443),(112,8855504637150434468012),(118,14020097521898995810349),(126,14056563113100126093320),(132,10805747849),(133,75565907348601459046580370),(137,65289927187904619238072468),(149,2892073),(153,120409074008211),(178,9335047891933377831061),(183,1499176),(186,1585320401322631191),(195,130869688240410236721250326),(201,4081209255544959198126491360103425651671154729),(222,53171067103669531147632920806438436888),(223,29016581061176261829951504),(224,95668317429913),(226,123706736386205),(242,23204159858158976547406630271162896056290825666709),(243,128658230165717),(244,4685981958109330333737),(246,108202698242201285109784611),(253,124825206662251983023669283),(264,1623493642814782324740),(266,3689546993468761587716),(280,9408668240540568248489),(293,102815948316818),(297,10330613552982870097937),(305,6826097045324394995875),(306,869289847181066376),(309,101166412513432),(310,8892159402078050238600),(313,1932106369059225632),(318,119686976898087566174306320),(329,1058452027854962863),(331,38386973832974676936548377),(340,140754468315293),(341,5152358509833448454125613187670173),(351,1581239),(368,38388006873149807691825181),(372,1144046262788374705),(374,5152341163862155053838421231714467),(397,122105640140007374858846224),(398,102815948365981),(400,132503030833310),(401,106114751733918),(402,132503030800542),(403,132504104607902),(410,9445602261633785397393),(422,14646976032994008252434),(429,12101532543345400250376),(447,11437553315291882373142),(448,864791195960017048),(450,38388006913682204338290733),(453,274854729019146898384798203934),(473,104466155389082),(476,220455168622608),(490,137451705688234),(491,140202431144114),(503,1783460091014864912),(511,201763470950416),(527,7707630123940271789831983196258320),(528,67705343600163683924713501),(537,279803768724115274511912665120),(546,10920981424784978247705),(558,15384967388183855865861),(572,871613154393576503571420692549),(589,192971404951628),(595,1253404),(597,1531270608053706772),(602,126941195970631135958433804),(603,227800614044168818959008874516),(604,9445818464106203160752),(607,9445872513900143747284),(609,15302434957),(612,15369609357),(636,14757800630218742456338),(642,137455464046739),(647,10920927390935567114248),(655,8264713370900542169153),(679,22971287808256118655918089),(682,1860020734655873046),(697,124826092304153396034289690),(703,1108008118578200754),(711,12987079838376621506589),(725,2535571103425283910380594437718044),(746,9298154428528259072029),(769,139653010940059),(773,174279707279436),(774,15385039471619369934884),(799,3800475185030400983044),(821,1212474),(846,124826092376219787239112746),(853,56494482003045594499124634995273179140),(874,129207985799341),(893,2292187135104995111894308496736260),(904,77380144848958513820860591),(912,309517654397525855717827125280),(919,37729114516797033844981572309339494935841638531102),(920,442408),(944,1927607717301207090),(979,102763306844201001368977469),(993,314474553079768606944965091369),(1010,1153061708313116862),(1011,140200551833744),(1025,9076766462650938220713),(1028,14130669882906021011494),(1029,49183545452349637686311109377847992348),(1030,216056316706820),(1031,27202085455049552476389380),(1032,218255339962372),(1033,220454363217924),(1034,220459195646028),(1035,126033025614159698469126149),(1036,224852409729028),(1037,32039854976019804249743394),(1038,129659803073003585993244677),(1039,234973840362461255965449623938842395960839134672732176),(1040,1544788004811014176),(1041,3481897),(1042,217706389553168),(1043,3514709),(1044,213858098855952),(1045,3547417),(1046,15237402452140222726169),(1048,3219725),(1050,3350797),(1051,973114564916973015492907368452),(1052,215507366297616),(1053,129660873038216801711955976),(1054,1396207697866973234),(1055,128451320029296518781566984),(1056,224853215133712),(1057,126033542186047456325828627),(1058,3892674588),(1059,127242468005662085500534803),(1060,124824616366432827151122451),(1061,124825059142337090847719446),(1062,128452426897000134244384806),(1063,14499402080404331839506),(1064,128452353245149422426816524),(1065,129661795582611912733114394),(1067,3252503),(1069,3350807),(1072,3449113),(1074,3121433),(1075,14020088513050473963580),(1076,3219739),(1077,1058443780578132131),(1079,155588009607244),(1081,3416349),(1082,2793757),(1083,3547421),(1084,130568490019389275818967082),(1085,1878068121400131634),(1086,14020088501504527933500),(1087,1896082519909613618),(1088,767541564736506847820750389252),(1089,3252517),(1090,38388006967749042118598741),(1092,3252519),(1093,21103786506321093292463018965465268249),(1095,3350823),(1098,3449129),(1099,1062962223612510365),(1101,3547433),(1102,3219755),(1105,3350827),(1107,3416365),(1109,309521885785355860172880551948),(1110,3547437),(1111,1945622115810689074),(1112,3481929),(1113,33851730937318615227285520),(1114,167677805084676),(1115,115463853326540416083222566),(1116,3481959),(1117,3481969),(1118,1265545583842967574),(1120,3449143),(1123,3547447),(1124,3383611),(1125,3416379),(1127,3547451),(1128,3219773),(1131,76473450421188901289287837),(1132,38083487868852574695440400),(1133,3350847),(1134,1139532766214004890),(1140,3547457),(1141,3187039),(1143,3252551),(1144,3763523139640452431888),(1147,3449161),(1148,3514697),(1149,3514711),(1151,213862125879372),(1152,33854018603831622046941230),(1153,217710416576588),(1154,532372554574101435022629511328),(1155,224307486343244),(1156,3219805),(1157,216061149134924),(1159,10884011401285705842718),(1161,10367507065323370291225),(1162,3449173),(1164,37782916742528135302717465),(1166,3383639),(1168,1148555359436816562),(1170,31132238197548901095252000),(1172,132507057733676),(1173,7748648056709222342685702887006263),(1174,120409073926299),(1175,56494705144215067146147937672832974868),(1176,121510733242538),(1180,990909029164671124),(1181,1130522268021588116),(1186,97019876106802190247731220),(1187,3514721),(1188,1035927981732987047),(1191,3416421),(1192,3449189),(1193,3121509),(1196,13245271212161739063344),(1198,3449191),(1199,314470926117855854012699901988),(1202,4605276767211846636697727248482646512569040900),(1203,135802438246554),(1206,15237560102869279588402),(1212,1013430326977323167),(1213,12953395363),(1214,279807093712985205292776423456),(1216,37783433309914493360767026),(1217,139103926198429),(1218,1603340847884836900),(1219,1067470223769706644),(1220,1532083),(1221,999917878962176150),(1222,8302025745498272915603),(1223,8191345281055680061597),(1224,12349284380),(1226,4612172460518827106333),(1227,192967377928208),(1232,3137857),(1233,9408924974859540627601),(1243,10872856604),(1247,1008895386972848156),(1250,94906986175694842240581658),(1251,2580791),(1252,12549718044),(1255,1396146123604959251),(1256,138554573095021),(1260,1126004372998037650),(1262,8264713355506573910079),(1278,1445725307763785788),(1279,130307497607341),(1281,139104127500461),(1284,1157565307067269232),(1288,11806997173350806593591),(1289,12986944727088997072925),(1290,12987016787980898795549),(1291,103374594995273491332653087),(1292,108203030288100962167349295),(1293,1396170314471628838),(1294,886458763938104537795170590758),(1295,886458763938104537795170590761),(1297,8523224525002375504008),(1298,7221379649562506696173300260044821),(1299,9445818464106471301265),(1300,1711436585125773371),(1301,1876077),(1302,9445602261634255102097),(1303,9445872513899808170197),(1304,3911115109376611991556),(1305,1153060609606820059),(1306,1458197),(1307,1531321736015552594),(1309,3416405),(1310,1445706063625732116),(1311,9076798003793328914582),(1312,3481957),(1313,3166831054731258442075770483596567635896172548),(1314,1697253593662491852804),(1315,47189459978138878384724701075998933008),(1316,1416249785052263784375203616258074558341652516),(1317,3383607),(1318,77380144857966263905427660),(1319,7707625168552931266524532009476126),(1320,3383655),(1321,81372249595965),(1322,33249445000048514215288873),(1323,1126035161202991287),(1324,828759099802132625),(1325,1153027620231053481),(1326,117110941827225),(1327,14295687321),(1328,77380144799411771899379857),(1329,3416445),(1330,3121473),(1331,309521885637894506920878243865),(1333,1715907196317302816),(1334,1153054011597389873),(1335,6491004971315137082132528229744672),(1336,11806353092076257116185),(1337,16175112365),(1338,517282373208643998530327267998798855946285),(1339,14020592917858610806844),(1340,9445818439365110898848),(1341,12987070831177568092189),(1342,11342684313),(1343,14295572633),(1344,14295646365),(1345,12550643865),(1346,1860053722890649650),(1347,14020088513048594579485),(1348,3121467),(1349,30527148017367840857464854),(1350,9076798002144061595846),(1351,38387453349228757064769584),(1352,108202919607636519910039593),(1353,1126035161471426738),(1354,3449175),(1355,1544804497485185075),(1356,3137847),(1357,96718234826097956214775833),(1358,12987079838376689066016),(1359,100065961246871),(1360,11806353092076256993309),(1361,1499305),(1362,3137895),(1363,3383679),(1364,115463853326514027334344751),(1365,14295695507),(1366,314473646385444452012183240752),(1367,3121521),(1369,37783433305411993916112928),(1370,2892097),(1371,1445708813008863264),(1372,562985691643215900),(1373,140754603188460),(1374,8302007727800892760212),(1375,15772459181),(1376,972894631593811989),(1377,609136322690525066581593317528),(1378,32040076422541273759055902),(1379,3911115109377417396240),(1380,34156250045221731679477790),(1381,14093884496543291498551),(1382,106390084321065884673318929),(1383,1507491),(1384,1139545961427255474),(1385,2548009),(1386,1335444),(1387,38387896215219308503482400),(1388,12416393256),(1389,101715093749800),(1390,2535558722512516134796365530431500),(1391,1532088),(1392,139104060407956),(1393,1130524467246309524),(1394,1153060609606852781),(1395,3726679198787797491737),(1396,2793773),(1397,12953264275),(1398,12349284499),(1399,3320801272524366372887),(1400,9408852906269715611798),(1401,1531271707766587412),(1402,1153060609606951085),(1403,96768366002185),(1404,4169419077552741654569),(1405,85770296107069),(1406,12819243169),(1407,106115691372688),(1408,2924885),(1409,106115691405456),(1410,792728653582794896),(1411,12986944727638283100185),(1412,117659959255191),(1413,7010605022307299836054),(1414,15385147560759206051860),(1415,1711436584052031547),(1416,14020088513049668321325),(1417,14020097521898190503981),(1418,117109935120537),(1419,1148557009375518910),(1420,1153061709319864540),(1421,1153060609606656197),(1422,97019691495217125602263052),(1423,16980418733),(1424,105014837387408),(1425,1062952328209211555),(1426,9076667381809868628118),(1427,1384601),(1428,38388007008281438160666684),(1429,140754468872412),(1430,16980598988),(1431,9224214307852434751632),(1432,102814336778268),(1433,4686035998006323953693),(1434,38388006945207401595723824),(1435,9445881521098324631742),(1436,9408979025751650787518),(1437,140200551866512),(1438,9224214310602019152016),(1439,94905178138069340432818202),(1440,1396148323769245737),(1441,137453383598263),(1442,1711436584052031539),(1443,6896628398844249301645466960306196),(1444,1396185707433091094),(1445,37783433354953238615048212),(1446,37782326356633139330547744),(1447,1720444882952634419),(1448,94905362591999278646181930),(1449,1540282755446382614),(1450,13134581738870691110980),(1451,76776013998561125484421298),(1452,1711437685778645052),(1453,111225344855152483302244369),(1454,111225344855152483302383633),(1455,25993897523213369436422148),(1456,7971754528192513280180649403219972),(1457,131403519107230),(1458,3121463),(1459,11806488200064943972400),(1460,1108018015256764614),(1461,1148557009375551696),(1462,1139531116543770772),(1463,8449599696438547857613),(1464,12953542809),(1465,121506639339669),(1466,2535603290470620526492733315293209),(1467,140754468872421),(1468,6288279868767143998676470635765785),(1469,57430876315712655801376914),(1470,89464311135655545251635236),(1471,940942028867007175288410308644),(1472,1715907196317302832),(1473,4612172442925231693872),(1474,4612194960923368546349),(1475,11437445230550093021225),(1476,140754468700204),(1477,76473228979177078721421468),(1478,61151141045592448820792015965963976752),(1479,7708197100478522779962659396091940),(1480,2629913),(1481,3514649),(1482,119859250946199),(1483,128655344099495),(1484,1062962223813861533),(1485,11806488200064876781609),(1486,89464347790447414392070149),(1487,9076653869361651851427),(1488,16980599013),(1489,9445818463005819019433),(1490,990878239079800859),(1491,1261030437799796756),(1492,102767143839039121334444052),(1493,10330613552983138574356),(1494,7932955736791659724953),(1495,954848893312630933),(1496,1531279404482338836),(1497,881516070503235676835785506836),(1498,12544240887016877957140),(1499,10330613566177009647636),(1500,13134590746619500208164),(1501,1062971021853065389),(1502,1603340847884836949),(1503,1531274456680013892),(1504,2924841),(1505,11806208975238779346969),(1506,11806208975238712238105),(1507,1585329197751697440),(1508,16980598910),(1509,257511175503540295367609548808),(1511,10330613577173199724569),(1512,105015307264163),(1513,12953469097),(1514,257511175429753319072771342344),(1515,140754468610253),(1516,74357461157846844609806505),(1517,13208440776058035019846),(1518,13208440776058035019863),(1519,14056905430107817787460),(1520,106114751766686),(1521,1612345298226176038),(1522,11437373172956055093273),(1523,9076761955202013356184),(1524,2535581007550171788191001263603741),(1525,309521886228293921512698118192),(1526,15532644956004581916740),(1527,4612068869479650795545),(1528,309521886043754412736338427924),(1529,9076766473646993752159),(1530,1531274456545517588),(1531,16624427273292065200537604),(1532,1531291499445788692),(1533,11843201542577665228825),(1534,215421214094099937019488895001),(1535,12544348973407935283220),(1536,4169428086951154196500),(1537,309517654655852345188011106340),(1538,4169401056554209484825),(1539,1728660),(1540,12101532540045724098568),(1541,10920927381589718278152),(1542,77380587633841937212391581),(1543,139104999932013),(1544,32644797613767974040444964),(1545,19647258394216945212899336),(1546,1532052),(1547,215421214167891416914088689689),(1548,12953395348),(1549,15385156583352428888093),(1550,1711436584387567645),(1551,8265132254051043573908),(1552,140203907670214),(1553,10330424393002091962376),(1554,10330568524683177787400),(1555,1720444885033271358),(1556,1540284404982276166),(1557,842270998464348323),(1558,842269898952695948),(1559,131403183644834),(1560,107598235323386772274356229),(1561,140203907670182),(1562,13577312604388730871856),(1563,1540278907021344790),(1564,15385147558010427047996),(1565,1531274456680013844),(1566,9076798002144061104275),(1567,107598235323379625314517013),(1568,15839567941),(1569,633902378027427675967910707373),(1570,9445881516150924902576),(1571,9445818464105129156753),(1572,463042169349179571497212215443),(1573,995415926924337330),(1574,1711437685778513980),(1575,38387305910397901178519568),(1576,1126035160867070115),(1577,9408924974309784903863),(1578,1058450378587562157),(1579,37783433282889047305846804),(1580,77078245480485829981429950),(1581,995408229403304106),(1582,9445881518899032973502),(1583,77076953929147253691629712),(1584,1067482317055287474),(1585,1126004372998037667),(1586,9076798002144061350035),(1587,9408965512754617630815),(1588,1085496714625130659),(1589,8707917164962293063837),(1590,89464348038150891455676424),(1591,12101532542245754421256),(1592,12617996332616766644249),(1593,114860497212360430753120276),(1594,108202919607636520111366185),(1595,13208440776058035019814),(1596,8855234388183685071007),(1597,1896037985259036692),(1599,1445673074249859080),(1600,1720444880603570199),(1601,1876180),(1602,140754468700379),(1603,13577312600539970150445),(1604,89464347821972611783745544),(1605,3023145),(1606,10957874945921974403120),(1607,111225344855152482161369129),(1608,38385571736276898901295112),(1609,16624242828369326241873924),(1610,111225861386506195044180016),(1611,146090526637718666236546646020),(1612,13208332683067693391913),(1613,1153060607928541310),(1614,108202698242202934377373737),(1615,12101573072442370629657),(1616,767561209928672056132652630020),(1617,34156139369251541724037128),(1618,38386531012023421044498457),(1619,14093884496544566927422),(1620,2150123602706401580692780295102491),(1621,144292352437236219133303799285317646917659),(1622,1507475),(1623,184),(1624,4169419077552741523481),(1625,2629947),(1626,8707854109071897624645),(1627,137455463973027),(1628,1531277205727518740),(1629,34155733455305280319725593),(1630,135255433273383),(1631,66498963696978244198965388),(1632,32038231518424479794610180),(1633,33549388792942766262992900),(1634,12101519022649772417032),(1635,13134590746069945851940),(1636,34156065550755547924774942),(1637,8377170021392622178192123668914226),(1638,1481701871268839432),(1639,179),(1640,33854018585786434057388048),(1641,13134590742770135441444),(1642,10872922261),(1643,1507485),(1644,1507349),(1645,314473646385228250089387319337),(1646,314470926228473253212270510084),(1647,2056340),(1648,1531274456545304595),(1649,4685950429615417335854),(1650,742796666782169733297973993489),(1651,15237393441090730926099),(1652,72237302682620305099563049),(1653,89464347758918368374235141),(1654,124825391170226766032961571),(1655,9445746397716004733009),(1656,38387564200831634429665328),(1657,15680808885093716000816),(1658,1837526928593756245),(1659,13134550210374361849892),(1660,4685968447862754517079),(1661,14093884491596093177915),(1662,14093884482798926389303),(1663,12544222866021097381913),(1664,37782916796561984982482973),(1665,28412966863725374375903252),(1666,34155733455305280453943321),(1667,1008892082800304153),(1668,963857191877664917),(1669,609131183648982553635815882901),(1670,1080995318115123374),(1671,49187115527853026433245666383111593992),(1672,107598382910851810972770345),(1673,11806479210458210877469),(1674,3726679198785180246041),(1675,15938455309578213556260),(1676,32644834507279763107266628),(1677,1783495275789672464),(1678,314470925933343356385992450080),(1679,135255433986159),(1680,9076653868811559428119),(1681,777463219122592087540249108499),(1682,14093884496544566927454),(1683,11806488200064876650521),(1684,13577312604388260708393),(1685,141304359002208),(1686,141304223744096),(1687,9445818439364708327584),(1688,139103993372892),(1690,90675745743992145096056844),(1691,1080969475564830879),(1692,14093884491596093202491),(1693,1212563),(1694,973128469445687188618243383332),(1695,973123633299601293490476187666),(1696,1720444884227678255),(1697,37783433323428041223274537),(1698,28713242729567838944813060),(1699,1720444884831445023),(1700,124826276785104381853261853),(1701,1531276106215890964),(1702,10330604558978157584404),(1703,1139548160047939757),(1704,11806208974139200757801),(1705,11806208974139200626713),(1706,866660789736636187310775582740),(1707,118789506040538483139428372),(1708,61150491679156509223933626419106881574),(1709,105564391800980),(1710,92369178492993),(1711,106115154460820),(1712,12953510036),(1713,29017724957496353558347792),(1714,68627399190107168683317722546214084632),(1715,105564391800853),(1716,11806353092076257107997),(1717,12987016787981905403921),(1718,11437553339481406758953),(1719,10847144912193109418021),(1720,10330469437794794242065),(1721,13134568226422339739683),(1722,1765480877145907216),(1723,10330361344806667583505),(1724,77380144799411771899748512),(1725,89464347776934416151093256),(1726,9445872513900143747292),(1727,14295441466),(1728,19647332181193240051105812),(1729,1396148323769114649),(1730,148),(1731,49186425787276915460566316993476747272),(1732,49187399129987718660769329979488223240),(1733,10994759392781251469346),(1734,10920940892388331905032),(1735,89464348029139843910148101),(1736,15237560097920202006563),(1737,3300891446511098657377077607645892431837339656),(1738,14610114065644726239257),(1739,89464347821974261319671843),(1740,8052849504587070771455789512204306),(1741,1153054008711504032),(1742,1261025489527668753),(1743,1396185707433091110),(1744,1212467),(1745,14020088513050473832525),(1746,427414925790639929054041973843213276119063),(1747,14093884496544566960190),(1748,10330613560679854186504),(1749,11806208974137992618001),(1750,1531274456948449348),(1751,141300197744788),(1752,14093884496544365240375),(1753,11437445230550361497641),(1754,126034354072502717410123781),(1755,130857387352227),(1756,11806488200064943906857),(1757,11806353092076122800153),(1758,96717644530287597777657881),(1759,9076798001593969074199),(1760,3726688208735562776580),(1761,9445881518900375281886),(1762,13134568228071808999492),(1763,10330325317109160247304),(1764,1711436583582261277),(1765,14056905430107817541668),(1766,15385134052159145861155),(1767,1860109250174361662),(1768,8117346603139205333137),(1769,13134563722822712401961),(1770,1876037),(1771,1715922041267961924),(1772,1711493760871776316),(1773,1715922041267847188),(1774,137455463973011),(1775,4685981958108927680553),(1776,127246231402704786892169284),(1777,3121481),(1778,309521886043808459780023418888),(1779,4685909891718796730393),(1780,7464206541237527728241128952430622),(1781,37783101264013717127012377),(1782,703177749821822150881258446868),(1783,31435465893740974772355080),(1784,12349530260),(1785,37783433354953238614933524),(1786,1286291),(1787,28412966877252667945926681),(1788,309521886228275893918706802729),(1789,562999986905186364),(1790,10330559522982555000857),(1791,3501383072076922298810711849723603158101622802),(1792,1139548160047816861),(1793,2535603290470878943056946704973884),(1794,107606942218116410311876649),(1795,107599010100150317097525289),(1796,9445818439364708245664),(1797,1115653860228999157785186401443844),(1798,4612068861783069401113),(1799,14093884496544365551703),(1800,1607853794636169276),(1801,309521885896220999688657412137),(1802,2892057),(1803,309521886228302930912586727472),(1804,314474553079809162984064254000),(1805,544759510605722338771168632977),(1806,37782916774043986845630496),(1807,77078097811945552831226054),(1808,14295720089),(1809,102814874484780),(1810,32644797613767974040477737),(1811,216057726263300),(1812,4169428086949006385193),(1813,26295833830209098598187012),(1814,1499315),(1815,129205166981283),(1816,3911101602428839280644),(1817,1720444884026376243),(1818,10330361346456203501573),(1819,8412706208291128754380),(1820,2941239),(1821,819743653069250706),(1822,3166831054731319291781066349023288816226664452),(1823,10330568524683647590420),(1824,128654404575399),(1825,1126004372997906579),(1826,32644723786275774760517652),(1827,9445881521099733590183),(1828,37783433354955438108090404),(1829,3023169),(1830,11806353092076257116191),(1831,11806353092076122857503),(1832,1715938534814793778),(1833,139653010686105),(1834,1507476),(1835,160951247718107398530203254788),(1836,633901773896604304574244364498),(1837,1026939476592181396),(1838,10920981434130827083801),(1839,2892105),(1840,279807093712985200343967465501),(1841,10957658747848140128288),(1842,2941271),(1843,255035295425001064963810598944),(1844,84628386433217747979804692),(1845,1126035161202991282),(1846,487303126885849985664835592086817492566020),(1847,38387564173810035390095380),(1848,92919873732657),(1849,37782068178780597851987990),(1850,13171484201777543544857),(1851,267426484283635825972804730948),(1852,32644797613773472068378665),(1853,1876053),(1854,2793783),(1855,16624574865259053319356424),(1856,140754468831467),(1857,137451705688218),(1860,12987016787981905428497),(1861,990910679573217433),(1862,111225344864159682825420845),(1863,13577312605487772336169),(1864,75565907425167600715538579),(1865,13208364209916567371863),(1866,767547911855336759653988171780),(1867,42540468498610614773886383721947652254),(1868,11474446824332170084374),(1869,77380624486822979907141840),(1870,38387896057571878182969366),(1871,103374594981762692249215001),(1872,1139531116745236628),(1873,124825649627337670324174870),(1874,314474553079773130338285092889),(1875,4686026979260921790480),(1876,6511089288745418182652524214034452),(1877,990910679707459780),(1878,2335001),(1879,1616849445528829960),(1880,22971287808256118655918084),(1881,4685896367176019271718),(1882,124826276857169123924820030),(1883,609131789255712101706524459157),(1884,1585329197751713824),(1885,16980418772),(1886,272378244514564324466885058585),(1887,1040435979809480854),(1888,11806479192865823391789),(1889,38388006945207401595723808),(1890,990910679573217437),(1891,14295695513),(1892,1153060609606901989),(1893,12101573075742046683144),(1894,14130701413602044723238),(1895,2576168111189339567418230960414761),(1896,12987070831177568067609),(1897,19647332235236435579551752),(1898,314474552489441271389002104857),(1899,38387564236874176417480720),(1900,1711436585461702716),(1901,38387305887873854989656080),(1902,1711436585126092892),(1903,940942028867007175288410570820),(1904,32040113316027771239383056),(1905,37782510945688660698775612),(1906,11806353092076122742801),(1907,6490633545776634918178734066819117),(1908,119697676230361337964535868),(1909,1711436583984922653),(1910,314473646385435442613838135344),(1911,14500536988059312504836),(1912,14646867932857311076356),(1913,309517049787042101860742971408),(1914,1769961385082691605),(1915,118787292336643255465852936),(1916,14130692406402655993924),(1917,1013428677710069917),(1918,999917878962176023),(1919,1540287703248707606),(1920,12618036865013412978713),(1922,2535571101913720717392102952157188),(1923,1540278906014556182),(1924,860287595661549730),(1925,2576168106353008928520021565685768),(1926,12987070831177568526368),(1927,106390084249006641368277017),(1928,12544736298369857265684),(1929,3837386685925653004313),(1930,562187348295793579882683085095202246246438),(1931,4990007617582793537179848369430674),(1932,1589788262325731336),(1933,16624242828372074685399044),(1934,3023129),(1935,314470321470415540719135735824),(1936,11745296521),(1937,1040434329870999715),(1938,14757962764753532796958),(1939,1711436585058664493),(1940,1261096408027660296),(1941,14020088505352483135548),(1942,126035128867282861846724668),(1943,1153054011731345489),(1944,9445881521099398504607),(1945,9408965510005838848215),(1946,14228693133),(1947,106114550341789),(1948,92917255905343),(1949,132504104542374),(1950,72844643613306031269232780),(1951,1139548160853123229),(1952,13208337187768711389231),(1953,9408852906269715611846),(1954,119696643086575925438324768),(1955,140754468831325),(1956,13134568226422340083780),(1957,881516070650823149021578166292),(1958,1711436585059000380),(1959,15385147566806989971476),(1960,777463219196379063835288641562),(1961,1139543212782469324),(1962,139104396091610),(1963,139104127590618),(1964,9335079445721561866444),(1965,126034354072502719222153236),(1966,4686035998007800373277),(1967,101166412513425),(1968,12349358233),(1969,9445881518899301408958),(1970,10330613566178083414036),(1971,463918594066292761),(1972,215421214094099937019488870425),(1973,38388006967746293205270566),(1974,12282380457),(1975,970660447901533819813868453904),(1976,37783433377474536360345636),(1977,9445602263284059660464),(1978,14295515285),(1979,990910679573217442),(1980,37782953708078273866743824),(1981,14093884491596093153335),(1982,14020097521898190544941),(1983,140754468946013),(1984,101167284011036),(1985,139100973129882),(1986,1531349777387282517),(1987,9445818447612454936752),(1988,14093884496543895527471),(1989,1661896990164615260),(1990,1720444883154198590),(1991,74357461130824696754151574),(1992,1616840100485316630),(1993,37783101313559910164963353),(1994,37782916823603376439337020),(1995,75566165760667020611002522),(1996,75566940505900969258008722),(1997,309521886043731894736724926489),(1998,36875853451942889156657174),(1999,1507481),(2000,3911164656671443402770),(2001,12101532540045589880840),(2002,1711493761006018620),(2003,1878126947218726972),(2004,8117409651884117090444),(2005,123153825669144),(2006,1585320401322909713),(2007,999917328065290387),(2008,828762948092846232),(2009,1022575348745992497062811754541),(2010,1878069771338743868),(2011,1108016365720379555),(2012,12544240887016877957145),(2013,609131183870347988869542273176),(2014,13245334264205453803579),(2015,9076667381809868628134),(2016,1035949974515802274),(2017,14160674900),(2018,12581071305526047293465),(2020,37783101263999972292141081),(2021,13171538285659498971196),(2022,1153060609606901933),(2023,16175161573),(2024,9224430485583491866778),(2025,3837359654980026548241),(2026,1400686560898859058),(2027,302086991478316143573624832025),(2028,89464680079549716725309476),(2029,126455314186407),(2030,8117409654633701548180),(2031,94905288805022433112514586),(2032,108312365498509),(2033,1139543211641413805),(2034,139104396026052),(2035,66498742336049359281422377),(2037,106114818744473),(2038,135802639327385),(2040,1531321735545765956),(2041,63140865323836139482021928706895093790),(2042,124826276812127627341389865),(2043,17114816570),(2044,77380661402821417538936887),(2045,10957874945921773117476),(2046,309521885859327511541238308905),(2047,25993897577256564964868112),(2048,10256777044239291965461),(2049,14295720093),(2050,12349366420),(2051,1153060609606951147),(2052,986392784549593245),(2053,8707858595077191606421),(2054,309521885896220996391800373293),(2055,10330361346455935041553),(2056,10330613552982870114321),(2057,1720444884831944751),(2058,120960574849172),(2059,12544348973407935168532),(2060,9335038892430503157900),(2061,107606942218118060183298068),(2062,129205166956698),(2063,62870636630567371377090700),(2064,9076834034239615418518),(2065,1130529965207117974),(2066,1153054011731583152),(2067,8707786537483153784989),(2068,1139536614571860141),(2069,12550865044),(2070,141295700803680),(2071,140754468946125),(2072,107599010140684363212816420),(2073,866587045224723671739441291287),(2074,12953542825),(2075,12550856873),(2076,96716463925156081215733777),(2077,102815143010459),(2079,107599010140682712871411717),(2080,117110941868189),(2081,14499604742936513888260),(2082,12282175516),(2083,11437445230550092947478),(2084,9445746397716005126177),(2085,11806353092076055748637),(2086,12282380441),(2087,1499289),(2088,309521885896220999688992956457),(2089,1540314091997552710),(2090,819750801170038951),(2091,124825317342716425280978979),(2092,37783433377473436244942930),(2094,314474553079809160782423752749),(2095,139104060407995),(2096,139104999022685),(2097,141300197744827),(2098,96718677764131256136867865),(2099,14020088513050473627693),(2100,32039965719553882877837328),(2101,6287683165649424736570880326500356),(2102,1126002722790989887),(2103,12953264276),(2104,12953297049),(2105,792728653582663789),(2106,14020088508100255383581),(2107,11806425149670295044137),(2108,107598382910851810973098061),(2109,11437229051169701388310),(2110,14020088508101262155836),(2111,11806425167262682415121),(2112,38388006841624610300231709),(2113,990894730681122860),(2114,14647102133782165250066),(2115,121504357056540),(2117,140754468741293),(2118,107598567396306946577735716),(2119,125908310073485),(2120,9335052420825262547101),(2121,1085496718316232877),(2122,12581233460404688822340),(2123,139103926198485),(2124,1139541013222318291),(2125,140754468741164),(2126,138004414431419),(2127,74357387474467635791880370),(2128,97867944738962),(2129,990910679572709445),(2130,56220954281838906400981132),(2131,32039854976018154646650896),(2132,96718234970215894344900633),(2133,1261089811427696662),(2134,10330460425648139870216),(2135,9076834034239682568402),(2136,1148550412170936464),(2137,633902378359595188226929123472),(2138,128657156366540),(2139,9408979025752724644060),(2140,1148553159004086455),(2141,9408965510005369086167),(2142,1153060609606893781),(2143,125908377247917),(2144,1053968221517553861),(2145,9224371956933029716122),(2146,1148555909394112725),(2147,9408947465916823945366),(2148,1148557009979580636),(2149,1085497818029531354),(2150,139103993372868),(2151,38084668482993489803853840),(2152,9408947492308324499622),(2153,9408979023553500029150),(2154,77380661402828025347276990),(2155,38388006873160804150575164),(2156,1062978170289602773),(2157,117108257234972),(2159,13577312605487772475433),(2160,1589806406616612896),(2161,71027970998599562123657232),(2162,1153061705090981983),(2163,1108012515215204515),(2164,140203907670230),(2165,1053966022695665877),(2166,9445818464107209826449),(2167,1153054011731837073),(2168,2190757759251544686369216355926036),(2169,89070979195029),(2170,201762665545732),(2172,11806425149670160785455),(2173,102258943975479),(2174,139103926198300),(2176,77380587633869978181869792),(2177,9445881518900173824215),(2178,132507057823962),(2179,106114550341785),(2180,1148522371134759059),(2181,9408947493956786774206),(2182,10256772556582583205911),(2184,4685909891719199416349),(2185,7748194942241286634894017040171084),(2186,140754468831419),(2187,84023517550923424750305303),(2188,10872889493),(2189,8523224525002509705369),(2190,980545229865356099294224171024),(2191,11342651420),(2192,945824577578190835308162170896),(2194,76776124724053316537417901),(2195,7748194939520391748891875901423632),(2197,1783461189653897245),(2198,119695462630048353239769117),(2199,619044377066954497796020174998),(2200,9335038892430503157908),(2201,619044375591201458901015093398),(2202,76776124724056065585152192),(2204,5152358504695366128807997156466836),(2205,9335115471769868869780),(2206,12618144956902162448406),(2207,13134644787066249257001),(2208,58488181990143066072897818179527745552),(2209,963886882651070610),(2210,12617996332616565383199),(2211,97867676278827),(2212,38387564200831634429665321),(2213,1873554624288948232),(2214,2023572),(2215,9335183030712350187668),(2216,314470925933356867184874709021),(2217,9335106469518751998149),(2218,130857387474983),(2219,127006881472551),(2220,6287762397439233058668863975194628),(2221,139104731414715),(2222,11806479192865823367209),(2223,15435898921),(2224,7707630123940714574756642300346384),(2225,628950012964681517980135719060),(2226,8412706208291262996684),(2227,102762089251004095878373381),(2228,16175112236),(2229,8377170021392732858656565926223922),(2230,11806208975237504278545),(2231,314474552636884616840235819040),(2232,14093884482797248602143),(2233,68627358625288866561568951744019628066),(2234,1139548159443837101),(2235,1139548158436941981),(2237,12987016787981436035104),(2238,554663938573722397459699089564),(2239,1139539910891798701),(2240,42540427933784759448543389433671860380),(2241,10404346509172259651611),(2242,140754468700347),(2244,108202919607636519910105135),(2246,1499284),(2248,46691709445771493098413813846681821209),(2250,21)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b84196900b0555 0x10d2154c2a9100a 0xa960dc8a71054a 0x235c155c34313d5) (w 0x1be43828a0722e6 0x1e1c3e587c90bae 0x203440888871206 0x3fc08280cd001a)) (q (w 0x21842c4858b0b2e 0x237c4718945154e 0x27dc15489db054a 0x2b3c1c889e5052e) (w 0x27544e18cd503d6 0x3eac0348a0d0372 0x1094032851f13ba 0x361421080a30f82))) (q (q (w 0x29c0658d8080cb 0x1a642b7881e80d3 0x23246d28b488197 0x1f2214bc8df1496) (w 0x292c5538d9f197a 0xaa60da8838854b 0x27ea210d03713c1 0x35cc14144c780ca)) (q (w 0x13cc091451f9ba6 0x1de45ec458b8ae2 0x82c35d895e8b2f 0x30dc732866c928b) (w 0x16443d6495f88e2 0x1e9e3d38bbc93bb 0x2a1a4f0c5a31215 0xf340764a21879e)))) (q (q (q (w 0x25445de8a0081db 0x40e251cc7ab1332 0x1a1c4ea4a69835e 0x2ac62f189f6950f) (w 0x2f360518c4115e5 0x116c35b8e112061 0x169c6eb8a2097b3 0x1b141058dca986f)) (q (w 0x2b7c1764c419efa 0x1de41a791190472 0x1f042128a0506ce 0x160c1dd42ed869e) (w 0x31f63cb915b0216 0x3a6a65ec5a3189d 0x3f94235849f09c2 0x280450387f70db2))) (q (q (w 0x34ce502867f0d06 0x1b144cc89511779 0x13bc61b4dd79efa 0x38467a48516986f) (w 0x5fc26d84d11dad 0x3d443e5873b023e 0x23944648aa71176 0x39963c58aad11be)) (q (w 0x16c42518f551d01 0x1442742cb2b0b82 0x17043db4e87829a 0x3c0e7aa84a31d37) (w 0x200a5ecc68917b1 0x375428c48038ef6 0x28842d38999122a 0x9ac1168cd51386))))) (q (q (q (q (w 0xd3c1b380a301e6 0x7c00a8d16845b 0x288200ac03b041e 0xf3c54d8d1794ca) (w 0x3d261e6905c9bab 0x41424a2c6851289 0x6ac8404fab8c72 0x6d40128c129f8f)) (q (w 0x219643280fe9fd3 0x411c64e85371ac9 0x10c40bc81bc993b 0x1e7c25141799b72) (w 0x6f62d985c31d22 0x1c0c2d185911589 0x1f243d680d501a2 0x2a9c7fa8a63208e))) (q (q (w 0x1dfc46f88e11496 0x411c07a8c56958b 0x13c43d689931496 0x40cc8234d658b22) (w 0x287a748ca4b1fea 0x26a446388b90d0e 0x2b1c34987c9135a 0x264c5ac87ad0b46)) (q (w 0x210449e8d651d22 0x36e42188dab0346 0x1dfc2638609158a 0x68c7794ac587ce) (w 0x10c43d68ed9062e 0x368c1f38b6721f2 0xa412f4d658efe 0x4a40de816a9d23)))) (q (q (q (w 0xa404b825e837b 0xfa41f3868b1ae6 0x36ac4cc89511136 0x1dfc3d5899f11d2) (w 0x397204bc6b70626 0x68c4784fef9ff6 0x309c21a848f189e 0x266455388e911ee)) (q (w 0x1a27fdc993133e 0x240c56388110346 0x136c7fd87a90b22 0x3fbc651820509a2) (w 0x1c0437c802908b6 0x1dfc189868b155a 0x6d441b883880d3 0x226c21a8d8f0346))) (q (q (w 0x264c4cf8a4b11d2 0x97c029888d0456 0x35cc0d181b50052 0x23a444d8951086a) (w 0x1a2c189899f1332 0x253c81f80689947 0x16443d4406991c2 0x68c0da8ca322c2)) (q (w 0x328e55684350e02 0x3fee4cf889b1d21 0x402e1d481f3044d 0x25446cf82470ca9) (w 0x2e0c4c989991496 0x2402123c77f0f56 0xeac3e48c270ade 0x292c4648aa71682)))))) (q (q (q (q (q (w 0x309a819c3430efe 0x267c55388e902f2 0x46446fe50399326 0x194a81ec1ab0b4e) (w 0x119c10687090d2e 0x20e441b87c912e2 0x292c55389511082 0x26640d181b505fe)) (q (w 0x1eac7618b351326 0x1bea329c3e70efe 0x1cec10684db09a2 0x1aec40d48379772) (w 0x15bc04688370d72 0x1f243e582191902 0x2d045a483a90756 0x253c45d8c951b3e))) (q (q (w 0x239452588c9154e 0xc4c21788df11c2 0x343a40dc3430f16 0x224a41bc861112a) (w 0x1a2c22d8e5d1eb6 0x36266c68d889a1f 0x28826cac1a31b29 0x39760d580ad10ca)) (q (w 0x124c6268f4d20d1 0x264c6d58d531b72 0x3d6e01488df11e6 0x23d451d894f0f4d) (w 0x116c2778471091e 0x41468198f5a8f4f 0x363441c8e2b1ded 0x23a4415889b1b56)))) (q (q (q (w 0x416e3548b589def 0x97282ec2dd1201 0x20e442781ef03ea 0x23a444d8dab1b72) (w 0x123c29b8c2683df 0x362a0fac8fd135a 0x203c44f83ad05b2 0x313c29e43ad9022)) (q (w 0x213e54c8b48901f 0x3e2403586931979 0x2d646268c270f92 0x298c4d3842f0862) (w 0x249c48f8a9511d2 0x1a4e1f3877f1e02 0x227e1be8345044d 0x2094525888917ca))) (q (q (w 0x3a741858993152b 0xf9c3bf83851efa 0x237c0bc4a9981aa 0x362e0da88b2997b) (w 0x399422e86c11461 0x1f2437c88e10d1e 0x117646f8aa70f16 0x2f72732c5b10945)) (q (w 0x842780cca7154a 0x3d2c00f863d014e 0x116c5dc84930c9a 0xaa60d182a88423) (w 0x12343ae855511e5 0xde22aac45b1a32 0x242c0688887113e 0x89a44fc6f91dae))))) (q (q (q (q (w 0x18f450d890b110e 0x3702443c64d1b8a 0x3d2c32680a7015e 0x1d22834c45b0d12) (w 0x68c76150898d52 0x362a54cc6c51532 0x1dfc5b384311d3a 0x168c82e4d8b87ce)) (q (w 0x30e41be87c91e9a 0x23845258aa714c6 0xf9c3bf8d8b11be 0x28ec7bf8c3a9b17) (w 0x2b46c04e9d90be 0x213c69c505d8356 0x437682789b2909f 0x43de2d186c30f51))) (q (q (w 0x43744ea81e913c9 0xf0c8a450ff940e 0x36ac7798c4ca21f 0x3d2488788449de7) (w 0x1bf43bf86851baa 0x43fc5068a0713aa 0x33be2c48cee9e93 0x1de41c9911b070d)) (q (w 0xf9c4f589e506a2 0xde287fc3d907c2 0x2fc6d089e51b4a 0x270c42290450b22) (w 0x3b46d18b59189a 0x292c4648a631442 0x1dfc21788df11c2 0x443e1e788449b43)))) (q (q (q (w 0x368488dc3cd0786 0xc4c4d98a0521fe 0x294a6d0c9d51e92 0x27ac1e690ff9662) (w 0x1dfc6ea83e1012e 0x25c0348ca2812f 0x1dfc50089d10d16 0x363411540698626)) (q (w 0x267c44d8ffb0052 0x36ac68d88890d1e 0xf34076899f11d2 0xf841f383e9108a) (w 0x25e3bf8dd50626 0x8ae8ae8ab9085d 0x11543bc82391719 0x1ca4567865f073a))) (q (q (w 0x2d6466a86a90e56 0x3b442283c31ab6 0x298c47b88bb0f92 0x238447188e5154e) (w 0x270c04b822b11be 0xc4c0798425140a 0x40a04bc77f1baa 0x25c03447299a42)) (q (w 0x1a64ea8da11e92 0x281a04bc1790f95 0x24ba034ca0d00d2 0x5e63c387890eae) (w 0x1a2395caa313c9 0xe6c176492f9e72 0xe6c7918f6085db 0x89c0fb89809573))))))) (q (q (q (q (q (q (w 0x2d246cf8343221a 0xbb44f28ab913d6 0x276c41288571112 0x1c041868a051366) (w 0x23a465387c9085e 0x6bc0d08a4b154e 0x28841708993133e 0x1dfc12283cf0b4e)) (q (w 0xbb688f89b285c3 0xf341868b8101d9 0x24bc17082ec81db 0x2cc41b542e180d2) (w 0x329c31c8ef885db 0x2e067e389c89573 0x2e3649780ed05c2 0x1f246a080cd0195))) (q (q (w 0x2d241d58b51184e 0x1dfc52588c9154e 0x264c6b240cb8686 0x7cc5a84ca391be) (w 0x292c46480cb1b3e 0x222c0d181b51946 0xf0c55189e50686 0x1a41228b8d13d6)) (q (w 0xb844978fc701da 0x6d418b843480d3 0x35346a58ac68197 0x24be81b89e285c3) (w 0x2834034c069140d 0x6ac05680fe971b 0x34861ab904c9947 0xc5c6b2c1af086d)))) (q (q (q (w 0x27ac69089e49b43 0x34861f383e11366 0x3be62d2803f02ad 0x281279cc0e900b5) (w 0x1ae483c4f498ef2 0x3d863e591210eaa 0x4152826c68f13a9 0xd4c54042eb85d6)) (q (w 0x41e63bc90e6a0ab 0x431a868c77121a1 0x1dcc88150c78eea 0x440e3b9910aa1cf) (w 0x40a2632c77b18c9 0x1dd485c50298b72 0x43263c890c8a173 0x2b0a7b4c3c11ed1))) (q (q (w 0x1a0463a4ac386b2 0x3a163fb8e8498eb 0x42ca767c6851d9d 0xd6489950b38eea) (w 0x153e02f854ea217 0x2e2a759c3f11d65 0xfdc66d4b8b893e 0x30363cb8c0c99b7)) (q (w 0x1e9a63ec35118f9 0x163477147a78cfe 0x5622f80149dc7 0x3fca0bcc77f02f1) (w 0x1fe45bb510d879a 0x2b0e3bc8ac296ef 0x251252bc77b14ad 0x2ac00a511f8612))))) (q (q (q (q (w 0x443617e910c802b 0x2754891cb271365 0x348421783132253 0x8343ae9158a267) (w 0x245c5208d3d0c9a 0x118435c84ef0a2e 0x24f441c91270bce 0xa2c88c51379082)) (q (w 0x30f40858c152293 0x178c4fb855d0eee 0x18242eb91370ace 0x1ae48784c3d86a2) (w 0x44843aa875708c2 0x42a61ecc3d0f96 0x2d488c85b10516 0xd443cb83691a9e))) (q (q (w 0x11842778516a1e3 0x352c89391378bce 0x22fc51d894f1ec2 0x34844208c3d127a) (w 0x7a450287970c12 0x1a2c0d090dd13ca 0x4ec4d990f11402 0x3d862638727171a)) (q (w 0x208c45d8d590a2d 0xddc45f88c31476 0x1c043e487590eae 0x27946908f61043a) (w 0x2804345831321ba 0x2e3409d89b321e2 0x2b1a6acc4c70e4e 0x352c420893d226e)))) (q (q (q (w 0x118435c8e109ec3 0x214e27888529c23 0x6847b08ea7158e 0x1d7c32585169d4f) (w 0x1c041bb82590e66 0x32547088ea7043a 0x226c51d894f1176 0x26944d589a9118e)) (q (w 0x28043458d59135a 0x4fc0a3814b21e2 0x44a4189916d086a 0x2e344f289b313b6) (w 0x131c30487271a42 0x44cc1e5813b21ba 0x164c2d29126827f 0x28ec6a591268297))) (q (q (w 0x356646f8aa711c2 0x1b0401f82830571 0x35648904497892e 0xda2360c8df154e) (w 0x125c3604d59a232 0x229c1cf80531142 0x2a3c1bb449791c2 0x1b061898701043a)) (q (w 0x238c44a8d97092d 0x20e405489e50d1e 0x2a64f288df1496 0x1ef41dd86a91a69) (w 0x5640a785890232 0xdc51a84978f2e 0xde2547c351035e 0x292c0bf817b169e)))))) (q (q (q (q (q (w 0x35c4234d35954e 0x1cca06bc34709e6 0x212a66ecd9719ba 0x337206dc5e501b6) (w 0x164c3de86a90d1e 0x54c77c803b0b12 0x22543cb849701ae 0x2a40d08d35146a)) (q (w 0x23844538873151e 0xd4447288bb11c6 0x2e3489486c10626 0x237c52590dd13ca) (w 0x2a63938d21027e 0x1a2c09d814b1879 0x1aa419f82ca81af 0x18c1dd873b050e))) (q (q (w 0x54c0ac81190066 0xeea0a5c05d0e4e 0x464425cc152292 0x1aa439d8063029e) (w 0x6bc0a585890f7a 0xd443cb842501ae 0x7a45028313164e 0x43c4500868b0d82)) (q (w 0x131c3938b8d0276 0x2ee20a5c351146a 0x1aa44178043001e 0x164c2d287bd11fe) (w 0x28d40a781530b12 0x52c02781a11a6a 0x43c4500868b192a 0x4ec26380a913b6)))) (q (q (q (w 0x253c4398a4b0f2e 0x2a9c47288bb11c2 0x26cc690813f11be 0x2e34894831306a2) (w 0x2a686e89e50e4e 0x292c380821d116d 0x1e5c425414b954e 0x34dc5b9414f86a2)) (q (w 0x1aa43de8c150596 0x1c9c01980630e76 0x136c39d45938f2e 0x16243de86a90d83) (w 0x53c08c859302a2 0x1e5c21280d7035e 0x7a45028313164e 0x4ec8788a010d16))) (q (q (w 0x28d42638727171a 0xa2c63e40d786a2 0x1ddc1b480b52232 0x68469a80db13ee) (w 0xf2c4ed814b01ae 0x44a40f48a050152 0x1c9c6908b8d06a2 0x237c5538a4b0276)) (q (w 0x239445d88e110e6 0x26cc86e89e5027e 0x437440d89e48153 0x348405489eb0782) (w 0x36e231851881af 0x4fe10c834308b9 0xb2416180771fc1 0x4fc4ed86e70cbe))))) (q (q (q (q (w 0x35a09fc13b1402 0x367c5c6813f0d16 0x9c45258b49011a 0x23241d5811f0752) (w 0xc4c21788df0686 0x1e2c3938d210782 0x43744f280a913d6 0x402c6cf40a9a252)) (q (w 0x270a06bc3430f16 0xde209fc9b31506 0x129c4d9414f8eb2 0x29f44ea40a98152) (w 0x6cc21941519386 0x2e320f4c3c10b36 0x168c83444338e4e 0x3aba22ec6b720b2))) (q (q (w 0x28045ee847108b6 0x2a4347802913ee 0x14246418463940a 0x380469884a28b27) (w 0x1c063cb85c52012 0x25fc1e588e91535 0x1aa4373873313b6 0x31544ed481b8626)) (q (w 0x16c425b84a31097 0x2b43de85890b82 0x1c044e181ab1036 0xc4c50286fd0d0a) (w 0x12de21987970152 0x28044a289d913b5 0x1dec89780e7140a 0xc4c45bc797048a)))) (q (q (q (w 0x12dc21983d90b26 0xd3c2198f830232 0xf844f583d9098e 0x27e04f91428b27) (w 0xd3c2848a7d8ede 0x3e0c3cb85930ef2 0x1aaa541c3d90866 0x253c28a8f4b09e2)) (q (w 0x217c102820d1476 0x1a2c22d8dfd1a1e 0x2e365008a8f815a 0x276c61ec20b1fdd) (w 0x1aa463084a322ee 0x270c2e290090f7a 0xd3c3cb8a01171a 0xda428180c6971b))) (q (q (w 0x14245c6870122b6 0x140e3bc834f01e6 0x364c6c488891b29 0x140c541470186da) (w 0xf6426380a90866 0x164e1f089eb0b26 0x3e0c08c84b708c5 0x118e21984c7069e)) (q (w 0x347446f85371d69 0x6ac05684351b02 0x2a0e05486850626 0x270c4ed8b311ba1) (w 0x31f60518178971b 0x25d47ab8a3b2262 0x251477687331402 0x7143de8b8d0d52)))))))) (q (q (q (q (q (q (q (w 0x16c54189c30b8a 0x27dc2318411081e 0x164c26386090626 0x1e5c50286850dfa) (w 0x46425b44638866 0xd3c18988b71f06 0x2a3c05444b78866 0x17140e28dd0916f)) (q (w 0x276c45b89c31662 0x10cc1898a01128a 0x4dc80e8008916f 0x16c43148c650946) (w 0x1ee43de85d70b82 0x4ec0d5881b1a3a 0x206e3cb86850dfa 0x25167ab85ef2121))) (q (q (w 0x206c4e185c50f7a 0x1044207805b116e 0x2a43cb8463096e 0x28142c984c70866) (w 0x17140ce8fe688c7 0xf0447489c3086a 0x27ac69c8cf1135a 0x3cc2848a0508c6)) (q (w 0x2a418984330f4a 0x3e0a231c593098e 0x1de41a7850914fa 0x12de219879708c6) (w 0x206e47188611bf9 0xc4c45bc1ab086a 0x30f45004a7d8152 0x2a0e3cb87bd0d52)))) (q (q (q (w 0x15f403c85610c5d 0x2a0c7ab915b2032 0x17140e287bd171a 0x103c02d8a7d1386) (w 0x3cc28484b70822 0x1de42c984c70152 0x12de219879708c6 0x1aa461e89451401)) (q (w 0x17140e287bd171a 0x103c02d88b71386 0x1e5c25b85030822 0x131c18984330152) (w 0x2a2207c4630b26 0x118e20789eb194a 0x2e9a25bc0290e01 0x140e47188611ace))) (q (q (w 0x17147f3819d086a 0x109420784631386 0x10cc3d280f30a12 0x131c0548313048a) (w 0xf9c53e440f8b26 0x218466c8ba688c7 0x3f9c0ce843511c6 0x118c4e185c515be)) (q (w 0x10944f2839d07ce 0x10cc3d280f30a12 0x103c0548313048a 0x118e0b7840f898e) (w 0x292c5538e3317c9 0xc346998eec8b27 0x14240518b3102f2 0x1aa448886090f82))))) (q (q (q (q (w 0x270c2e287970f7a 0x1bf42c9885d1946 0x2a406a83e7140a 0x10cc23189e5098e) (w 0x27aa0bcc35106d2 0x3545028179109e 0x118c4f280a913ee 0x21742f28a9482f3)) (q (w 0x328c68183170606 0xf9c0d580ad20ba 0x1c0605480d509de 0x335411784750ced) (w 0x1ef45ab83691386 0x1c9c3e083510f2e 0x13443448210909f 0x2c7c8938a010d72))) (q (q (w 0x32c5088d41053a 0x253c45888df134e 0x23042f185e51476 0x37dc45f88c31496) (w 0x213c4f583431692 0x198438089c30b8a 0x1c9c4fb80d502f2 0x2a420789d50866)) (q (w 0x118c4f284c707ce 0x3554255849a82f3 0x1f343ab87870f12 0x23845538a3b194e) (w 0x417421a80d111be 0x1bf4263860907ce 0x1c0605480ad0356 0x358a427c8bd1945)))) (q (q (q (w 0x1d643c4884f01a2 0xf9c0548ca70f9a 0x1e2637e84c70c12 0x34cc00f90431439) (w 0x3440668839140a 0x231c45c8ca3020a 0x1e244d689a91056 0x142438083170606)) (q (w 0x131c1f384330f82 0x2b40d58a050dfa 0x1ed40f247018152 0x14c438089e483cb) (w 0xda2380c46302f2 0x1ccc4ba8a3b18fa 0x3d5a3c4c67d0dfa 0x1e242eb8a012122))) (q (q (w 0x270c37e8ca70f9a 0x1cca3c4c6a906a2 0x1e244d488bb1a66 0x1ef435489c9061a) (w 0xf9c3e085090f2e 0x281437e81790c12 0x131c38089c30b8a 0x1e26219846313ca)) (q (w 0x146427886b90b59 0x18e4233887b1572 0x242458f8a010cfa 0x8945fb8839015e) (w 0x2d246c18d9f0446 0x231c51d80cb1422 0x34e44d689a511d2 0x1e244f583430f16)))))) (q (q (q (q (q (w 0xf9c05487a50e4e 0x27942638a050c12 0x16b621984630e02 0xfc8908d4b20d1) (w 0xd441e58497006e 0x21cc82e80d10866 0x23844a78a3b114e 0x6ac05683e7086a)) (q (w 0x125e054846313ca 0x1bac251850122b5 0x1aa424b89db0dae 0x5e42d687770866) (w 0x187c3148b46892f 0x125c3dc87bd0b12 0x10d406488e11476 0x279426383e720ba))) (q (q (w 0x5e42d6877708c6 0x1e5c05480ad0356 0x263400444978866 0x1e5c3de86eb0946) (w 0x30540f2917f1e46 0xbe418689db2116 0x426432c41e5884a 0x280230fc77722b6)) (q (w 0x237c553861f092e 0x1f0428481e5086a 0x103c4ea843301e6 0x118c4f284c707ce) (w 0x6ac09d85ad02f2 0x243c06b41e58152 0xeac6a087cb023e 0x292c4648aa71b06)))) (q (q (q (w 0x1e2c5e283c111be 0x103c0f289eb0686 0x131c30483e70152 0x5e4298846313ca) (w 0x18ba0f2c5ad0cc2 0x151c2a186ef0976 0x8bc8ad867b1c5e 0xd443bb836919aa)) (q (w 0x17143cb87bd0c3e 0x75481d8b2e892f 0x1ef414e8b57092e 0x17141a887971392) (w 0x222406b41d59386 0x237c6ca8a4b1192 0xa741df8a111116 0x125e4f583e70e4e))) (q (q (w 0x12ee5708fb719a9 0x32c21a81a31ac5 0x221c268848c8a87 0x238c525894f11ee) (w 0x116c2a188df11c2 0x2a7c2ab846f0d12 0x128c2b385010b0e 0x1aa43d986d70dd6)) (q (w 0x2c7c8458a010976 0x1bd42eb849713b6 0xf9c6a087c90f96 0x1ddc33085310c12) (w 0x7544f5878b0b8a 0x5e42d681e51386 0x103c4ea89e5098e 0x2a4079843308c6))))) (q (q (q (q (w 0x31aa24bc7c10e4e 0x12ec3c9879505d2 0x1a2463744bb8f7a 0x17bc280855708de) (w 0x12ec36b86eb0946 0x2c7c07c80c91402 0x23e450884351692 0x26b44d588e9118e)) (q (w 0x17143bb83e7092e 0x7944e181d513d6 0x279426381790b5a 0x10cc231840f13aa) (w 0x125e3e087270152 0x33447988c9103d 0x1554246863d01a2 0xd0c37c872d1a32))) (q (q (w 0x150e22d86890f16 0x23e444384d10421 0x26ac4638a3b129e 0x150c3e489ad134a) (w 0x155c237868908b6 0x17bc2808587153e 0x1b5c37584a30ace 0x12ec50086a90f66)) (q (w 0xc344ed8b1f2116 0x1e2c24b83170606 0x270c2e281d513d6 0x16b4330877703ca) (w 0x27541f384c702f2 0x1c9c3e0846313ca 0x103c21980a901e6 0x75604f915a8153)))) (q (q (q (w 0x7961c887791f1d 0x2712207c3910b2d 0x2347ff44338232 0x320c500446382f6) (w 0x12ee361864c892f 0x313a24bcdd7092d 0x20e42778b6122ce 0x2e1c88b90468a87)) (q (w 0x151c24b88b28a8f 0x1c0c89588570a86 0x1f243e58f8916ce 0x292c55388e9122a) (w 0x6bc4c9899f1332 0x42042d38a210342 0x1dfc0548509079e 0x26cc5028991092f))) (q (q (w 0x145c00881568a8f 0xd1c71381230162 0x1a5c2f384ef1302 0x21b44b787090932) (w 0xee40298839126e 0x1f243e58b6705a6 0x2a9c4748877122a 0x6bc4c9899f1332)) (q (w 0x42042d38a210342 0x131c30480a9079e 0x19844c881578efe 0xb4e1cf89b30a8e) (w 0x1c0c42b854301b9 0x1f247c4912d068e 0x23a448a8b87208e 0x26645258aa71fea))))))) (q (q (q (q (q (q (w 0x6840d78993133e 0xf3c84085a71442 0x6f400445438efe 0x4fa0dec9db063a) (w 0x27941698ad90a86 0x1964500413f9366 0x2d641c286a90a8f 0x18241e683052072)) (q (w 0x270c05f81d1037a 0xb4c56c813f02ae 0x26cc2638d21073e 0x32f209fd0dd13ca) (w 0x8845c38eb31496 0x125c0a881578686 0x26cc26386091a42 0x27ac1e190dd13ca))) (q (q (w 0xb3c6684151827e 0x367c5a887c916ce 0x292c4648aa711d2 0x6840d78993133e) (w 0x1dfc05490811442 0x237a0d7c3c30686 0xf0c5cd8f272066 0x26cc0d78990837b)) (q (w 0x43744f28d2102a2 0x6ba0a8c13f13d6 0x269404b41af8a86 0xeac81988cb11be) (w 0x5ac50081191e9a 0x168c0de89db14e6 0x2fc0e887ad0b12 0x6bc4e181572072)))) (q (q (q (w 0xd0c1e1815115b2 0x34843bf813f13d6 0x2a450384c70c12 0x25e86e89e51366) (w 0x2a409fce85140d 0x25c20abc4c702a3 0x1a6406b8709111e 0x367c5a887c905ba)) (q (w 0xd0c52588c9154e 0x25c0ab8a0c81af 0x6be0628df0812f 0x820dec6811f55) (w 0xdaa010c7c10abe 0xc141c242d3818a 0x984243873a85bb 0x253c44a88bb0caa))) (q (q (w 0x82c47088e311ca 0x3b1c4f944978d76 0x15564d980970a87 0x165e3e183c31afd) (w 0x16f42d6cc070a51 0x394c0618597141a 0x165e3e0842513ca 0x1cec2c484cd0c59)) (q (w 0x32ac1d5461f8f62 0xd0c314cd9f0752 0x1af435f8c1513d6 0x1f242eb86f90c3e) (w 0x52c53188bb184e 0x239452588c9154e 0xf3c5b388df11c2 0x20043bf831307ce))))) (q (q (q (q (w 0x109439387c10f4a 0x237c6e786308c3f 0x270c11581d10b7e 0xf9c3d288010c3e) (w 0x1c9c3e084251ca6 0x8ae061868f0626 0x3a842de8f572275 0x165c500822b141a)) (q (w 0x10944f28e530186 0x3f545c3422b8f82 0x16540c945978c72 0xf3c36186b1158e) (w 0x2a120c9c05312de 0x264c1268a4b1436 0xd0c0c987ab048e 0x13b422a8e2113d6))) (q (q (w 0x1dfc06185290a5e 0x6846dc8a6916ce 0x64e1e783e70862 0x1f2438486811939) (w 0x2944553889b184e 0x264c4cf86911496 0x16bc2dd8c4d0946 0x14c4b781930b12)) (q (w 0x10c45348db90342 0x1f044f28e5307ce 0x10941cd80210456 0x27cc4d9839315b2) (w 0xf3c3bf8555012e 0xd0c2cb90328327 0x14a42768e2113d6 0x1eb43d585890962)))) (q (q (q (w 0x237c4708a631e9a 0x8ac06183cf0326 0x27cc212839b0042 0xe4c4f283e70efe) (w 0x25c2aa89b315b2 0x91e05b80088327 0x64c4e185bf20aa 0x394c4f9839b0042)) (q (w 0x109404b85551366 0x2b8c51741938f82 0x3a842de87f71eaa 0x1a9c17982408c3f) (w 0x430234bc2951c5e 0x1ae629784fd1f9e 0x1c064f980c30a52 0x874480916b1561))) (q (q (w 0x2d143648377170e 0x298c61387c90f62 0x237c4708a4b154e 0x45a43bf83e722ba) (w 0x16bc2dd84a30d22 0x28341e787010b12 0x394c1158a070c3e 0x109401087c113ca)) (q (w 0x2af2380c9f30186 0x1c044e185bf0d72 0x187c50681931402 0x84729822b140e) (w 0x30c1c9839b15b2 0x25c2aa89f31366 0x313a010c7c1084a 0x349435686bd09b6)))))) (q (q (q (q (q (w 0x25cc4d387330e72 0x1bf43bf8a5112ba 0x64e76687c8812f 0x1e84115d0c10a4d) (w 0x3d522aac7690f3e 0x1fdc6be461f89fa 0x1c063cb8d4e8d73 0xdf2396c5af21d5)) (q (w 0x354525859322ae 0xf343628b748b27 0x1e261e6916e8ef3 0x1ece2b484f50a71) (w 0x3d3477586c31db5 0xc4442f8a630f56 0x1dfc7698c130206 0x27f454d47b58356))) (q (q (w 0x25c5ed47cd8d6e 0x1a043bf83131d9e 0x397c248409788e2 0x163441048018c2e) (w 0x34c78548219852 0x13644108edb158e 0x1c0c3838801099e 0x1dfc340847119f2)) (q (w 0x21b601485dd0372 0x1adc18984d712f9 0xa2c16448878d1a 0x2f92458c4c11117) (w 0xc145ea48b79e0e 0x2a9c525892a917b 0x3d94560848e9213 0x243e014886111ee)))) (q (q (q (w 0x3fa495c6e30ea5 0x247445b494590ba 0x3c7a45bc0d51496 0x200467c84cf09b2) (w 0x177423886871042 0x25763d090c09043 0x195a4bec52306d1 0x1554735498d8db6)) (q (w 0x264662089c88aab 0x28343bf845b186e 0xe324e2c9f70d1a 0x199c10b87c520a6) (w 0x18e448e8a5117c6 0x137a4fec3d908e2 0x364a26fc829121a 0x116426f8311036a))) (q (q (w 0x2244479848f0922 0xa434689fd10ba 0xfa41f583d908e2 0x1b0c1068e30921b) (w 0x23d44a7864d0ca2 0x13d427b8fa1091e 0x86c3e287030a72 0x24745288be30cce)) (q (w 0x13d623886390d1a 0x1746d58b3d15f5 0x123c248845909be 0x1d8c27a88df11e6) (w 0x1a341f583e9121a 0x25c1ab80210052 0x6f44ed89f708e2 0x2a044e144f58efe))))) (q (q (q (q (w 0x7d24fec1ab121b 0x3b4c47480cf1f42 0x2846014868d0862 0x284450ec3cf21fd) (w 0x27cc1ab802113fa 0x86c3bf81bd138a 0x2944333870317c6 0x178c31c84710d1a)) (q (w 0x182427a8aa7184e 0x28be4fb8a0d1402 0xbfc534c31109bd 0x27f4081843501a6) (w 0x23cc247849108b2 0x13d4517885d11be 0x1824506809708e2 0x844fb80290d1a))) (q (q (w 0x28044e289f306ae 0x31343d98eda812f 0x124447a8a631e9a 0x13d61f483eb09be) (w 0x1b0c2478de30f55 0xc4c27a47b388b2 0xa43d98dab086e 0x29a227ac77f0d1a)) (q (w 0x2d646c984910d6e 0x298c430889511ee 0x1ecc27a88e111c6 0xf64014868d0efe) (w 0x287227ac3e907d6 0x27f427a4a2f879a 0xd5c01089f70c12 0x1f3448644f5945e)))) (q (q (q (w 0x267c7a647cd8042 0x1f1c542870903de 0x38ac29b85350c7a 0x25bc553877f019e) (w 0x7be1f483eb00a6 0x4384834d12d9 0x14dc29a81ef0f8e 0x25bc4e487b5019e)) (q (w 0x10dc68d8053060a 0x841cf877f1b56 0x28bc1f483eb06da 0x3bac4e44001954e) (w 0x1b0c29b911303df 0x2c4c7a68b590206 0x23844718a6310c2 0x28bc010877f0002))) (q (q (w 0x27f40104001954e 0x247400084f4869b 0x844fb80290d1a 0xd3451787cd1e92) (w 0x7bc76d400186ae 0x2c4c7a68b590d86 0x446f89931b56 0x65008021145e)) (q (w 0x3d345ac864b1491 0x14dc53181f50f66 0x3b4c3e688e111d2 0x84014868d0862) (w 0x309c2f1877f0f92 0xf3c48641ef93ee 0x26840f744f586ae 0xd5c4fe84f50862))))))))) (q (q (q (q (q (q (q (q (w 0x27cc04b80010042 0x65068a01138a 0x8416e87b505d9 0x7be1e782ec812f) (w 0xf9c06a82dd012e 0x27dc000839d13ca 0x280450680f3084a 0x601089d50052)) (q (w 0x3ddc073828b16f5 0x3f0c2ac872d0aa6 0x272409d903d13e6 0x6f423b89db18aa) (w 0x14c43bf80210cc2 0x283451783570ef6 0x116c81e8990812f 0x39e517868d0042))) (q (q (w 0x11b20dec20b1179 0x3aac7bb84c31162 0x6f44ed90930e5a 0x15643e6834d140e) (w 0x281407389f31f86 0x1a345068a2f012e 0x844ea80291402 0xf641ab80010a62)) (q (w 0x3ddc261888a812f 0x313435485891d56 0x10c44708a6316b2 0x15644fe84f5069b) (w 0x14c407389f31f86 0xb744ed83570002 0x28045068021012e 0x3f1c176409793aa)))) (q (q (q (w 0xd32073c02105ba 0x27cc7e1855913fa 0xe74000853101ce 0xb744ed80f3084a) (w 0x8404b89e507ce 0xd444ea8a01141a 0x3cc212839d03de 0x25c4f283e705ba)) (q (w 0x27545008a0d0042 0x8d47af8f388003 0x2204bc39103ca 0x39e1b380bd1f62) (w 0x2ee00480bb1f51 0xd5c62a90090945 0xb7681b800083df 0x375c176ca8113e5))) (q (q (w 0x1c2424c85e6869b 0x25bc49b834d1532 0x14c1dc8c270f92 0x6d417e8aa71386) (w 0xe144c981ab0346 0xf347be878901da 0xd441f380210efe 0x845c08a0c81db)) (q (w 0x27421a6c9e507ce 0x243548b23065a 0xda41e780bd1d86 0xd344f989fd1392) (w 0x28041a880ed13b6 0x27941228609141a 0x600082dd0042 0x23a40fa81830bcd))))) (q (q (q (q (w 0x24cc15484311da6 0x309c36186b11216 0x1a343bf8a391f12 0x3b622d8dfb0052) (w 0x10c476988e903e9 0x3bca0c1c3c307c2 0x253c5318db916aa 0x124c47e88f511d2)) (q (w 0x60c0ce862f099a 0x175c2f285890b46 0x13bc61387c921ae 0x1dfc07989f70ac2) (w 0x2a9c284802907c2 0x1a3422d8dfb1eb6 0x60e0108a0d0786 0x3d3404783491461))) (q (q (w 0x298c6da83ab21ee 0x10c476988e115de 0x1ecc40a408f8786 0x23bc1dc84730e0a) (w 0x1f242f38935126e 0x68c0da877f184e 0x3b40c18531011e 0x37ec7ad88c9154e)) (q (w 0x18243bf8ca508b6 0x84014868d0786 0x27ac1f08a01141a 0x3734508408f8002) (w 0x3d3462685690a66 0x23845538a63184e 0x1dfc2188ed311be 0x27dc01483c307c2)))) (q (q (q (w 0x1e8c3b740ed8042 0x3aac236849d093e 0x3b43bd84fb0ab2 0x23845318c4d0b12) (w 0x23c4f989fd0862 0x841e187c1069e 0x27ac1f08a01141a 0x4142047c36d0002)) (q (w 0x194c6fd86c30d62 0x1a341f0845b158a 0x27f20c1c3c30f86 0x27cc07681f5999e) (w 0x280404789e50306 0x44f589d50042 0x349c4e142dd941a 0x332c1a6cefb11be))) (q (q (w 0x27cc16e84fb0ab2 0x23c4f283430306 0x2804506802113aa 0x23e00089eb07c2) (w 0x179405380af0759 0x309c3e48af31626 0x2a9c51d8a631b9a 0x1dfc46f88e11192)) (q (w 0xb3c0c9418389de 0x375c23888b30e0e 0x64e054877f0cfe 0x342c016807302d1) (w 0x79411a8a230132 0xbe40c98a051e92 0x10c4217819d036a 0x435c2c481831aa6)))))) (q (q (q (q (q (w 0xf8407989f709de 0x270c1e18dfb048a 0x2834010845b1c1a 0x3532039c34f0722) (w 0x24dc1b585e70146 0x309c87b8f4d102a 0x238c5538a6310c2 0x1dfc01088df11c2)) (q (w 0x3e245528f408327 0x18e433f8dd71166 0x288a11ac0a90efe 0x8d450280971e42) (w 0x10c421781b505f2 0xf8407981931aa6 0x116c1e18dfb048a 0xd3c1c88a0d0042))) (q (q (w 0x362a039c0730a62 0x1a4c0c18a991aa6 0x383405483e101aa 0x25e1e1845b1bf6) (w 0x3b0c21886c3052d 0xd0c1e183e10efe 0x24dc2f38eb28307 0x3d344598815059e)) (q (w 0x35c4c98b1321ee 0xf0c1f0877f046a 0x3e2406b41938152 0x1ac446f8ac7154e) (w 0x64c59a8b670d86 0x25c0c181a3036a 0x38346fd807313ca 0x1dfc01080a908b6)))) (q (q (q (w 0x91450683c307c2 0x25e551808e80e7 0x349c613856f0b55 0xeac7a68b59189a) (w 0x232c53188df134e 0x1dfc45f8a4b1182 0xd320c9c3c307c2 0x27dc7e185591212)) (q (w 0x27941a1819317ca 0x23c03989f3012e 0x182400089eb07c2 0x65008a0d0042) (w 0xc742e480490175 0x16dc302898e80e7 0x7bc251841109fa 0x27cc503909300e6))) (q (q (w 0x131c4438a051386 0x27dc2ee886d1eba 0x1de44ed81b90f82 0x280400089fb0efe) (w 0x40a039c021141a 0x267c4158f652002 0x3b9488e841f10ae 0xfa41f580290372)) (q (w 0x107c1888d92811f 0x238c5318861112a 0x1a340dc808f11c2 0xfac1ec836d0052) (w 0x27543bc8a1d07d2 0x14c41ab80210efe 0x350c176408f8ef6 0x2ccc4e183570efe))))) (q (q (q (q (w 0x1cc0478b3321fe 0x27ec3bf89d50ef2 0x845068a010002 0x36948b880de80e7) (w 0x215c361858d0112 0x3ba45ac8c4d1eca 0x23245538a6310c2 0x14c446f88e111c6)) (q (w 0x3b45998a711da6 0x1cc4f583e10786 0x2834500877f06da 0xa400089fb0372) (w 0x27ca039c02113aa 0x2ccc26389c305a6 0x1cc1ce89e507ce 0x283401080f3084a))) (q (q (w 0x200a039c00113f6 0x40dc039408f8722 0x1dfc5338020812f 0x3b61c881ae8177) (w 0x2ec4f98b331386 0x25c4f583e10786 0x1cc00089fb141a 0x60c2ed8ed480e7)) (q (w 0x3144e489eb14a6 0x2ccc26389c313e6 0x1cc4f283e70f12 0x280400089fb0372) (w 0x320c000ca0d0042 0x16442788c5680e7 0x226c6c38100812f 0x7cc15940bb9056)))) (q (q (q (w 0x241c40c820304ae 0x3c9c77586c9029a 0x41471a8b59189a 0x229c5318861112a) (w 0x10dc06788e111c6 0xa450681ab1826 0x60e182802113ee 0x2485f909d18c5)) (q (w 0x64e60a80bd18aa 0x1dba0d7c5590aa9 0x6bc39681ef8f3e 0x60c3bd81af89f6) (w 0x28345178a811386 0xf640c989db06ae 0x3d2468f41838002 0x11d44108e0f140a))) (q (q (w 0x307a11ac77f13ee 0x3ffc7d68589213e 0x8d4298877b09f6 0x251c7b280a30112) (w 0x238c4738aa710c2 0x6e46dd8c1311be 0xc140c183cd13f6 0x2834079819313b6)) (q (w 0xd5c010802906da 0x41f483eb07b2 0x2382039c9d500e6 0xf348ae81839f4e) (w 0x27547e3839f108a 0x1cc4f980010042 0x45548af4193941a 0x8d61018d8d04ae))))))) (q (q (q (q (q (q (w 0xa5e36486b5120d 0x53448386990571 0x206414b87b10b52 0x38d46098105019e) (w 0x8d448683050356 0x309c3e485e30dea 0x229c5318861112a 0x237c47088e3154e)) (q (w 0x28343bf830522ba 0x27dc23a83570052 0x31fc21842d38042 0x211460a81ab0146) (w 0x841cf802905a6 0xb761e6910e85a7 0x3d92176c2970f61 0x238c60a88610146))) (q (q (w 0x1dec0d789fb14e2 0x450682dd05a6 0x64c1ab839f0042 0x2062039c9d500e6) (w 0x64e5d3801d014e 0x6be5028f490ce5 0x242c0c982a91f12 0x1bd42588297046a)) (q (w 0x2d646268f270bc6 0x218444a8c270f92 0x23844718aa714c6 0xa41828b9b11be) (w 0x27ac1f089d50786 0x84506877f00e6 0x44fb847522d2 0xb4e4f980a9140e)))) (q (q (q (w 0x3b4c0c98aef1fbd 0xea216ec3c30052 0xaa42f38275169e 0x242c49982dd0346) (w 0x3c9c2588591120e 0x298c4308b59189a 0x238447188c9154e 0x299c6528b9b11be)) (q (w 0x45a43bf83e10786 0x2a450382d30a62 0x27541b6800113e6 0x283403989eb0042) (w 0xb760f5800885a7 0xd364e1834f1501 0x298c0008fa51419 0x845e2838591c2))) (q (q (w 0xd3450683c307c2 0x1ce03989eb05a6 0x1dfc50683910459 0x39a116c021141a) (w 0x840798391069e 0x4039822d13e6 0x19644c9905a80e7 0x446c3498a050b26)) (q (w 0x39e0108a0d07ce 0x22dc2c984711409 0xb4e6678a80845b 0x7d4218434d9386) (w 0x39c4f9822d11be 0x488d89f708ea 0x27941f38021141a 0x29cc03440e780e6))))) (q (q (q (q (w 0x156477d43ad941a 0x11544c6441f9386 0x12662b38dfb0946 0x24dc14b85e71651) (w 0x6d417e83b91082 0x299c218842f0346 0x3f3c24c81830efe 0x1a401083e72236)) (q (w 0x6ac20f4069941a 0x84538843113f6 0x155c54f8586883f 0x3f0c0c1841e8933) (w 0x39c298806913e6 0xf9c50680012236 0x107a034c07313ca 0x27cc2988fc3070a))) (q (q (w 0x39c03489db075a 0xf9c50680012236 0x302a000c07313ca 0x8aa034c3051cc6) (w 0x1ce3b487930f2a 0x1232034c3bf00d1 0x2f72073cce31f42 0x27ca0c1c4711f22)) (q (w 0x25620abc00102ae 0x8b2115cbdd0dfa 0x6bc44889e507ce 0x281433b821704be) (w 0x281c35483130456 0xd4474287bd16ae 0x84014847513ee 0x16f450089d50d1a)))) (q (q (q (w 0x43cb87c102ae 0x1f248ab825e835f 0x237c4718aa7112a 0x5c426189388457) (w 0x270c0ce89fd018a 0x28141158bc5086a 0x27dc50383131e02 0x1a34010802908ea)) (q (w 0x55c2de8a0113aa 0x27ac3c583e10002 0x6be0008e85035e 0x3cc2128d671cdd) (w 0x3b12115c02113aa 0x13648a089c3210e 0x243c40087031286 0x44bc2388cf90eca))) (q (q (w 0x142401487a5140a 0x275401081b90bba 0x356a1c2c0010f2e 0xe1475f83ad9eea) (w 0xfa47c189e50132 0x10941ec83e707d6 0x401089f701e6 0xc141058bca870b)) (q (w 0x3154208832087d3 0x200437a84cd0e9a 0x3d9c2388cf913ca 0x27543468029140a) (w 0x425c84985dd1402 0xfa44ed90830dc2 0x1a3401487a5070a 0x281c07985631402)))))) (q (q (q (q (q (w 0x6e44fb81570456 0x6bc4fd80010042 0x31489c422b93aa 0x1a44e1908713b6) (w 0x8ac4f583e12222 0x28044fb87a5084a 0x55c28489d50052 0x3cc2b180010f82)) (q (w 0x840d789fb0372 0x3c043ab818280d3 0x10d411688de8307 0xe444f283e708ea) (w 0xda20d7c9f70042 0x8ae1a88f231eea 0x6ac1c2d0031385 0x8ac4ed830d035e))) (q (q (w 0xf9c06a8183140a 0x27cc1b1839113ca 0xd447428a0702f2 0x1a4500802113ee) (w 0x5444f941838002 0x2f141a641518002 0xd0c5f28a4b11be 0x27dc0108aa313ca)) (q (w 0x60c4f583e100d2 0x2a5c74f415182a2 0x3540c1ce9917ca 0x8455189e507ce) (w 0x5444fd83eb8bba 0x2752034c06913ee 0x10dc0d788e318f6 0x270c05181ab0796)))) (q (q (q (w 0xc3456f900306d2 0x27cc2de870113b6 0xd447428a0702f2 0x54600080690042) (w 0x10dc18283eb13a9 0x279462a89db0796 0x252c47483d907ce 0x840dc85dd0c26)) (q (w 0xbe48bf89da835f 0x23a40d784351542 0x425c84386131296 0x17744f991350b12) (w 0x5444fd80650372 0x43d284250f2e 0x1a401089f70f82 0x35043478d8882a3))) (q (q (w 0x1ae20d7c78b194e 0x22340d78a07229e 0x33c05185bd000a 0x3b4c0828bfd13e6) (w 0xc146fe8e35046a 0x1a44fb84750052 0x238c44a88610002 0x237c55387c90dea)) (q (w 0x1e2c01081ab0862 0x160a889eb07c2 0x840028f690e61 0x5444f583bf13ee) (w 0x47428a07061a 0x6be0798d5c800b 0x3140d7822d0e55 0x10bc46f80051386))))) (q (q (q (q (w 0x27dc01083bf061a 0x5444f583e108ea 0x3a14503817913e6 0x148c03940058002) (w 0x1b9c6a78ae10cae 0x27cc2de800513b6 0x1a47428a0702f2 0x3148b140058002)) (q (w 0x27cc0bcc9c3210e 0x144fd80652222 0x27dc00087a5084a 0x5444f580690f82) (w 0x2a8c48489e4800b 0x1a24186849713aa 0x845e288df1402 0x1ef43cb89eb07c2))) (q (q (w 0x16f42938f590982 0x27cc2ac8efb1386 0x3a1450380a91f86 0x19600285310002) (w 0xb2c0fe82e90ce9 0x281403289db0592 0x2f1446f8aa719f6 0x1d8c3cb89eb07c2)) (q (w 0x130c24f84c10f7a 0x149c7bb87c11eb2 0x156477d89c30b7a 0x27cc00285311f86) (w 0x47428a070152 0x2a7c4c540658042 0x295c2f788dd00d3 0x19469880732182)))) (q (q (q (w 0x3f0c2de85590a4e 0x3a1450380a913e6 0x14298802101e6 0x33407340658002) (w 0x3e2433287030446 0x35c6cf8b490cfe 0x2a9c3e487cb1496 0xd2440640738f16)) (q (w 0x37c13a88550752 0x2d3c7a840a99ffe 0x35e3c5811b0bc2 0x303430188d71009) (w 0x270c8438f8306a2 0xefc1e583d913d6 0x1e9421281bd07d2 0xe7423b80a081cf))) (q (q (w 0x201404a8aab2126 0xa3c88a83bb0216 0x16d484b85cb0dae 0x2863cb8351224a) (w 0x2844f585031a4d 0x142434680e713b6 0x27ec0dc89d50052 0x4002806502ae)) (q (w 0x10943e0802101e6 0x270c0628d5a8143 0x109450080a101cf 0x2860ab802101e6) (w 0x425c0f7877b0701 0x13ec3cb8351226a 0x14243d2817882a3 0x5e42818bc482f3)))))))) (q (q (q (q (w 0x2840a889eb07c2 0x1f0421289d502ae 0x6e4002800101e6 0x28603289fb0042) (w 0x2fdc1178f891409 0x943ac834504d2 0x3aa40048017003e 0xda4051810501fe)) (q (w 0x1ef47aa87450266 0x1944fd81b91656 0x2a8c4f283e70042 0xd4400087970142) (w 0x238c43088df154e 0x148477e80fe82a3 0x175c1b484fb0146 0x281c0a885890c26))) (q (q (w 0x218445d8947190e 0x2a8447188e511ce 0x1944fd81b9000a 0x2a8c4f283e70042) (w 0xa74050815706a2 0x44945c5909682a3 0xe1409d815113b6 0x43e084250f2e)) (q (w 0x5460ab80a100ca 0x1f2c64385db00e5 0x239455388f71176 0xefc20f88df11c6) (w 0x91403289fb0042 0x27941f3800509f6 0x1e2c05081571546 0x124a0d7c15113d6)))) (q (q (w 0x2854344889f0032 0x3e846718cc122a2 0x7cc16a869900e6 0x1f2c3e4858f019a) (w 0x251c5a48d9f0752 0x292c4648aa711ee 0x349c46f88e311ce 0x1e2c1f381b90782)) (w 0x198686 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16912474177),(1,66498742336053757865033852),(2,14362337345),(10,31435797993660752312082437),(12,21103543196635523143956789678022303769),(14,10330559509787811454981),(16,8523358232),(21,828759099802067089),(23,7969822194543208087700),(28,38386604771975919095193620),(30,1153060609002799277),(41,222654191878160),(50,15100534849),(52,67103352950441142543147160),(56,126940162754778232313184264),(63,941353489002733713),(71,118210252169385),(72,130869245464505973024653331),(75,4612235507615410913300),(76,117658147291287),(77,963870387829194903),(78,1126035158719455379),(79,117661972979867),(80,11275329601),(84,28683330095143517092619782516182362466080283295748),(91,990910679572750483),(93,589409937122046769430888553683170627846152),(96,1139545959749345443),(101,11806425149670294757393),(107,7748657933326583041130878101348381),(109,12544200348022624911365),(112,8855504637150434468012),(115,959372285021716508),(118,117110270664861),(126,14056563113100126093320),(132,10805747849),(133,75565907348601459046580370),(137,65289927187904619238072468),(149,2892073),(153,120409074008211),(159,16980385904),(165,124826276857146030959222825),(167,1396183508611162134),(168,102812860850241),(171,14228119617),(178,9335047891933377831061),(183,1499176),(186,1585320401322631191),(188,76776124629477723892875292),(193,314466089897991977695392768022),(195,130869688240410236721250326),(201,123622995615105621059436569),(215,69825766891565),(223,29016581061176261829951504),(224,95668317429913),(226,123706736386205),(234,9335160504467339042971),(242,1040432131183288470),(243,128658230165717),(244,279803768465860857479911833629),(246,108202698242201285109784611),(247,1108014715043799218),(250,117102350704665),(253,124825206662251983023669283),(264,3969995483858103402396915753388783641548881945),(266,3689546993468761587716),(277,1040448624461717673),(280,9408668240540568248489),(291,990910679572824217),(293,102815948316818),(297,10330613552982870097937),(305,6826097045324394995875),(306,869289847181066376),(309,101166412513432),(310,8892159402078050238600),(313,1932106369059225632),(318,119686976898087566174306320),(329,1058452027854962863),(331,1837537374759501869),(338,1022612829910598193041780465719),(340,1765446791144415257),(341,12482699315),(351,1581239),(361,1745053),(366,1196067),(368,462830544142499434652760251214294088318992),(373,100067035119783),(374,123324453689188732075737133),(397,122105640140007374858846224),(398,102815948365981),(400,132503030833310),(401,106114751733918),(402,132503030800542),(403,132504104607902),(410,9445602261633785397393),(422,1744924),(429,12101532543345400250376),(447,11437553315291882373142),(450,14295719964),(453,274854729019146898384798203934),(470,959372285021798552),(473,104466155389082),(476,220455168622608),(490,137451705688234),(491,140202431144114),(503,1783460091014864912),(511,201763470950416),(519,1040435979809603753),(528,1008909132210372662),(537,94906986324346615494041650),(546,10920981424784978247705),(558,59157542141215884140425944866973433881),(561,3173083200348500451344),(572,871613154393576503571420692549),(588,41543364890752995782598201984075350168),(589,192971404951628),(595,1253404),(597,1531270608053706772),(602,126941195970631135958433804),(603,27040902729818920201233019763827507256760677507097),(604,9445818464106203160752),(605,107599010100150317097787460),(607,9445872513900143747284),(609,15302434957),(612,15369609357),(623,33853465088905123471802384),(636,14757800630218742456338),(642,137455464046739),(647,10920927390935567114248),(655,59156690237917128825461407159616364585),(673,12349284436),(675,1933412),(679,2804112281281264459785),(697,124826092304153396034289690),(703,1108008118578200754),(709,10404346509174138716187),(711,12987079838376621506589),(713,1022608295221289510076091392025),(715,302088503152099495923960660009),(726,120960776315028),(746,9298154428528259072029),(773,174279707279436),(774,15385039471619369934884),(783,1139543212782428371),(788,1925046380469463303072765934306650375632582150667981103133),(799,3800475185030400983044),(821,1212474),(843,619041354937053045945206636707),(846,124826092376219787239112746),(853,56494482003045594499124634995273179140),(864,13577312604388730470417),(874,129207985799341),(893,2292187135104995111894308496736260),(904,77380144848958513820860591),(912,309517654397525855717827125280),(916,5679683812952524867488520520015880),(918,128657961754837),(919,37729114516797033844981572309339494935841638531102),(920,442408),(944,1927607717301207090),(979,37782732347147742702182408),(1010,1153061708313116862),(1011,140200551833744),(1028,14130669882906021011494),(1029,49183545452349637686311109377847992348),(1030,216056316706820),(1031,6936898553258594094173236882489360),(1032,218255339962372),(1033,220454363217924),(1034,220459195646028),(1035,126033025614159698469126149),(1036,224852409729028),(1037,11843192537026738233369),(1038,129659803073003585993244677),(1039,234973840362461255965449623938842395960839134672732176),(1041,3481897),(1042,217706389553168),(1043,3514709),(1044,213858098855952),(1045,3547417),(1046,15237402452140222726169),(1048,3219725),(1050,3350797),(1051,8539503565254021334581715170172936),(1052,215507366297616),(1053,129660873038216801711955976),(1054,1396207697866973234),(1055,128451320029296518781566984),(1056,224853215133712),(1057,126033542186047456325828627),(1058,3892674588),(1059,127242468005662085500534803),(1060,124824616366432827151122451),(1061,1058450378587562028),(1062,128452426897000134244384806),(1063,210469454010727375066166927382),(1064,128452353245149422426816524),(1065,129661795582611912733138970),(1069,3350807),(1072,3449113),(1074,1715889051892105236),(1075,14020088513050473963580),(1076,3219739),(1077,1058443780578132131),(1079,155588009607244),(1081,3416349),(1082,2793757),(1083,3547421),(1084,130568490019389275818967082),(1085,1878068121400131634),(1086,14020088501504527933500),(1087,1896082519909613618),(1088,767541564736506847820750389252),(1089,3252517),(1090,38388006967749042118598741),(1092,3252519),(1095,3350823),(1098,3449129),(1099,1062962223612510365),(1101,3547433),(1102,3219755),(1105,3350827),(1107,3416365),(1109,309521885785355860172880551948),(1110,3547437),(1111,1945622115810689074),(1113,33851730937318615227285520),(1114,167677805084676),(1115,15237402456538739040281),(1116,3481959),(1117,3481969),(1120,3449143),(1123,3547447),(1124,3383611),(1125,3416379),(1127,3547451),(1128,3219773),(1132,38083487868852574695440400),(1133,3350847),(1134,1139532766214004890),(1140,3547457),(1141,3187039),(1143,3252551),(1144,3763523139640452431888),(1147,3449161),(1148,3514697),(1149,3514711),(1151,213862125879372),(1152,33854018603831622046941230),(1153,217710416576588),(1154,532372554574101435022629511328),(1155,224307486343244),(1156,1022603762377029074482115338295),(1157,216061149134924),(1158,14295646236),(1161,10367507065323370291225),(1162,3449173),(1164,37782916742528135302717465),(1166,3383639),(1168,1148555359436816562),(1170,31132238197548901095252000),(1172,132507057733676),(1173,9445818447612454764717),(1174,120409073926299),(1175,1080966726248431670),(1176,121510733242538),(1180,990909029164671124),(1181,1130522268021588116),(1186,1855500640340590612),(1187,3514721),(1188,1035927981732987047),(1191,3416421),(1192,3449189),(1193,3121509),(1198,9261319493223376789691),(1199,33249297426088229970690070),(1202,4605276767211846636697727248482646512569040900),(1203,135802438246554),(1212,1013430326977323167),(1213,12953395363),(1214,119311307415730),(1216,37783433309914493360767026),(1217,139103926198429),(1218,1603340847884836900),(1219,1067470223769706644),(1220,1532083),(1221,999917878962176150),(1222,132506520756420),(1226,4612172460518827106333),(1227,192967377928208),(1233,9408924974859540627601),(1243,10872856604),(1247,1008895386972848156),(1251,2580791),(1252,12549718044),(1255,1396146123604959251),(1256,138554573095021),(1260,1126004372998037650),(1262,14020088513048997437500),(1264,14499703850169487016021),(1279,130307497607341),(1281,139104127500461),(1284,1157565307067269232),(1289,12986944727088997072925),(1290,12987016787980898795549),(1291,103374594995273491332653087),(1292,108203030288100962167349295),(1293,1396170314471628838),(1295,886458763938104537795170590761),(1296,14020088513048594620445),(1298,7221379649562506696173300260044821),(1299,9445818464106471301265),(1300,1711436585125773371),(1301,1876077),(1302,9445602261634255102097),(1303,102812726337597),(1304,3911115109376611991556),(1305,1153060609606820059),(1306,1458197),(1307,1531321736015552594),(1309,3416405),(1310,1445706063625732116),(1311,9076798003793328914582),(1312,3481957),(1313,3166831054731258442075770483596567635896172548),(1314,1697253593662491852804),(1315,47189459978138878384724701075998933008),(1317,3383607),(1318,77380144857966263905427660),(1319,7707625168552931266524532009476126),(1320,3383655),(1322,33249445000048514215288873),(1324,828759099802132625),(1325,1153027620231053481),(1326,117110941827225),(1327,14295687321),(1328,77380144799411771899379857),(1329,3416445),(1330,3121473),(1331,309521885637894506920878243865),(1333,1715907196317302816),(1334,1153054011597389873),(1335,6491004971315137082132528229744672),(1337,16175112365),(1338,517282373208643998530327267998798855946285),(1339,14020592917858610806844),(1340,9445818439365110898848),(1341,12987070831177568092189),(1343,14295572633),(1344,14295646365),(1346,1860053722890649650),(1347,11275149415),(1348,3121467),(1349,30527148017367840857464854),(1350,9076798002144061595846),(1352,108202919607636519910039593),(1353,1126035161471426738),(1357,96718234826097956214775833),(1358,12987079838376689066016),(1361,1499305),(1363,3383679),(1364,115463853326514027334344751),(1365,14295695507),(1366,314473646385444452012183240752),(1367,3121521),(1369,37783433305411993916112928),(1370,2892097),(1371,1445708813008863264),(1373,140754603188460),(1375,15772459181),(1377,8523359633541422145688),(1379,3911115109377417396240),(1380,34156250045221731679477790),(1381,14093884496543291498551),(1382,106390084321065884673318929),(1383,1507491),(1384,1139545961427255474),(1385,2548009),(1386,1335444),(1387,38387896215219308503482400),(1388,12416393256),(1389,101715093749800),(1390,2535558722512516134796365530431500),(1391,1532088),(1392,139104060407956),(1393,1130524467246309524),(1394,1153060609606852781),(1395,3726679198787797491737),(1396,2793773),(1397,12953264275),(1398,12349284499),(1400,9408852906269715611798),(1401,1531271707766587412),(1402,1153060609606951085),(1403,96768366002185),(1404,4169419077552741654569),(1405,85770296107069),(1406,12819243169),(1407,106115691372688),(1408,2924885),(1409,106115691405456),(1410,792728653582794896),(1411,12986944727638283100185),(1412,117659959255191),(1413,7010605022307299836054),(1414,15385147560759206051860),(1415,1711436584052031547),(1416,14020088513049668321325),(1417,14020097521898190503981),(1418,117109935120537),(1419,1148557009375518910),(1420,1153061709319864540),(1421,1153060609606656197),(1422,97019691495217125602263052),(1423,16980418733),(1424,105014837387408),(1425,1062952328209211555),(1426,9076667381809868628118),(1427,1384601),(1429,140754468872412),(1430,16980598988),(1432,102814336778268),(1435,9445881521098324631742),(1436,9408979025751650787518),(1437,140200551866512),(1439,94905178138069340432818202),(1440,1396148323769245737),(1441,137453383598263),(1442,1711436584052031539),(1444,1396185707433091094),(1445,37783433354953238615048212),(1446,37782326356633139330547744),(1448,94905362591999278646181930),(1449,1540282755446382614),(1452,1711437685778645052),(1453,111225344855152483302244369),(1454,111225344855152483302383633),(1455,25993897523213369436422148),(1457,131403519107230),(1458,3121463),(1460,1108018015256764614),(1461,1148557009375551696),(1462,1139531116543770772),(1463,8449599696438547857613),(1464,12953542809),(1465,121506639339669),(1467,139104396026049),(1468,6288279868767143998676470635765785),(1470,89464311135655545251635236),(1471,940942028867007175288410308644),(1473,4612172442925231693872),(1474,4612194960923368546349),(1475,11437445230550093021225),(1476,140754468700204),(1477,9335110950025413599388),(1479,7708197100478522779962659396091940),(1480,2629913),(1481,3514649),(1482,119859250946199),(1483,128655344099495),(1484,1062962223813861533),(1486,89464347790447414392070149),(1487,9076653869361651851427),(1488,16980599013),(1489,9445818463005819019433),(1490,990878239079800859),(1491,1261030437799796756),(1492,102767143839039121334444052),(1493,10330613552983138574356),(1494,7932955736791659724953),(1495,954848893312630933),(1496,1531279404482338836),(1497,881516070503235676835785506836),(1498,12544240887016877957140),(1499,10330613566177009647636),(1500,13134590746619500208164),(1501,1062971021853065389),(1502,1603340847884836949),(1503,1531274456680013892),(1504,2924841),(1505,11806208975238779346969),(1507,1585329197751697440),(1508,16980598910),(1510,12544848945538635849813),(1511,10330613577173199724569),(1512,105015307264163),(1513,12953469097),(1514,257511175429753319072771342344),(1515,140754468610253),(1516,37783433377473435774976036),(1519,14056905430107817787460),(1520,106114751766686),(1522,11437373172956055093273),(1523,9076761955202013356184),(1524,2535581007550171788191001263603741),(1525,309521886228293921512698118192),(1526,15532644956004581916740),(1527,4612068869479650795545),(1528,309521886043754412736338427924),(1529,9076766473646993752159),(1530,1531274456545517588),(1531,16624427273292065200537604),(1532,1531291499445788692),(1533,11843201542577665228825),(1534,215421214094099937019488895001),(1535,12544348973407935283220),(1536,4169428086951154196500),(1537,309517654655852345188011106340),(1538,4169401056554209484825),(1539,1728660),(1540,12101532540045724098568),(1541,10920927381589718278152),(1542,9445872480911170617501),(1543,139104999932013),(1544,32644797613767974040444964),(1545,19647258394216945212899336),(1546,1532052),(1547,215421214167891416914088689689),(1548,12953395348),(1549,15385156583352428888093),(1550,1711436584387567645),(1552,140203907670214),(1553,10330424393002091962376),(1554,10330568524683177787400),(1555,1720444885033271358),(1557,842270998464348323),(1558,842269898952695948),(1559,131403183644834),(1560,107598235323386772274356229),(1561,140203907670182),(1562,13577312604388730871856),(1564,15385147558010427047996),(1565,1531274456680013844),(1567,107598235323379625314517013),(1569,633902378027427675967910707373),(1570,9445881516150924902576),(1571,9445818464105129156753),(1572,463042169349179571497212215443),(1573,995415926924337330),(1574,1711437685778513980),(1576,1126035160867070115),(1577,9408924974309784903863),(1579,37783433282889047305846804),(1580,77078245480485829981429950),(1581,995408229403304106),(1582,9445881518899032973502),(1583,77076953929147253691629712),(1584,1067482317055287474),(1585,1126004372998037667),(1587,9408965512754617630815),(1588,1085496714625130659),(1590,89464348038150891455676424),(1592,12617996332616766644249),(1593,114860497212360430753120276),(1594,13208364209366676987945),(1595,13208440776058035019814),(1596,8855234388183685071007),(1600,1720444880603570199),(1601,1876180),(1602,140754468700379),(1603,13577312600539970150445),(1604,89464347821972611783745544),(1605,3023145),(1606,10957874945921974403120),(1607,111225344855152482161369129),(1608,38385571736276898901295112),(1609,16624242828369326241873924),(1610,111225861386506195044180016),(1611,146090526637718666236546646020),(1612,13208332683067693391913),(1613,1153060607928541310),(1615,12101573072442370629657),(1616,767561209928672056132652630020),(1617,10330559522981749661718),(1620,2150123602706401580692780295102491),(1622,1507475),(1623,184),(1624,4169419077552741523481),(1625,2629947),(1626,8707854109071897624645),(1627,137455463973027),(1628,1531277205727518740),(1629,34155733455305280319725593),(1631,66498963696978244198965388),(1632,32038231518424479794610180),(1633,33549388792942766262992900),(1634,12101519022649772417032),(1635,13134590746069945851940),(1636,34156065550755547924774942),(1638,1481701871268839432),(1639,179),(1641,13134590742770135441444),(1642,10872922261),(1643,1507485),(1644,1507349),(1645,38387896287255459245973545),(1647,2056340),(1648,1531274456545304595),(1649,4685950429615417335854),(1650,742796666782169733297973993489),(1651,15237393441090730926099),(1652,72237302682620305099563049),(1653,89464347758918368374235141),(1654,124825391170226766032961571),(1655,9445746397711977652305),(1657,15680808885093716000816),(1658,1837526928593756245),(1659,13134550210374361849892),(1661,14093884491596093177915),(1662,14093884482798926389303),(1663,12544222866021097381913),(1664,37782916796561984982482973),(1665,28412966863725374375903252),(1666,34155733455305280453943321),(1667,1008892082800304153),(1668,963857191877664917),(1670,1080995318115123374),(1672,107598382910851810972770345),(1673,11806479210458210877469),(1674,3726679198785180246041),(1675,11843372712350867529757),(1681,777463219122592087540249108499),(1683,11806488200064876650521),(1684,13577312604388260708393),(1685,141304359002208),(1686,141304223744096),(1687,9445818439364708327584),(1690,15237582596125317390363),(1691,1080969475564830879),(1693,1212563),(1694,973128469445687188618243383332),(1695,973123633299601293490476187666),(1696,1720444884227678255),(1697,37783433323428041223274537),(1698,28713242729567838944813060),(1699,1720444884831445023),(1700,124826276785104381853261853),(1703,1139548160047939757),(1704,11806208974139200757801),(1705,11806208974139200626713),(1707,118789506040538483139428372),(1708,11946705049),(1709,105564391800980),(1711,106115154460820),(1712,12953510036),(1714,11806208974138462412817),(1716,11806353092076257107997),(1717,12987016787981905403921),(1718,11437553339481406758953),(1719,10847144912193109418021),(1720,10330469437794794242065),(1721,13134568226422339739683),(1722,1765480877145907216),(1723,10330361344806667583505),(1724,77380144799411771899748512),(1725,89464347776934416151093256),(1726,9445872513900143747292),(1728,19647332181193240051105812),(1729,1396148323769114649),(1730,148),(1734,10920940892388331905032),(1735,89464348029139843910148101),(1736,15237560097920202006563),(1737,3300891446511098657377077607645892431837339656),(1738,1783461189653897241),(1740,8052849504587070771455789512204306),(1741,1153054008711504032),(1742,1261025489527668753),(1743,1396185707433091110),(1744,11806425149670160572433),(1745,14020088513050473832525),(1746,427414925790639929054041973843213276119063),(1747,14093884496544566960190),(1748,10330613560679854186504),(1749,11806208974137992618001),(1750,1531274456948449348),(1751,141300197744788),(1752,14093884496544365240375),(1753,11437445230550361497641),(1754,126034354072502717410123781),(1755,130857387352227),(1757,11806353092076122800153),(1758,96717644530287597777657881),(1759,9076798001593969074199),(1760,3726688208735562776580),(1761,9445881518900375281886),(1762,13134568228071808999492),(1763,10330325317109160247304),(1764,1711436583582261277),(1765,14056905430107817541668),(1769,13134563722822712401961),(1770,309521886228190317278174355481),(1772,1711493760871776316),(1773,1715922041267847188),(1774,137455463973011),(1775,4685981958108927680553),(1776,127246231402704786892169284),(1778,309521886043808459780023418888),(1779,4685909891718796730393),(1780,7464206541237527728241128952430622),(1781,37783101264013717127012377),(1782,703177749821822150881258446868),(1783,31435465893740974772355080),(1785,37783433354953238614933524),(1786,1286291),(1787,28412966877252667945926681),(1788,309521886228275893918706802729),(1789,562999986905186364),(1790,10330559522982555000857),(1791,3501383072076922298810711849723603158101622802),(1793,2535603290470878943056946704973884),(1794,107606942218116410311876649),(1795,107599010100150317097525289),(1796,9445818439364708245664),(1797,1115653860228999157785186401443844),(1801,309521885896220999688657412137),(1802,2892057),(1803,309521886228302930912586727472),(1804,314474553079809162984064254000),(1805,544759510605722338771168632977),(1806,37782916774043986845630496),(1807,77078097811945552831226054),(1809,102814874484780),(1810,32644797613767974040477737),(1811,216057726263300),(1812,4169428086949006385193),(1813,26295833830209098598187012),(1814,1499315),(1818,10330361346456203501573),(1819,8412706208291128754380),(1820,2941239),(1821,819743653069250706),(1822,3166831054731319291781066349023288816226664452),(1823,10330568524683647590420),(1824,128654404575399),(1825,1126004372997906579),(1826,32644723786275774760517652),(1827,9445881521099733590183),(1828,37783433354955438108090404),(1829,3023169),(1830,11806353092076257116191),(1831,11806353092076122857503),(1832,1715938534814793778),(1834,1507476),(1835,160951247718107398530203254788),(1836,633901773896604304574244364498),(1837,1026939476592181396),(1838,37783433251352851240919062),(1840,279807093712985200343967465501),(1842,1139539363686490316),(1843,255035295425001064963810598944),(1844,84628386433217747979804692),(1845,1126035161202991282),(1846,487303126885849985664835592086817492566020),(1848,92919873732657),(1849,37782068178780597851987990),(1850,13171484201777543544857),(1851,267426484283635825972804730948),(1852,32644797613773472068378665),(1853,1876053),(1854,2793783),(1855,16624574865259053319356424),(1856,140754468831467),(1857,137451705688218),(1858,16980517089),(1859,102761830983068565259853837),(1860,12987016787981905428497),(1861,990910679573217433),(1862,111225344864159682825420845),(1863,13577312605487772336169),(1864,10920940892388331929625),(1865,13208364209916567371863),(1866,767547911855336759653988171780),(1867,42540468498610614773886383721947652254),(1869,9445872513899808170189),(1870,84936484700441589330911252),(1871,103374594981762692249215001),(1873,124825649627337670324174870),(1874,314474553079773130338285092889),(1877,990910679707459780),(1878,2335001),(1880,22971287808256118655918084),(1881,572008833682432038),(1883,609131789255712101706524459157),(1884,1585329197751713824),(1885,16980418772),(1886,272378244514564324466885058585),(1888,11806479192865823391789),(1891,14295695513),(1892,1153060609606901989),(1893,12101573075742046683144),(1896,12987070831177568067609),(1899,38387564236874176417480720),(1900,1711436585461702716),(1902,1711436585126092892),(1903,940942028867007175288410570820),(1904,32040113316027771239383056),(1905,4612122917624860950588),(1906,11806353092076122742801),(1907,6490633545776634918178734066819117),(1909,1711436583984922653),(1910,314473646385435442613838135344),(1911,14500536988059312504836),(1912,14646867932857311076356),(1914,1769961385082691605),(1915,39553047817450271870737572210018496954477479788548),(1919,1540287703248707606),(1921,77380587633869977913401562),(1922,2535571101913720717392102952157188),(1924,860287595661549730),(1926,12987070831177568526368),(1927,106390084249006641368277017),(1928,12544736298369857265684),(1929,3837386685925653004313),(1930,562187348295793579882683085095202246246438),(1931,4990007617582793537179848369430674),(1932,1589788262325731336),(1933,16624242828372074685399044),(1934,3023129),(1937,1040434329870999715),(1938,14757962764753532796958),(1939,1711436585058664493),(1940,1261096408027660296),(1941,14020088505352483135548),(1942,126035128867282861846724668),(1943,1153054011731345489),(1944,9445881521099398504607),(1945,9408965510005838848215),(1946,14228693133),(1947,106114550341789),(1948,968374536876777616),(1949,132504104542374),(1950,72844643613306031269232780),(1951,1139548160853123229),(1952,13208337187768711389231),(1953,9408852906269715611846),(1954,119696643086575925438324768),(1955,140754468831325),(1956,16577388646),(1958,1711436585059000380),(1959,15385147566806989971476),(1960,777463219196379063835288641562),(1961,1139543212782469324),(1962,139104396091610),(1963,139104127590618),(1969,9445881518899301408958),(1971,463918594066292761),(1972,26296534919090384597655577),(1973,38388006967746293205270566),(1974,12282380457),(1975,970660447901533819813868453904),(1976,37783433377474536360345636),(1977,9445602263284059660464),(1978,14295515285),(1979,990910679573217442),(1980,37782953708078273866743824),(1981,14093884491596093153335),(1983,140754468946013),(1984,101167284011036),(1985,139100973129882),(1986,1531349777387282517),(1987,9445818447612454936752),(1989,1661896990164615260),(1990,1720444883154198590),(1993,37783101313559910164963353),(1994,37782916823603376439337020),(1995,75566165760667020611002522),(1996,75566940505900969258008722),(1997,309521886043731894736724926489),(1998,36875853451942889156657174),(1999,1507481),(2000,3911164656671443402770),(2001,12101532540045589880840),(2006,1585320401322909713),(2007,999917328065290387),(2009,1022575348745992497062811754541),(2010,1878069771338743868),(2012,12544240887016877957145),(2013,609131183870347988869542273176),(2014,13245334264205453803579),(2015,9076667381809868628134),(2016,1035949974515802274),(2017,14160674900),(2018,12581071305526047293465),(2020,37783101263999972292141081),(2021,13171538285659498971196),(2022,1153060609606901933),(2023,16175161573),(2024,9224430485583491866778),(2025,3837359654980026548241),(2027,302086991478316143573624832025),(2028,89464680079549716725309476),(2029,126455314186407),(2030,8117409654633701548180),(2033,1139543211641413805),(2034,139104396026052),(2035,66498742336049359281422377),(2036,2398346971949840908305),(2037,106114818744473),(2038,135802639327385),(2040,1531321735545765956),(2041,63140865323836139482021928706895093790),(2043,17114816570),(2044,77380661402821417538936887),(2045,14056887384918955704345),(2046,309521885859327511541238308905),(2047,25993897577256564964868112),(2049,14295720093),(2050,12349366420),(2051,1153060609606951147),(2052,986392784549593245),(2054,309521885896220996391800373293),(2055,10330361346455935041553),(2056,10330613552982870114321),(2057,1720444884831944751),(2058,120960574849172),(2059,12544348973407935168532),(2061,107606942218118060183298068),(2063,62870636630567371377090700),(2064,9076834034239615418518),(2065,1130529965207117974),(2066,1153054011731583152),(2067,8707786537483153784989),(2068,1139536614504374429),(2069,12550865044),(2070,141295700803680),(2071,140754468946125),(2072,107599010140684363212816420),(2074,12953542825),(2075,12550856873),(2079,107599010140682712871411717),(2080,117110941868189),(2082,12282175516),(2083,11437445230550092947478),(2084,9445746397716005126177),(2085,11806353092076055748637),(2086,11275214953),(2087,1499289),(2091,124825317342716425280978979),(2092,37783433377473436244942930),(2095,139104060407995),(2096,139104999022685),(2097,141300197744827),(2098,96718677764131256136867865),(2099,14020088513050473627693),(2100,7221379652282848085258394403438617),(2101,6287683165649424736570880326500356),(2102,1126002722790989887),(2103,12953264276),(2104,12953297049),(2105,792728653582663789),(2106,14020088508100255383581),(2107,11806425149670295044137),(2108,127006882062499),(2109,11437229051169701388310),(2110,14020088508101262155836),(2111,11806425167262682415121),(2114,14647102133782165250066),(2115,121504357056540),(2116,1153054011731607661),(2118,107598567396306946577735716),(2119,125908310073485),(2122,12581233460404688822340),(2123,139103926198485),(2125,140754468741164),(2128,97867944738962),(2129,990910679572709445),(2130,56220954281838906400981132),(2131,32039854976018154646650896),(2132,96718234970215894344900633),(2133,1261089811427696662),(2134,10330460425648139870216),(2135,9076834034239682568402),(2136,1148550412170936464),(2137,77380661420846271476195472),(2138,128657156366540),(2139,9408979025752724644060),(2140,140201826934967),(2141,9408965510005369086167),(2142,1153060609606893781),(2143,125908377247917),(2144,1053968221517553861),(2145,9224371956933029716122),(2146,1148555909394112725),(2147,1148520721598955670),(2148,140204713058524),(2149,1085497818029531354),(2150,139103993372868),(2151,38084668482993489803853840),(2152,1148547113099509926),(2153,9408979023553500029150),(2154,77380661402828025347276990),(2156,1062978170289602773),(2157,117108257234972),(2159,13577312605487772475433),(2160,1589806406616612896),(2161,71027970998599562123657232),(2162,1153061705090981983),(2163,1153061708313092311),(2164,140203907670230),(2166,9445818464107209826449),(2167,1153054011731837073),(2169,89070979195029),(2170,201762665545732),(2172,11806425149670160785455),(2173,102258943975479),(2174,139103926198300),(2176,77380587633869978181869792),(2177,1148548761561784510),(2178,132507057823962),(2179,106114550341785),(2180,1148522371134759059),(2181,75566940379785334338379926),(2182,940872212109508208661860032542),(2186,140754468831419),(2188,10872889493),(2189,8389140541),(2191,4685981958111746170921),(2193,1384472),(2194,76776124724053316537417901),(2196,327704),(2202,76776124724056065585152192),(2206,12618144956902162448406),(2207,13134644787066249257001),(2210,12617996332616565383199),(2211,97867676278827),(2213,1873554624288948232),(2214,2023572),(2217,9335106469518751998149),(2221,139104731414715),(2222,11806479192865823367209),(2226,8412706208291262996684),(2228,16175112236),(2234,1139548159443837101),(2235,1139548158436941981),(2237,12987016787981436035104),(2238,554663938573722397459699089564),(2240,42540427933784759448543389433671860380),(2241,10404346509172259651611),(2242,140754468700347),(2244,108202919607636519910105135),(2246,1499284),(2250,21)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x421c540876b2249 0x6bc4ed80191386 0x1f04212815113d6 0x27ec00087a50042) (w 0x2794284824500ca 0x6605081571546 0xda484b85252199 0x1ce3cb8351226a)) (q (w 0x162457085230cad 0x338c46e86191eae 0xb5408c85d70d32 0xea41d587cb0f92) (w 0x2a9c48489471b3e 0x237c4738a4b1192 0x1e2c1a183c11a4e 0x28040bc807313d6))) (q (q (w 0x2a8c4f283e70032 0x6e4050815709f6 0x1f04212806513f6 0x600280010042) (w 0x2b1a002c77f10cd 0x1840ac40199b56 0x3542ee81828043 0x196189816e80c3)) (q (w 0xde4112822317ed 0xe4c5d6407386ee 0x1b3c73240a1869e 0x55e2c88dac82a3) (w 0x19320bcc79f1fa1 0x55c6e086511e0a 0x1eec81781508307 0x6be3fb87970f72)))) (q (q (q (w 0x6f61a4827716a1 0x2772116cdc10ca1 0x168c83e42358f06 0x1e04256881485d3) (w 0x8d43d687b11872 0x4424125438194c6 0x92e50789db1386 0x8d45a281fb1461)) (q (w 0x35c45c88daa87c3 0x41ec824a87d3 0x25c2558ac687d7 0x1e0c2c888528823) (w 0x168c36187b0883f 0x123611a8f4d158e 0x125e58689411e19 0x12ae72e87571ce5))) (q (q (w 0x19c00584b31c79 0x20ac43b810502b2 0x28843d88bf91236 0x38f2256c5a7015a) (w 0x1464033800b095e 0x21dc48a810502b2 0x12b44cf89991056 0x2882256c5a7015a)) (q (w 0x238451d8a6317f2 0x2b425684c7886e 0x1df474144ad8b4e 0x298c0a98a210232) (w 0xfaa27ac5a710e6 0x2b427a4503895a 0x140c16884368a43 0xf641f5852111c2))))) (q (q (q (q (w 0x1f843ba89de87d7 0x1084281c7f11e66 0x140c4e94421925e 0x279a210c421139a) (w 0x140e3ce89d7206e 0x3bd4713864310fd 0xda2285c0af0a16 0x14ce0f58521936e)) (q (w 0x153c15d800d17ee 0x3613880ff020a 0x241c14b87810a16 0x16441a883d9076a) (w 0x142e42088390b46 0x142c29ac79d141d 0x266441588ad0a17 0x16442d18ff3133e))) (q (q (w 0xfac168830b0002 0x28d4006453787ca 0x2032006c8ad1056 0x46467388390a66) (w 0xd441ec8535076e 0x2bc06d45559326 0x24544cf800d0aaa 0xf6429a83b51332)) (q (w 0x7dc1bd400d86a2 0x107c14b800c81b7 0xedc49e81190bd6 0xd441ec85351082) (w 0x1dcc4fb400d933a 0x282a2aac7e903ef 0x155635485550e9a 0x34420823505d9)))) (q (q (q (w 0x26040f882ba85db 0x389c0f58c2f0aaa 0x13c40578ef51d62 0x17b424a8cb90f06) (w 0x20e42eb84cd127a 0x251c78686191082 0x26644ce88ad122a 0x9c414e83d9133e)) (q (w 0x125636487b083e3 0xed22aac2351fe6 0x341a883d903e2 0x11f4081400d8a6a) (w 0x13bc06a853f0a22 0x24744158915001a 0x15544c9899f1332 0xbe400083e50a6e))) (q (q (w 0xfac168830b061a 0x7c61a88520801b 0x14de60a80a310c9 0xaea2d5c2dd1461) (w 0x14542d580110026 0x1eac3ac87571092 0x28c22d5cf270146 0x5c28a881709e6)) (q (w 0x138c265808708aa 0x40240ae815b0946 0x1a940f5805b018e 0xab42108c2f05de) (w 0x28ec2d586a9054e 0x3fc42e885f114e 0xbe414e850901e6 0x28c1da82710232)))))) (q (q (q (q (q (w 0x3c9c1a883b7012a 0x60460a853713f6 0x14d450788d902e6 0x16242cc85910b46) (w 0x1086168839f07b2 0x1d5c3548cb50a2d 0x28ec53187ad0f62 0x21c00b80fb10be)) (q (w 0x5740ad84a309c6 0xa54063805b025a 0x2dcc04a80090522 0x30540b981810146) (w 0x27ec1db83b511b2 0xf6428480f30a6a 0x3c320aec351073e 0x138e4ce8947219e))) (q (q (w 0x199c150822907c1 0x25ac385848908fa 0x40c14b890b111e 0x2bc528882b1872) (w 0x24fc4a58941014e 0x6040c28f0f092e 0x15543aa86c9054e 0x8d479387ad0f62)) (q (w 0x4210815d09c6 0xc2c18682f9073e 0x341f5830505a2 0x7f486389e482bb) (w 0x283c60a80950012 0x14d41db83b50132 0x574298809586a2 0xf6400080f3001a)))) (q (q (q (w 0x26609289c2801b 0x142c02e815d80b6 0x7c414883b710c2 0xd441ec8535076a) (w 0x145c00982b283fb 0x1d5c51880af006a 0x38743d682ed0d92 0x339c0f881eb03fa)) (q (w 0xedc1da811904e2 0x237c1a883d90a6a 0x8d451d88a711c6 0x10dc4708a631e4e) (w 0xf8c00083eb001a 0xe04792401387ca 0xf9400985991e1a 0x8d447389470002))) (q (q (w 0x3421b88e114c6 0x2548168b368027 0x3c920feca0f13f6 0x16647868381030a) (w 0x4c28181fd0453 0x251c1ec800101e6 0x2384531823511ce 0xe02009c00d086e)) (q (w 0x24cc49b890b0b46 0x2541f28c710bd2 0x8d41ec800101e6 0x2c3204ac53114c6) (w 0xd440098095146a 0x298c79388df123a 0xfac006843711c2 0xacc10181928027))))) (q (q (q (q (w 0x25641a801d0082 0x40b40c9cb3713ed 0x14d44fd8a0f0543 0x411483d90002) (w 0x298c11a88e7128e 0x8a6006843711c2 0x304c49b80230771 0xf9463880d50bd2)) (q (w 0x237c48e800107c6 0x25448342b3886e 0x14402783fa812b 0x241c04a88db009f) (w 0xe7c1ec83b504e2 0x1b2470e405186a2 0x14d402840958b46 0x218445380010566))) (q (q (w 0x298c793823511c6 0x3404a843711c2 0x146114801307d6 0x206401484851b19) (w 0x18646708c39052e 0x7402885990e42 0x22544308a3b0026 0x8d4473894711c6)) (q (w 0x3421b88e114c6 0x28d4082401387d6 0x9c415c854f00a3 0x3162114c351076a) (w 0xace4fd89f70ee6 0x21841f183e50451 0x238445383d911c6 0x13c0204229886e)))) (q (q (q (w 0x241c027c83511b6 0xad4007839f0452 0xf641da82710572 0x10dc47088a706a2) (w 0x126c2f442298002 0xbb600083e518e2 0xad4483800f009d 0xf641da82710572)) (q (w 0x8a2027c351073e 0x4c35f87ab0efa 0x298c11a8f27012a 0xfac006843711c2) (w 0x21a42c58918801b 0x5640be82ad1072 0x2b44cf887702a6 0x12aa009c2d10b4e))) (q (q (w 0xe7c00985550302 0xb44185800d0b4e 0x169c05684c707d6 0x1214399400d801a) (w 0xad2009c2df0e6e 0x22b440882b9001e 0x2564c9899f19ce 0x8d479389e10f61)) (q (w 0x107c4ce417d812a 0x7ac0be8297046a 0xed40f8811904e2 0x17ac1a88535076e) (w 0xaa442083b9126e 0x6e40da81a31b2a 0x41ea0bec0010356 0xaa400780951c4e))))))) (q (q (q (q (q (q (w 0x22b415c82b51b2a 0x2564c9899f1496 0x3c9c3d885a3158d 0x6d40d18095046a) (w 0x389c06d8980812b 0x1e0c2c880af1dea 0x31c417682e10552 0x292c48e882b122a)) (q (w 0x6d44c9899f1332 0x35427783e30372 0x36c11a8ac681b7 0x9c404a86c90d6a) (w 0xd441db83b50232 0x429a81b50346 0x10ac1f1817d01aa 0x1a7204ac3d9001a))) (q (q (w 0x23fc10987810c86 0x23ac2f5841f20d2 0x104419882f1106 0xad439b800f0952) (w 0x24544a888bb0572 0x26644cd899d115a 0xb7c35f8993133e 0x3c02040db85ae)) (q (w 0x3fc20bec2b9056a 0x229c48a89750026 0x1d5c417817d1152 0x3c9c17487ab11fe) (w 0xb5c08c80db046a 0xd441cf88d9076e 0xf6429a81fd0d7e 0x3d429d40db81e6)))) (q (q (q (w 0x37ec579847f0bd2 0x10441788eb0026 0x1cdc399800f0952 0x245445d82b9056a) (w 0x26644cd891d115a 0x13bc35f8993133e 0x1cca007c2d705be 0x25d429c873708fe)) (q (w 0x17a445288a7123a 0x205441a893702fa 0xba416b82df120e 0x236400782351e4e) (w 0x7f435f80db09de 0x40798535012a 0x68c0d5839f07b2 0x3421581b9036a))) (q (q (w 0x40247218f98801f 0xa844fd40138f3a 0x606347873281b7 0x36e4cd88bb01b6) (w 0x5f445389750301 0x3c9c1748907106a 0xa8435f80db046a 0xb7c1ec89fb141e)) (q (w 0x14d41cf88d905ae 0x33c014810081b7 0x1044198811014e 0x168c25785108303) (w 0xad410482030302 0x20ac45689150572 0x606277899f1332 0x3e4579847b04bd))))) (q (q (q (q (w 0x245429e853901ea 0x22a42f4891d112a 0x242c0278933114a 0x8d479387b10b46) (w 0xb5c16d84ef0302 0x13e29a839f11b2 0x13c35486c50a8d 0x4007809501b6)) (q (w 0x6e40da81a30356 0x6ac4e4800d0856 0x168c24a400d801a 0x36517800c801f) (w 0x30ea027c09f2171 0x169c150815310ea 0x2564e189fb015a 0x27948638c531c81))) (q (q (w 0xef473980c901aa 0x254150811909de 0x44e189fb140e 0x4e1a88012812b) (w 0x128c2e18047197d 0x1c5c38781c500b6 0x36e04789d4808f 0xacc37a87330d1e)) (q (w 0x26dc1b540f98a62 0x27545f383910303 0x9dc77a841083e3 0x28120fec78504f2) (w 0x41341a7840f0d06 0x1eac4cd88bb0e66 0xa8437a86bf061a 0x276c30485310566)))) (q (q (q (w 0x8a62b086368427 0xb463d58aaf01f1 0xb44354865913a1 0x36c15087f10626) (w 0x1e940008531166e 0x17e402342d18c12 0x281c3f187e11ec6 0x7c2023c609205a)) (q (w 0x27fc32c41f18276 0x2b1a170c68b1402 0x28c176c3e9012e 0xf8635e86ad06d2) (w 0xa405d80af1ded 0x2ee18987ab133e 0x1a2c5008f8506d1 0x1eac4cc89150176))) (q (q (w 0x11c0f880bb87c2 0x407982d113ee 0xd3c4f587850786 0x3bfa0f8c9e50eea) (w 0x23c1c489f70192 0x28143ba834f0722 0x24072805a811f 0xb2c11f8045071a)) (q (w 0x20944ed881103d6 0x2754772801d1b7a 0x1d0c3898717011e 0x24544038ce10e7a) (w 0x1fa448e88e91056 0x264c4cf89990fc6 0x166455987ad0bae 0x10940f889fb0372)))))) (q (q (q (q (q (w 0x27ac3c283c30f4a 0x23e4f28775069e 0xcac34f86a50589 0xe441188c5f0e3e) (w 0x1c9c54d89d5081e 0x182415082130566 0x265a072c9f7069e 0x125c30c85ed00c6)) (q (w 0xcc08f80e513f6 0x251c0ac81531876 0x26744748877122a 0x37242d3899f1332) (w 0x23c4e181ab015a 0x1e141e1800113ca 0xf7c1ee83d913d6 0x23e00689eb07b6))) (q (q (w 0x23c072c001141d 0x1f842fc90b0811f 0x202a0f8c7f10fc6 0x2fac7fd86f71ade) (w 0x267c44d86ad1c2e 0x27ac1ed89e48427 0x3f02162c00d0463 0x103c3b18b9f0bea)) (q (w 0xd9a168c3910ed6 0x23a195cbef136e 0xb461ec82c505a2 0xe444fb84ef0655) (w 0x2e7c00689eb05a2 0x23c3b587630722 0x2eda168c3d9058a 0x28c4df8b0d10be)))) (q (q (q (w 0x32416884ab06ce 0x1d8c1c88b9f0712 0xb1400689eb0786 0xb46047876b07b2) (w 0x2982195c5f52045 0x270a1f4c1c50b86 0x32479c83e90956 0x1f9438987170656)) (q (w 0x1e6c2518a07205a 0x17d430480010f32 0x8d476c801887d7 0x224c44a8a6311c6) (w 0x85c3478e908033 0xfee3b1876b071a 0x84c10d8ef505d9 0xf6c1ef86851ff6))) (q (q (w 0x365444482a91baa 0x1eac4cf88e9086e 0x84e1ee83c30626 0x1d8c3b5868f096d) (w 0x267c41582130626 0x18243b583e10f56 0x128c25280190efa 0xf641f5879b0f32)) (q (w 0x23c16282d113aa 0x27ac1e183dd07be 0x1b8c8134019801a 0x84e17c830513b6) (w 0x16c14b805d1081 0x1d3c19082e513b6 0x128c27085f90fa6 0xbb6354879b0f32))))) (q (q (q (q (w 0x1f9431987170389 0x10dc0ce822887c3 0x1424079899f11d2 0x270c2e184e10786) (w 0x128c4fb84ef17de 0x1eaa114c79b0f32 0x84c114823505da 0x128c1e1877d172e)) (q (w 0x2fbc4e1879b0f32 0x84e4fb84ef13d6 0x1d3c114c6e313b5 0x5a2176c2f9060a) (w 0x12340ce8a010992 0x23a45318dab086e 0xbb45a98927123e 0xe340648b951a12))) (q (q (w 0x175c2fc87d30426 0x2fbc4e185c307c2 0x281c81684ef09c2 0x3cc25189f713aa) (w 0xf0c3cc879b0ec6 0x18243b5800113d6 0x84e4ff89da82d3 0x1dac4fb80bb13a9)) (q (w 0x5a41e1877d0ec6 0xf7c16282d10032 0x3404789eb07ba 0x14cc408401987b2) (w 0x746708f45095a 0x24544a38dbb1b7a 0x26644ce88e91056 0x6e42cc87ad133e)))) (q (q (q (w 0x1df43b589fb13aa 0x27ac1ee83c3011e 0x3600c82d1001a 0x6627085c307c1) (w 0x18b2047c7f10bea 0x42243d540bb8ac2 0x40068a0e82d3 0x128c2528ac6801b)) (q (w 0x19bc2418668858b 0x270c04784a285a3 0x1e643cd8a0713ee 0x1394199892a811f) (w 0x1e443ce89ec8667 0x1ee40a890c887c3 0x2cdc4fc89f5205e 0x40ba0a8c3e11412))) (q (q (w 0x45f21f5ca0d0fd6 0x28343f58b2b181a 0xf64284835107d6 0x5441f089eb001a) (w 0x54650383d9001a 0x128a1f5c00d1419 0x1f842fd870f205e 0x54a207c7eb0fc6)) (q (w 0x1fb450644118b36 0xf6400683e1166e 0xed43518e64883f 0x1fb481787b90f76) (w 0x107c210c35113f2 0x107e00683e107b2 0x129415c854f0209 0x128c60788a710c2)))))))) (q (q (q (q (q (q (q (w 0x2dcc47088e3052a 0x42a418680a3136e 0x92c8048c15024a 0xed41388f831386) (w 0x25045e3442b86a2 0x2b42cd841110e6 0x27941f183e50856 0x3e0c08c800113f6)) (q (w 0x341f0841f07b2 0x27ea1f0c15107d6 0xf8620f83e10372 0x27ec215ccbb13a9) (w 0xf8420f83511eda 0x33b20a8c9eb02a2 0x281a1f0c2030436 0x45e48773081e))) (q (q (w 0x175c7bf8612881f 0x82c12c441f8fc6 0x2a8c215447b8d16 0x45e48b3913f6) (w 0x128a207c40f13ca 0x1f8462e847f8e1e 0x120e3f58f3f2192 0x5441ec83db081d)) (q (w 0x1fb464d415187d6 0x5460a889f6881f 0x27aa242c0d513c9 0x26e44e083db035e) (w 0x6ac0568d02835f 0x326c2eb81af0913 0x2f2427787ed0fc6 0x3d520d7c3d90002)))) (q (q (q (w 0x1fac86487b90b72 0xf6c00989ea891b 0xf64284848d13c6 0x2b44e140139792) (w 0x1fac3f185d71a06 0x45e484ef07b2 0x6bc0098d07140e 0x4322009c5310002)) (q (w 0x27ac6068e852302 0x279450383db0fd6 0x142424280130ece 0x4e0008bc907b2) (w 0x1c3b7857d0a0d 0x2c5c3f18e47047e 0xe3450383910fd6 0x6be1a787750712))) (q (q (w 0x1f8c4e185d70911 0x2f2427787eb0906 0x32450380010eea 0xf642848013035e) (w 0x4e0008bc90a62 0xed481786a50945 0x27ac1a88f830b02 0x1f841ec89e507b6)) (q (w 0x45e483d90fc6 0x312c35184a2835f 0xed481787bb0f72 0x1d9c4f283db13d6) (w 0x45e483d9035e 0x328c7568410835f 0xae211fc1b9015a 0x238460988a70a9e))))) (q (q (q (q (w 0x1aa44ed90a9061a 0x128c82f84a522ee 0x12264e181b91306 0x122424ac2950a41) (w 0x9c411f89c32012 0xd447c183b50232 0xf6c1f183e513d6 0x6bc3f689e513f6)) (q (w 0x45e483d9090a 0x1a7c4c141af8026 0x128a11fc7bb0f72 0x121681787b90d3e) (w 0x1212244c9770e69 0x45e487e11ec6 0x36ec55a841e892f 0x1f8411f89c30356))) (q (q (w 0x125a11fc0011792 0x8fc4fd841f8eea 0x6bc1ec80650eea 0xe44215423f8026) (w 0xd3c3ba80c90712 0x6bc11f87ed13f6 0x184a24bc3d90026 0x126e2c4898321c6)) (q (w 0x218424b8a3501fd 0x27ec0dc8dbb11c6 0xd3c032823f0fda 0x2ea009c013035e) (w 0xbbc38f40bb8e7e 0x7547c141af8d4a 0x1eec62e848483ab 0x4c1f5423f8fc2)))) (q (q (q (w 0x15243b7401382a2 0x13c1db4151a216 0x26f41e089e8809f 0x1fb459c8c9b0842) (w 0x2ba428a44219792 0x2fdc1078467056e 0x125e08280ff0a9e 0x217c6738a3b1a7d)) (q (w 0x280441c849710ba 0x3d5c02e84ed094a 0x303c02d915b0946 0x7ac14882950f7a) (w 0x3054051800902be 0x464804813b0496 0xed41388f83024a 0xf8c1f28bc906a2))) (q (q (w 0x44241ec800113ca 0x4c1f58429084e 0x418430c424b87b2 0x27aa24bc4dd16ba) (w 0x442a0fbc1f70496 0x33cc3f4424b8192 0x3fc0a88c0f10c6 0x3e0c051800902be)) (q (w 0x120c50380db0d1e 0x92c3ba834f2212 0xda488487750012 0x10a421383d9069e) (w 0x7dc00083eb1792 0xfac28481d50026 0x27ac0fb877507b2 0x1a2c8148a0082a3)))))) (q (q (q (q (q (w 0x17ec86141d585c2 0x1ef40018a0302b6 0x3db41b48cd502ca 0x142407989f713b6) (w 0x45e4800d13ca 0xe7c1df83db199e 0xe00983eb02a2 0x27ac7c18baf06d1)) (q (w 0xfac0a8c50901e6 0x26e20fbc00307b2 0x7dc125c3c107b6 0x27520fbc0030026) (w 0x270c5038f6d180a 0x1fac006842113f6 0x45e48775047e 0xfac00181f707b2))) (q (q (w 0x92c4f5400d8026 0xc0068351069e 0x1bd463340038026 0x280433e8de8801b) (w 0x17644318f571176 0x340c5db87bd181e 0x3541b480a302be 0x1dc44f28a0507ca)) (q (w 0x402404f915b0eea 0x10a421385091f06 0x27ec00184ef0a62 0x2f242468a07081e) (w 0x41ec801307d6 0x1624744849a813f 0x85c82b894c82bf 0x38ac1c68d73040a)))) (q (q (q (w 0x745db81f78192 0x1bec0fb8842847f 0x217442f869d1b6a 0x13bc563863b047e) (w 0x125c78e825283ef 0x28c66a81eb03ee 0x2804251856706d2 0x1ef46a786a90dae)) (q (w 0x2f248bb917b02be 0x57e55189d50002 0x1a4467a84ef146d 0xda4051823e83ef) (w 0x40a43de8a010d52 0x21040fb84a31306 0x226c51d8d930046 0x57c4a589411056))) (q (q (w 0x45dc3ba89d503aa 0xf6c4ed89e51546 0xefc1d083dd07be 0x27ac1d283a70746) (w 0x27ec2468a07013e 0x2f240018429084e 0xfac009840f07b2 0x4fc4fd40038002)) (q (w 0xf2c3f6909a813f 0x54209fc9c313f6 0xf6400189c30782 0x8c2001c3eb0026) (w 0xe001834f06a2 0x54c0ac805f08c5 0x6ac41588771946 0x2f243dc4013815a))))) (q (q (q (q (w 0x20ac009810480bf 0x2b40a94013815a 0xc07241518356 0x283458689fa8007) (w 0x27ec2eb8f0c82bf 0x27dc3b98b370fc6 0x10c44738947141a 0x7de59b89fa83ab)) (q (w 0x8c600782352219 0x7540dc81f713ed 0x1740be41d58006 0xbbc18686bf00b6) (w 0x7de13882b3205a 0x2d142f6817506f1 0x20d40fb85991e1e 0x3c9c48589071266))) (q (q (w 0x28344ed800f046a 0x292c4538a63128e 0x446f88e111ce 0xc34816400f8006) (w 0x8d452741f793b6 0x6e40fb423f85d2 0x7540078431085e 0xed44ec80030002)) (q (w 0xd441db81251c86 0x11fa007c9c313ca 0x71453085b307d2 0x1ec4677873683ab) (w 0x23844728a631176 0x272418686bf085e 0x1f7c37a81d5140e 0x1dcc4e185f5038a)))) (q (q (q (w 0x3442f641d593ee 0x251c1bc89371e1e 0x23844738a4b0702 0x10c43ac878311be) (w 0x7de0dc859914ce 0xc00081d513f6 0x75620a8a0d1676 0x128c125c5c31af1)) (q (w 0x2792159c7df0e1e 0x34485341d583aa 0x20d41bc837702fa 0x3b643d589070eb2) (w 0x229c531823505d2 0x10bc46f88e11496 0x1744e4830d0d7e 0xc000902d1676))) (q (q (w 0x7da170c9e50c12 0x27944fd80030002 0x3c0ea8a0d05c2 0x7562628632801f) (w 0x3e7fb800f13d5 0x37fc6d280a701fd 0x8d43d587ad0962 0x238c4648a6310c2)) (q (w 0xc21888df11c2 0xb0c4ed41f78f0a 0x21a48c181fd05c3 0xea413882cd1072) (w 0x266446489150756 0xe0617c87851326 0x92c23b8a3f0945 0x8fc50390bb0e1e))))))) (q (q (q (q (q (q (w 0x1f7c4e180030702 0xdf21c0c7730bea 0x168c5638da505aa 0xea411a87ad0d2a) (w 0x238452588c914c6 0x1e142178b8311be 0x2e1c502438d8686 0xe8639390bb1166)) (q (w 0x333c004822f0401 0x281c18989d51bea 0x460c0fe83a10e3e 0x9c4166883910d2) (w 0x232448a83ab0752 0x1eac4c989991496 0xe341c086a90d3e 0x1e1400181f7036a))) (q (q (w 0x1dcc2fa87df0686 0x5cc0cb89c3038a 0x17d43ef82f5083a 0xe7c21289f70ee6) (w 0x7f62808f9683ef 0x3c0c981f713c9 0xeac5d2843083ef 0x264c4cf88c911d2)) (q (w 0xe3664189d08703 0x276c02483810f56 0x128c3938b850b86 0x1e1428489c3011e) (w 0xc1a187990f36 0x7dc4f283a1801e 0x12f482484308747 0x170c4cf838111d2)))) (q (q (q (w 0x138457e874e874b 0x1eac354838d0496 0x14244e184a3074a 0x279400183430f0a) (w 0x1e641d187d50fae 0x27ec00781f70f36 0x3c001878514ce 0x32cc1d441f7941a)) (q (w 0x225c17c8271085e 0xe043d586a91732 0x92e3c285c30092 0xcfc6678263159d) (w 0xb0c16480450012 0x1a7c352871b1bea 0x2e144ed89c3084a 0x10bc6a9823e84c7))) (q (q (w 0xe0600188df1326 0x1fa40fe82630945 0x27dc2fa87730742 0x1fc45c289db0496) (w 0xeac08c89c313f6 0x299c81683811192 0xc3c281f70002 0x98e00789e50686)) (q (w 0x22741408df505b9 0xa0621890f90552 0x298c3d586a90d4d 0x128c348828111c2) (w 0x98c3e787d103fa 0xeac1d4811904e2 0x276c12583811192 0x40b41a185f5170a))))) (q (q (q (q (w 0x270c4f289f713f6 0x1e1453381f70002 0x3e5068003001e 0x128c38f83e900b5) (w 0x1f943b886a505de 0x8c44e441f78fc6 0x298c218842f0346 0xc493891f11d2)) (q (w 0x402409281f683fb 0x7de3ce83b7076a 0x3bd449e80970bd1 0x68c16782a91082) (w 0xdf4218842f068a 0x267c52588e917ca 0x35400180011326 0x16245308a06812f))) (q (q (w 0x25c3d587ad0d7e 0x92e02e85d70c12 0x10c421781a30461 0x22fc5258a6311be) (w 0x2724125875917ca 0x7dc20a8b3b038a 0xc0fe8c710bae 0x2fea118c3511386)) (q (w 0x6e453384310eb2 0x23a4065424b8006 0x92c001899f012e 0x32e35f8844812f) (w 0x8fa04bc0970f55 0x237c218842f0346 0x2f9445f8a4b14c6 0x40b406580970eb2)))) (q (q (q (w 0x27ac0fe823118e2 0x92c4fd80030002 0x168c0da8ac6812f 0x10bc6a982cd0d36) (w 0xea411a87ad0862 0x292c4658a6311be 0xd0c5f28fd7117e 0xc4f280970f0a)) (q (w 0x355a007c00f09de 0x7e42f489331dea 0x25e2b7817f0d36 0x7da007c00f1419) (w 0x2d8c0b641a38826 0x2e544ed80491732 0xfec35486bf01d2 0x238c53188950f56))) (q (q (w 0x128c21785c311c2 0x3d8c06d87990626 0x1dd459b808f0fca 0x17d40d189eb0f0a) (w 0x23e1a789c313ee 0x16cc25187990565 0x36e0e28a6107d2 0x6d64ea839119ad)) (q (w 0x18cc02280850595 0x1aa435f858913b6 0x238453187ab0f5a 0x36c5038313085e) (w 0x10643f38785038a 0x1dd40d1808f13d6 0x17d44e181b5069e 0x32c07c408593ee)))))) (q (q (q (q (q (w 0x23e1cf879d0826 0x238453187851bb1 0x27440018313085e 0x23c4f587850f56) (w 0x23844728a631176 0x40b43f88313085e 0xc0008609010a 0x27dc00789c3036a)) (q (w 0x238451a815e810b 0xc4fd81b90862 0x104c027408f869e 0x5a2027c34f0f3a) (w 0xbb421788e114c6 0x128c00c84e10fa6 0x1e1439380470f32 0xda200ccf6313d6))) (q (q (w 0x1eac35489d1179a 0x10bc4708a3b14c6 0x11e0018a070626 0xbe41768c4313b5) (w 0x1d3a065c42f22ba 0x1eb435485891c36 0x32c4708a630f56 0x36c27385f10fba)) (q (w 0x106c20c87e7038a 0x1e140da87750032 0x1e1402387f113d6 0x214298804f13d6) (w 0xc0008509011e 0x3c4e181b5069e 0x29ac3d5400f941a 0xea404b83aa8033)))) (q (q (q (w 0x3f5c45f88cb1476 0x3541a183791bee 0x123a023c78509de 0x38e464c404f999a) (w 0x7c0394085970e 0x1e640f8408f804a 0x25e3ba84a30fce 0x3c3f68c9b1385)) (q (w 0x303c10840cb8002 0x135c3448c870b12 0x6e40008bc9178e 0x281c1228e7b1402) (w 0x28ec0008bc9091a 0x238c47b88e1129e 0x239c4a388e51176 0x3c4fd81b90862))) (q (q (w 0x281c21580030196 0x45e4848d13f6 0x3e4e1800f0196 0x32e28085fb0931) (w 0x10c206dc5d71bed 0x32442740f99a2e 0xc276875f0aae 0x68e35489a282d3)) (q (w 0x17d43b9847702d1 0x1d6401d807282d3 0x292c02e81a317e2 0x169c05685131222) (w 0x89450d82d08347 0x4140ac81a31166 0x23a44158877085a 0x244448d8a4b14a2))))) (q (q (q (q (w 0x5a4739851301a2 0x1bd4502832500ba 0x3ccc85d84171676 0x2b40d58003166e) (w 0x1e7412285a7140e 0x13bc06a8e728347 0x3c0d181b593ee 0x23c08241a393ca)) (q (w 0x244448d8a4b1056 0x42ec50281690a26 0x281c05681ab0006 0x27944f583430b4e) (w 0x2bf40ea408f93ee 0x1c4c81287e50e92 0x32481041c589c2 0x7140b481d59ce6))) (q (q (w 0x23c3b4879b0946 0x281c2fa8dc313ca 0x27ac02389f70ee6 0x3c00180010346) (w 0x68e50689e50c12 0x287c21682550209 0x292c52888e91056 0x5a428989111236)) (q (w 0x281405681ab0006 0x7e671c866e83ef 0x3ccc85d86f503ed 0x28342d389e50f3a) (w 0x281c0d189d5001e 0x2e1c73e851283ef 0x2b40018a0502d2 0xbb440d842c82d3)))) (q (q (q (w 0x128c27081690e26 0x6ac001808f0f36 0x17d46e185310b4e 0x27ac1a18773140e) (w 0x283400781f713ca 0x28340da81a313aa 0x32a047c9e5001e 0x27c04740cb88ee)) (q (w 0x1b7c74d408f8c12 0x334437812282d3 0xde40a882e901a2 0x1e14525887314c6) (w 0x23843ac87810f06 0x169c21880f911be 0x6ac00189e5141a 0x2f2451984848247))) (q (q (w 0x1dcc2fa90d30002 0x68e007808f0246 0x27dc06a8e9d1945 0x45e480ad13ca) (w 0x23c09181a3036b 0xbf4216408f801e 0x146448d88e90026 0x132c165845513b6)) (q (w 0x68e05681ab0006 0x280422d867f1c05 0x68c0fbc6a90db6 0xdb45308afd00ea) (w 0x28142fa85310b4e 0x1e1485984e72176 0x283459b841313d6 0x13c4842827c8347))))))))) (q (q (q (q (q (q (q (w 0x328c51d851319c2 0x21cc43083a91bda 0x237c47088e31192 0x1e142d380ad0006) (w 0x68c2628a6f03fb 0x3c1b681ab0006 0x42cc273805d0a62 0x23c59b841313d6)) (q (w 0x290a0d1c4a5141a 0x4140ac82fd0016 0x20ac43b8013085a 0xd24289891b11d2) (w 0xc25281a30ebe 0x169c1b680ad0356 0x174298800f141a 0x2cdc20989eb2166))) (q (q (w 0x3ebc09a41a3811e 0x42ec2fa858708ee 0x12cc3d741358a02 0x21cc531821182b2) (w 0x2b40d588e103fa 0xea20fec7850b4e 0x267c4648013059a 0x29b435487af1326)) (q (w 0x6ac00181fd085a 0x17429885a706da 0x8c650689eb0f0a 0x1404118875f03a9) (w 0x283400781a30946 0x42ec3ba85f51b86 0x42cc2738b370826 0x1a5416241a3811e)))) (q (q (q (w 0xea46f687af059a 0x23244398a63085a 0x217442f805d03fa 0x328c02d875f09e2) (w 0x32407487171ce6 0x6ac001832b0fca 0x14c42d3836d015a 0x1df43ba85f51b86)) (q (w 0x7563ce89eb0f36 0x1df42d381f714d9 0x370c3cd84a309c2 0x23c50287750bea) (w 0x28ec5fa41f7801e 0x7dc21688e103fa 0xc0ea87e700ba 0x169c1b680ad0356))) (q (q (w 0x27ac298800f141a 0x128c0e2808f0f3a 0x1dd42fa8dc30f36 0x7c20d1c1a3011e) (w 0x104c1ab80950666 0x1dd430481ab0276 0x281c0078a0d011e 0x2a141a48a42812b)) (q (w 0x47c5f8863f055a 0x129404a89eb0f0a 0x13bc73980cf1222 0x23a4216806702a2) (w 0x20ac082800b0006 0x30ec48d887702b2 0x28342d380ad13ee 0x281c0d1800f0356))))) (q (q (q (q (w 0x104c86a4095940a 0x36420eac77518a6 0xab42598a430c7e 0x27ac3c2811f17e2) (w 0x23c502809503aa 0x13bc73980cf1222 0x23a4216806702a2 0x20ac082800b0006)) (q (w 0x30ec48d887702b2 0x2b450381a313ee 0x3c0d58a0d0b4e 0x1d3c3548bf0812b) (w 0x1f9c4f584e70f0a 0x25438987e10826 0xbe4277808f0eea 0x30ec48d88e9085a))) (q (q (w 0x2b450381a313ee 0x3c0d58a0d0b4e 0xb3441440958006 0x10c1a4882f0752) (w 0x27ac15684b31486 0x2543be879d17e2 0x4140ac80670016 0x23a44158877085a)) (q (w 0x244448d80d31192 0x27dc2778c3b1ce6 0xc50685a70346 0x281c00780ad0356) (w 0x3c0c2d881348017 0x17d459c8dc30836 0x2560b481d50eea 0x17c458c80bb0fbd)))) (q (q (q (w 0x1dd428480f30b62 0x28ec61d40bb812a 0xbe409ac42d11c2 0x1c3c27385890e9e) (w 0x3d5478180970f6e 0x5a405681ab0006 0x45e4809513ee 0x2ec007813b011e)) (q (w 0x4503800b1792 0x2e047800f0276 0x64a04ac34f03c9 0x28ec4f58c3b0826) (w 0x3e4470877d0f0a 0xc50685a70862 0x121204bc0ad0356 0x1f7c20c871f0942))) (q (q (w 0x1c9c3ba85f51672 0x23c00580971792 0x25a05dc001001e 0x3e6007808f083e) (w 0x17c47ab8c011401 0x1f7a0a8c00f015a 0x1dd458c81511a1a 0x2c04b8bc90e4e)) (q (w 0x27dc5028001001e 0x23c07c84190176 0x16240328134812f 0xc05d89f7012e) (w 0x23c00580ad0356 0x37f44ea4097801e 0x218465180c9012a 0x25c032842d11c6)))))) (q (q (q (q (q (w 0x3c0d5808f0016 0x2384689400b8006 0x2b40018a0d02be 0xc218406593f6) (w 0x166c0d58ab70356 0x3c00585d713f6 0x45e4902e811f 0x256007800b00ca)) (q (w 0x2c032800100bd 0x3ac810405f801e 0x105c02f86e10266 0x45e487e301e6) (w 0x370c04a84a30a02 0x1940da8773011e 0x408204bc00f0016 0x109404b841d032e))) (q (q (w 0x2f243ef87170fc6 0x25425185010002 0x6d43b9808f1b86 0x23e007800b00ca) (w 0x12e41928d1513a9 0x44048738a010ba2 0x1eec04787131e62 0x2f244fd813b0a12)) (q (w 0x2c03281b50002 0x9cc473408f801e 0x23c50380958862 0x27ec2cd81ab0006) (w 0x3ee2047c00f0016 0x280417e80131236 0x17c37086d913b6 0xdb44fd859b0356)))) (q (q (q (w 0x1940478a070a62 0x3e0a009c00f0016 0x10c05489eb0826 0x4406f88551062) (w 0x4640bd808d095e 0x5645fc85191946 0x21cc51d88610822 0x237c47088e31192)) (q (w 0x42cc02e8013085a 0x2b40d580030a62 0x1945e489fb0b36 0xdb4000800f0016) (w 0x2ef2009ca07011e 0x280461d89171482 0x2b402f86a90db2 0x3c03289fb0b36))) (q (q (w 0x27dc0058a05140e 0x3cbc30840138026 0x28047dc89151286 0x1c4c2cd8509097e) (w 0x23461d80a88087 0x37b45fc8ca3003a 0x21cc51d88610822 0x237c47088e31192)) (q (w 0xc8421689d513b6 0x175c02182f9064a 0x1f9c3ef89eb00ba 0x2c5c3898f310826) (w 0x6ac0018a070026 0x2f244fd859b015a 0x4007800b00ca 0x254047877506da))))) (q (q (q (q (w 0x6ac00189fb0b36 0x57a005c00f0016 0x2f1a009c7eb0fe2 0x1fb400ec9fb0b36) (w 0x251c0098a070246 0xc21888e111ce 0x13d2021c0ad0356 0x28346e489eb0826)) (q (w 0x238453180430fda 0x2b400181ab0862 0x4c4a38a07003a 0xc21888e111ce) (w 0x2c00780ad0356 0xde43ac88668017 0x237c4708a4b14c6 0x4e53287b0801f))) (q (q (w 0x363412f821f1c55 0x10e2b290ae803b 0x2e000800b141d 0x280202fca0d2236) (w 0x239445d8c871d76 0x281c18681b9086a 0x103c24689c913f6 0x2f2400185090276)) (q (w 0x2bd2032c05f0002 0x2c7c500408f8fd6 0x23c50384d715ce 0x270c09f83cb13b6) (w 0x45e4800b00ca 0x2484021406580be 0x1ef450185010bf6 0x37d41b4800902ca)))) (q (q (q (w 0x3f145d840438ee6 0xda402180a313ee 0xd0c58f8a01199e 0x270c551840f13ca) (w 0x27ac1df83c113b6 0xc28480f300ca 0x402f8bc90016 0x1966828a068087)) (q (w 0xc207848d13f6 0x2754000805f1792 0x19409f40958086 0x270c1e589db011e) (w 0x2c00189d5012a 0x10c000805f1792 0x2e4ff865e8007 0x27ca001c00301c9))) (q (q (w 0x2bc2021c0032006 0x3544fb8fc30ab2 0x14a202fc9f30192 0x2f944fb8fc30ab2) (w 0x10c446f8a4b018a 0x27ec1ed83430b7e 0x19600189f313ca 0x1c3c19c90cb1345)) (q (w 0x2563f08f6303e2 0x1e6c32c89870945 0x156470f40978ed2 0x298c46f8a748153) (w 0xf3445f8a4b1196 0xc02f83790f0a 0x10c4f5834307b6 0x27944fd8a0d13b6))))))) (q (q (q (q (q (q (w 0x2ee667876e8087 0x25e0628fcf012e 0x20440128035107d 0x33244818ac7019a) (w 0x16742c68d8306f2 0x281c35f830d0f62 0x298c47289f3012e 0x9e40018fc311c2)) (q (w 0x23241d4827504ee 0x2f944fb87730f0a 0x6e421888df1496 0xd61ed8343079a) (w 0x298c01a8b111401 0xf6c3c2843111c2 0x27cc0dc900313d6 0x279450683cd0006))) (q (q (w 0x1eea01ac04313b6 0x1e9484387910fda 0xf5a021c0030276 0x321c5008f57199e) (w 0x400c4f58bfd13ee 0x42a418688e51176 0x1eec3f587bd140e 0x1e9484389e50f22)) (q (w 0x6e400189f30276 0x42da021c04313f6 0x400c4f540978f22 0x27cc4ed8043077e) (w 0x27ca01ac0350006 0x275401a800301da 0x10e2b18e58806b 0x42a406fce4b190d)))) (q (q (q (w 0x298c0a787aa81d7 0x10c446f88e11496 0x1b6c85a876e81db 0x90a07cc3530cb2) (w 0x5c17c82691c8e 0x217446f8103085a 0x2a44fb8471116e 0x17c4f9866108ee)) (q (w 0x11d2054c00313ca 0x2a2091cc212176 0x3f3c04a80f907b2 0xc4f98123140a) (w 0xdec3ae866e812b 0x249c49188c71172 0x1d6c0fc837a8153 0x85c054853f0ebe))) (q (q (w 0x16c319807b04d2 0xc9437a87170e7e 0x289c59d87e48153 0x2a62f889790152) (w 0x1e141d589c717c9 0x2a44f583db0686 0x11c42f885870232 0x196432e89f72182)) (q (w 0x281404a87650ee6 0x1cb44f2805f0246 0x40b400189f31f9e 0x3f3c86287c113f6) (w 0x25600189f3140e 0x11c4081848b1d45 0x1bd43b989f701aa 0x31143a88ff9140a))))) (q (q (q (q (w 0x24b486040a9899a 0x30bc39e83bd0cb6 0x3f3c86280f90fd2 0x122c78940f986a2) (w 0x40c00b8269042e 0x1dc44fb8a0501aa 0x175c05480f90ee6 0xbe44f589950c26)) (q (w 0x344c21b83d907b6 0x2674474882b128e 0x16843d88993133e 0xc4f98a07012a) (w 0x276c1e581ab13ca 0x203483d82bc812b 0x2940a688391c4e 0x304c07f8fe9003e))) (q (q (w 0x238445388df1496 0xf2c21b88e310c2 0x3b41f183e50356 0x1ec42d089fb00be) (w 0xc3421b88e114c6 0x6ac4f28003012a 0x283451589db0796 0x17a204ac0351386)) (q (w 0x13dc7ce8d030f06 0x209449b8811014a 0x43942a040a98772 0x40c42e891d1d46) (w 0xdbc11180a9004a 0xf9415084711e26 0x40b40d583d907c6 0xc4fd805f0f82)))) (q (q (q (w 0x3f0c2ac8f428153 0x39c207cc9f313ee 0x237c081842d002e 0x85c23888b710ba) (w 0x2a2091c67f1e26 0x3e409183db1fee 0x6ac33f8477002a 0xc4fd805f0796)) (q (w 0x48e4e186390cc2 0x439c6e181c50945 0x4ce38987710bea 0x40b40918a0521d2) (w 0x281c4f287c113f6 0x121c5fb81028247 0x26543268135840e 0xc2c33f8985002a))) (q (q (w 0x20ac0d58e1d05fa 0x1ec44cc8951133e 0x18e436285a10796 0x25450081231386) (w 0x279401a89db141a 0x1fa42eb8ed0827f 0x4fc50287710e26 0xf641ed89eb0f3a)) (q (w 0x267447489471a26 0x48c2d087b1133e 0x270c1e589e5140e 0x28044ed86c5006a) (w 0xa0a091ca0d012a 0xdc15e82b9040e 0x228c1f183e51082 0x3d3402f8907001e)))))) (q (q (q (q (q (w 0x16544538a6313f6 0x387447085a10b52 0xc1868b85086e 0x48c36283cb0356) (w 0x270c50680951402 0x25601a89db13ca 0x1e74091c3510edd 0x1afc00990a8827f)) (q (w 0x1d2c2ff83248027 0x425c7aa870f1b86 0x1e443b987bb0b6a 0x3f3c84b414f8fd6) (w 0x187c0214097812e 0x1c3c52640438f6e 0x16d484b8f5516d6 0x1fac3c880430b8e))) (q (q (w 0x54680390bc8087 0x3cc0a780970085 0x27cc503809f0c12 0x3da44fb40438006) (w 0x1fb42de87ba812f 0x53e00189f30f22 0xc4f984fb0175 0x19aa0afc7910ee6)) (q (w 0x39a45fe81658146 0x6ac4f2815f13ee 0x42a44718861061a 0x10c1e5814f13f6) (w 0x25401a89db1386 0x15042eb8ff8806b 0x10e06a891d116e 0x11da01ac03513a9)))) (q (q (q (w 0x25629880f90266 0x3ae201ac16f0069 0x43044c640f997e6 0x53e35b8f928267) (w 0x23a47a08e4f1165 0x13644c9899f14a2 0x16844ca87b11c3a 0x30745328d1282bf)) (q (w 0x4fc4f5416987b6 0x2544fd834d02d2 0x27cc27d877313ca 0x4fe1a689f2812b) (w 0x3fe40c9ca2b01d9 0x1dcc001805f0bea 0x30545918f748347 0x344c17c83db13d6))) (q (q (w 0x2f1c4a588e91b76 0x27cc88d8f930d52 0x6d62d081ab0006 0x4fc0d581a313f6) (w 0x3b20d1c0032236 0xc02f85f51ff2 0x41b468941c58ee6 0x1e7460a88e91eea)) (q (w 0x5a43d889eb133e 0x6ac0e289fb0b42 0x281c0d189d1069a 0xc4f9911b012a) (w 0x436204aca0d13ca 0x68e3cd879913fe 0x40a04ac0950069 0x3c4c42e821715ee))))) (q (q (q (q (w 0x354238867f0086 0x7566108a04838b 0x27dc4f28475038a 0x27cc196834d0356) (w 0x25401a89d50006 0x71601a8a731402 0x13e22f801f009d 0x29401288b50631)) (q (w 0x237c07f8103085a 0x6ac06a88b710ba 0x3f4c7bc815e83cb 0x7941f280a91dc6) (w 0x3c4c1128223009e 0xd414e84710cfe 0x270c0d5863901aa 0x1d8c3b88a81140a))) (q (q (w 0x29cc50081c50ece 0x283400189f32236 0x1c9c4f2809513ee 0x1944f5404f806a) (w 0x395a032c9c31392 0x10c405580a5004a 0x217446f80ff0206 0x3c4c02182250446)) (q (w 0x10e06a868308e2 0x4304054cccf1525 0x68c33987190cba 0x8ac87d80ec82bf) (w 0x10c502815f13a2 0x279406a829d00ca 0x27cc506911b140e 0x283423a81b50006)))) (q (q (q (w 0x4fc0d58a0713ee 0x3dd2021c00313ca 0xf6c4f58c1518c6 0x64c50040ed87b2) (w 0x6ac0768431001e 0x1d9c3b18a811386 0xc4f9911b0086 0x281c4f289f701aa)) (q (w 0xd404a804f141a 0x3f3485e400f93aa 0xd400787910087 0x3e0b7800313e6) (w 0xc4f980ed0069 0x7c660404f93ca 0x4740f982d51db2 0x1e141a183ab0752))) (q (q (w 0x50c3d6409586fa 0xd0c04a83ab01f6 0x13ec09189eb0f0a 0x2564f2829d0ee6) (w 0xd0c4f590ab1829 0x19404a89f717ca 0x1f04304805f205a 0x232452589e5053a)) (q (w 0x21844708a6311be 0x27cc88d843111c6 0xcc839405f8006 0x270c2d081590f62) (w 0xd0c1d4827105a6 0x19609189eb0f0a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(1,5704785945),(2,14020097521898996146236),(5,125908712718509),(6,9408965512751395758175),(7,1153061696701792281),(9,309519165554831899202492407833),(10,31435797993660752312082437),(12,37783433354935644885319712),(14,402911604487639949898563575517626958413828),(16,703177749821777115434740514833),(21,828759099802067089),(23,7969822194543208087700),(26,1148512467341869081),(28,38386604771975919095193620),(30,1153060609002799277),(33,1153060609606721709),(35,20937876472523666272633334267837341721),(39,77078245192160335200845849),(40,1261105754346299400),(41,222654191878160),(47,349852647408249913576901861301244248981529),(48,4685909891718998056985),(50,19084314302511705865843739710364051213490862904789213412327444),(52,67103352950441142543147160),(56,126940162754778232313184264),(57,767553956484434837747664027652),(63,941353489002733713),(66,31133566412665653045903401),(71,1148557009979580589),(72,130869245464505973024653331),(75,64679929691854860894576665),(76,102815008776220),(77,963870387829194903),(78,1126035158719455379),(79,16979460192),(80,118210252169369),(84,137455464046805),(91,990910679572750483),(93,16779231442),(96,1139545959749345443),(101,5172633493308243047729928252866712),(107,7748657933326583041130878101348381),(109,67400824559824458830200857),(111,11843318657611272298541),(112,8855504637150434468012),(114,2080833),(115,959372285021716508),(117,34155881083301065524617241),(118,9224331398687524118583),(124,7140017311972227724917156149469216),(126,14056563113100126093320),(132,10805747849),(133,75565907348601459046580370),(137,65289927187904619238072468),(145,137455463973051),(149,2892073),(153,8892384611749521432781),(154,3122241815330356378726473568613487779220946948),(159,688156),(165,124826276857146030959222825),(167,37783101282034712773369881),(168,1153060609606951125),(171,1531292598890307652),(174,842268798232952860),(178,475157),(180,4612122903329330618397),(183,1499176),(186,1585320401322631191),(188,1058448728716058778),(190,49851485795126144171606686325478227984),(192,12349358108),(193,484618585220795953409587248946360388567044),(195,130869688240410236721250326),(209,1148555909058437293),(215,131957436235947),(222,94905362591999278646140963),(223,29016581061176261829951504),(224,95668317429913),(234,140203907399782),(243,128658230165717),(244,279803768465860857479911833629),(246,108202698242201285109784611),(247,1108014715043799218),(250,117102350704665),(253,124825206662251983023669283),(264,63144090313632826490722271018652770324),(265,130307497607212),(266,3689546993468761587716),(276,132507057627180),(278,7220795340956863731536012347850756),(291,990910679572824217),(297,10330613552982870097937),(306,869289847181066376),(309,101166412513432),(310,8892159402078050238600),(329,1058452027854962863),(331,1837537374759501869),(338,1022612829910598193041780465719),(341,12482699315),(351,1581239),(361,1745053),(368,129754184630316),(373,100067035119783),(397,122105640140007374858846224),(398,102815948365981),(400,132503030833310),(401,106114751733918),(402,132503030800542),(403,132504104607902),(410,9445602261633785397393),(422,1744924),(429,12101532543345400250376),(447,11437553315291882373142),(450,14295719964),(453,274854729019146898384798203934),(470,959372285021798552),(473,104466155389082),(476,220455168622608),(490,137451705688234),(496,15237474508084322050083),(503,1783460091014864912),(511,201763470950416),(537,94906986324346615494041650),(546,10920981424784978247705),(558,59157542141215884140425944866973433881),(572,871613154393576503571420692549),(573,89464680070533170950643750),(580,126941380519152061321445424),(586,1058448728716042268),(595,1253404),(602,126941195970631135958433804),(604,9445818464106203160752),(605,107599010100150317097787460),(607,9445872513900143747284),(609,15302434957),(623,33853465088905123471802384),(636,14757800630218742456338),(642,137455464046739),(647,10920927390935567114248),(655,59156690237917128825461407159616364585),(666,16845856894),(673,12349284436),(679,2804112281281264459785),(697,124826092304153396034289690),(703,1108008118578200754),(711,12987079838376621506589),(713,1022608295221289510076091392025),(715,302088503152099495923960660009),(726,120960776315028),(746,9298154428528259072029),(773,174279707279436),(774,15385039471619369934884),(788,1925046380469463303072765934306650375632582150667981103133),(821,1212474),(843,619041354937053045945206636707),(853,56494482003045594499124634995273179140),(864,13577312604388730470417),(874,129207985799341),(893,2292187135104995111894308496736260),(904,77380144848958513820860591),(912,309517654397525855717827125280),(916,5679683812952524867488520520015880),(919,37729114516797033844981572309339494935841638531102),(920,442408),(944,1927607717301207090),(979,37782732347147742702182408),(1010,1153061708313116862),(1028,14130669882906021011494),(1030,216056316706820),(1031,6936898553258594094173236882489360),(1032,218255339962372),(1033,220454363217924),(1038,129659803073003585993244677),(1039,234973840362461255965449623938842395960839134672732176),(1041,3481897),(1042,217706389553168),(1043,3514709),(1045,3547417),(1046,15237402452140222726169),(1048,3219725),(1050,3350797),(1051,8539503565254021334581715170172936),(1052,215507366297616),(1053,129660873038216801711955976),(1054,1396207697866973234),(1056,224853215133712),(1057,126033542186047456325828627),(1059,127242468005662085500534803),(1061,1058450378587562028),(1062,128452426897000134244384806),(1064,128452353245149422426816524),(1069,3350807),(1072,3449113),(1075,14020088513050473963580),(1076,3219739),(1077,1058443780578132131),(1081,3416349),(1083,3547421),(1084,130568490019389275818967082),(1085,1878068121400131634),(1086,14020088501504527933500),(1087,1896082519909613618),(1088,767541564736506847820750389252),(1090,38388006967749042118598741),(1098,3449129),(1101,3547433),(1102,3219755),(1107,3416365),(1109,309521885785355860172880551948),(1110,3547437),(1111,1945622115810689074),(1115,15237402456538739040281),(1116,3481959),(1117,3481969),(1120,3449143),(1123,3547447),(1124,3383611),(1125,3416379),(1127,3547451),(1128,3219773),(1140,3547457),(1143,3252551),(1144,3763523139640452431888),(1147,3449161),(1148,3514697),(1149,3514711),(1151,213862125879372),(1152,33854018603831622046941230),(1153,217710416576588),(1154,532372554574101435022629511328),(1155,224307486343244),(1156,1022603762377029074482115338295),(1157,216061149134924),(1158,14295646236),(1161,10367507065323370291225),(1162,3449173),(1166,3383639),(1168,1148555359436816562),(1170,31132238197548901095252000),(1172,132507057733676),(1174,120409073926299),(1176,121510733242538),(1180,990909029164671124),(1181,1130522268021588116),(1186,1855500640340590612),(1187,3514721),(1188,1035927981732987047),(1191,3416421),(1192,3449189),(1193,3121509),(1198,9261319493223376789691),(1199,33249297426088229970690070),(1202,4605276767211846636697727248482646512569040900),(1203,135802438246554),(1213,12953395363),(1214,119311307415730),(1217,139103926198429),(1218,1603340847884836900),(1219,1067470223769706644),(1220,1532083),(1221,999917878962176150),(1226,4612172460518827106333),(1243,10872856604),(1251,2580791),(1252,12549718044),(1255,1396146123604959251),(1256,138554573095021),(1281,139104127500461),(1289,12986944727088997072925),(1290,12987016787980898795549),(1291,103374594995273491332653087),(1292,108203030288100962167349295),(1293,1396170314471628838),(1298,7221379649562506696173300260044821),(1300,1711436585125773371),(1301,1876077),(1302,9445602261634255102097),(1304,3911115109376611991556),(1306,1458197),(1309,3416405),(1310,1445706063625732116),(1312,3481957),(1313,3166831054731258442075770483596567635896172548),(1314,1697253593662491852804),(1315,47189459978138878384724701075998933008),(1317,3383607),(1319,7707625168552931266524532009476126),(1320,3383655),(1322,33249445000048514215288873),(1324,828759099802132625),(1325,1153027620231053481),(1326,117110941827225),(1327,14295687321),(1329,3416445),(1337,16175112365),(1339,14020592917858610806844),(1340,9445818439365110898848),(1341,12987070831177568092189),(1343,14295572633),(1344,14295646365),(1346,1860053722890649650),(1347,11275149415),(1348,3121467),(1349,30527148017367840857464854),(1350,9076798002144061595846),(1352,108202919607636519910039593),(1353,1126035161471426738),(1357,96718234826097956214775833),(1358,12987079838376689066016),(1361,1499305),(1363,3383679),(1364,115463853326514027334344751),(1365,14295695507),(1366,314473646385444452012183240752),(1367,3121521),(1369,37783433305411993916112928),(1373,140754603188460),(1375,15772459181),(1377,8523359633541422145688),(1379,3911115109377417396240),(1380,34156250045221731679477790),(1381,14093884496543291498551),(1382,106390084321065884673318929),(1383,1507491),(1384,1139545961427255474),(1385,2548009),(1386,1335444),(1387,38387896215219308503482400),(1388,12416393256),(1389,101715093749800),(1390,2535558722512516134796365530431500),(1391,1532088),(1393,1130524467246309524),(1394,1153060609606852781),(1397,12953264275),(1398,12349284499),(1404,4169419077552741654569),(1405,85770296107069),(1406,12819243169),(1407,106115691372688),(1408,2924885),(1409,106115691405456),(1410,792728653582794896),(1411,12986944727638283100185),(1412,117659959255191),(1413,7010605022307299836054),(1415,1711436584052031547),(1417,14020097521898190503981),(1418,117109935120537),(1421,1153060609606656197),(1422,97019691495217125602263052),(1424,105014837387408),(1425,1062952328209211555),(1426,9076667381809868628118),(1427,1384601),(1429,140754468872412),(1430,16980598988),(1432,102814336778268),(1437,140200551866512),(1439,94905178138069340432818202),(1440,1396148323769245737),(1441,137453383598263),(1444,1396185707433091094),(1445,37783433354953238615048212),(1446,37782326356633139330547744),(1448,94905362591999278646181930),(1452,1711437685778645052),(1453,111225344855152483302244369),(1455,25993897523213369436422148),(1457,131403519107230),(1458,3121463),(1460,1108018015256764614),(1462,1139531116543770772),(1463,8449599696438547857613),(1464,12953542809),(1467,139104396026049),(1468,6288279868767143998676470635765785),(1470,89464311135655545251635236),(1471,940942028867007175288410308644),(1473,4612172442925231693872),(1475,11437445230550093021225),(1476,140754468700204),(1477,9335110950025413599388),(1479,7708197100478522779962659396091940),(1481,3514649),(1483,128655344099495),(1486,89464347790447414392070149),(1488,16980599013),(1489,9445818463005819019433),(1491,1261030437799796756),(1492,102767143839039121334444052),(1493,10330613552983138574356),(1496,1531279404482338836),(1497,881516070503235676835785506836),(1498,12544240887016877957140),(1500,13134590746619500208164),(1501,1062971021853065389),(1502,1603340847884836949),(1503,1531274456680013892),(1504,2924841),(1505,11806208975238779346969),(1507,1585329197751697440),(1508,16980598910),(1511,10330613577173199724569),(1512,105015307264163),(1513,12953469097),(1514,257511175429753319072771342344),(1515,140754468610253),(1516,37783433377473435774976036),(1519,14056905430107817787460),(1520,106114751766686),(1522,11437373172956055093273),(1524,2535581007550171788191001263603741),(1526,15532644956004581916740),(1528,309521886043754412736338427924),(1531,16624427273292065200537604),(1532,1531291499445788692),(1535,12544348973407935283220),(1537,309517654655852345188011106340),(1538,4169401056554209484825),(1539,1728660),(1540,12101532540045724098568),(1541,10920927381589718278152),(1544,32644797613767974040444964),(1545,19647258394216945212899336),(1546,1532052),(1547,215421214167891416914088689689),(1548,12953395348),(1549,15385156583352428888093),(1550,1711436584387567645),(1553,10330424393002091962376),(1554,10330568524683177787400),(1555,1720444885033271358),(1557,842270998464348323),(1558,842269898952695948),(1559,131403183644834),(1560,107598235323386772274356229),(1561,140203907670182),(1562,13577312604388730871856),(1567,107598235323379625314517013),(1571,9445818464105129156753),(1572,463042169349179571497212215443),(1573,995415926924337330),(1574,1711437685778513980),(1576,1126035160867070115),(1579,37783433282889047305846804),(1581,995408229403304106),(1584,1067482317055287474),(1585,1126004372998037667),(1588,1085496714625130659),(1590,89464348038150891455676424),(1592,12617996332616766644249),(1593,114860497212360430753120276),(1594,13208364209366676987945),(1595,13208440776058035019814),(1596,8855234388183685071007),(1600,1720444880603570199),(1601,1876180),(1602,140754468700379),(1603,13577312600539970150445),(1604,89464347821972611783745544),(1605,3023145),(1606,10957874945921974403120),(1607,111225344855152482161369129),(1608,38385571736276898901295112),(1609,16624242828369326241873924),(1610,111225861386506195044180016),(1611,146090526637718666236546646020),(1615,12101573072442370629657),(1616,767561209928672056132652630020),(1620,2150123602706401580692780295102491),(1622,1507475),(1623,184),(1624,4169419077552741523481),(1627,137455463973027),(1632,32038231518424479794610180),(1633,33549388792942766262992900),(1634,12101519022649772417032),(1635,13134590746069945851940),(1639,179),(1641,13134590742770135441444),(1643,1507485),(1644,1507349),(1645,38387896287255459245973545),(1647,2056340),(1648,1531274456545304595),(1650,742796666782169733297973993489),(1652,72237302682620305099563049),(1653,89464347758918368374235141),(1659,13134550210374361849892),(1661,14093884491596093177915),(1662,14093884482798926389303),(1663,12544222866021097381913),(1664,37782916796561984982482973),(1665,28412966863725374375903252),(1672,107598382910851810972770345),(1673,11806479210458210877469),(1674,3726679198785180246041),(1681,777463219122592087540249108499),(1684,13577312604388260708393),(1685,141304359002208),(1686,141304223744096),(1687,9445818439364708327584),(1690,15237582596125317390363),(1691,1080969475564830879),(1693,1212563),(1694,973128469445687188618243383332),(1696,1720444884227678255),(1697,37783433323428041223274537),(1698,28713242729567838944813060),(1699,1720444884831445023),(1700,124826276785104381853261853),(1704,11806208974139200757801),(1708,11946705049),(1709,105564391800980),(1711,106115154460820),(1712,12953510036),(1714,11806208974138462412817),(1716,11806353092076257107997),(1717,12987016787981905403921),(1718,11437553339481406758953),(1721,13134568226422339739683),(1722,1765480877145907216),(1723,10330361344806667583505),(1725,89464347776934416151093256),(1726,9445872513900143747292),(1728,19647332181193240051105812),(1729,1396148323769114649),(1730,148),(1735,89464348029139843910148101),(1740,8052849504587070771455789512204306),(1741,1153054008711504032),(1742,1261025489527668753),(1743,1396185707433091110),(1744,11806425149670160572433),(1745,14020088513050473832525),(1747,14093884496544566960190),(1748,10330613560679854186504),(1749,11806208974137992618001),(1751,141300197744788),(1752,14093884496544365240375),(1753,11437445230550361497641),(1754,126034354072502717410123781),(1755,130857387352227),(1757,11806353092076122800153),(1758,96717644530287597777657881),(1759,9076798001593969074199),(1760,3726688208735562776580),(1762,13134568228071808999492),(1763,10330325317109160247304),(1764,1711436583582261277),(1765,14056905430107817541668),(1769,13134563722822712401961),(1773,1715922041267847188),(1774,137455463973011),(1775,4685981958108927680553),(1776,127246231402704786892169284),(1778,309521886043808459780023418888),(1779,4685909891718796730393),(1781,37783101264013717127012377),(1782,703177749821822150881258446868),(1783,31435465893740974772355080),(1785,37783433354953238614933524),(1786,1286291),(1787,28412966877252667945926681),(1788,309521886228275893918706802729),(1793,2535603290470878943056946704973884),(1794,107606942218116410311876649),(1795,107599010100150317097525289),(1796,9445818439364708245664),(1797,1115653860228999157785186401443844),(1801,309521885896220999688657412137),(1802,2892057),(1804,314474553079809162984064254000),(1809,102814874484780),(1810,32644797613767974040477737),(1812,4169428086949006385193),(1814,1499315),(1818,10330361346456203501573),(1819,8412706208291128754380),(1821,819743653069250706),(1823,10330568524683647590420),(1824,128654404575399),(1825,1126004372997906579),(1826,32644723786275774760517652),(1828,37783433354955438108090404),(1829,3023169),(1830,11806353092076257116191),(1832,1715938534814793778),(1834,1507476),(1837,1026939476592181396),(1840,279807093712985200343967465501),(1843,255035295425001064963810598944),(1844,84628386433217747979804692),(1845,1126035161202991282),(1846,487303126885849985664835592086817492566020),(1850,13171484201777543544857),(1851,267426484283635825972804730948),(1852,32644797613773472068378665),(1855,16624574865259053319356424),(1856,140754468831467),(1859,102761830983068565259853837),(1861,990910679573217433),(1862,111225344864159682825420845),(1863,13577312605487772336169),(1864,10920940892388331929625),(1865,13208364209916567371863),(1866,767547911855336759653988171780),(1867,42540468498610614773886383721947652254),(1871,103374594981762692249215001),(1874,314474553079773130338285092889),(1877,990910679707459780),(1880,22971287808256118655918084),(1881,572008833682432038),(1883,609131789255712101706524459157),(1884,1585329197751713824),(1886,272378244514564324466885058585),(1888,11806479192865823391789),(1891,14295695513),(1892,1153060609606901989),(1893,12101573075742046683144),(1896,12987070831177568067609),(1899,38387564236874176417480720),(1900,1711436585461702716),(1902,1711436585126092892),(1903,940942028867007175288410570820),(1904,32040113316027771239383056),(1906,11806353092076122742801),(1907,6490633545776634918178734066819117),(1909,1711436583984922653),(1910,314473646385435442613838135344),(1911,14500536988059312504836),(1912,14646867932857311076356),(1914,1769961385082691605),(1924,860287595661549730),(1928,12544736298369857265684),(1929,3837386685925653004313),(1930,562187348295793579882683085095202246246438),(1931,4990007617582793537179848369430674),(1932,1589788262325731336),(1933,16624242828372074685399044),(1937,1040434329870999715),(1939,1711436585058664493),(1940,1261096408027660296),(1941,14020088505352483135548),(1942,126035128867282861846724668),(1944,9445881521099398504607),(1946,14228693133),(1947,106114550341789),(1949,132504104542374),(1950,72844643613306031269232780),(1952,13208337187768711389231),(1955,140754468831325),(1956,16577388646),(1959,15385147566806989971476),(1960,777463219196379063835288641562),(1961,1139543212782469324),(1962,139104396091610),(1963,139104127590618),(1971,463918594066292761),(1972,26296534919090384597655577),(1973,38388006967746293205270566),(1975,970660447901533819813868453904),(1976,37783433377474536360345636),(1977,9445602263284059660464),(1978,14295515285),(1979,990910679573217442),(1981,14093884491596093153335),(1984,101167284011036),(1985,139100973129882),(1987,9445818447612454936752),(1989,1661896990164615260),(1990,1720444883154198590),(1994,37782916823603376439337020),(1997,309521886043731894736724926489),(1999,1507481),(2000,3911164656671443402770),(2001,12101532540045589880840),(2006,1585320401322909713),(2009,1022575348745992497062811754541),(2010,1878069771338743868),(2012,12544240887016877957145),(2013,609131183870347988869542273176),(2014,13245334264205453803579),(2015,9076667381809868628134),(2017,14160674900),(2020,37783101263999972292141081),(2021,13171538285659498971196),(2022,1153060609606901933),(2023,16175161573),(2028,89464680079549716725309476),(2029,126455314186407),(2030,8117409654633701548180),(2033,1139543211641413805),(2034,139104396026052),(2035,66498742336049359281422377),(2037,106114818744473),(2038,135802639327385),(2046,309521885859327511541238308905),(2047,25993897577256564964868112),(2049,14295720093),(2050,12349366420),(2051,1153060609606951147),(2054,309521885896220996391800373293),(2055,10330361346455935041553),(2056,10330613552982870114321),(2057,1720444884831944751),(2058,120960574849172),(2059,12544348973407935168532),(2061,107606942218118060183298068),(2063,62870636630567371377090700),(2066,1153054011731583152),(2069,12550865044),(2070,141295700803680),(2071,140754468946125),(2072,107599010140684363212816420),(2074,12953542825),(2079,107599010140682712871411717),(2080,117110941868189),(2082,12282175516),(2083,11437445230550092947478),(2085,11806353092076055748637),(2087,1499289),(2092,37783433377473436244942930),(2095,139104060407995),(2097,141300197744827),(2098,96718677764131256136867865),(2099,14020088513050473627693),(2101,6287683165649424736570880326500356),(2103,12953264276),(2104,12953297049),(2106,14020088508100255383581),(2107,11806425149670295044137),(2108,127006882062499),(2111,11806425167262682415121),(2118,107598567396306946577735716),(2119,125908310073485),(2122,12581233460404688822340),(2123,139103926198485),(2128,97867944738962),(2129,990910679572709445),(2130,56220954281838906400981132),(2132,96718234970215894344900633),(2134,10330460425648139870216),(2143,125908377247917),(2144,1053968221517553861),(2152,1148547113099509926),(2157,117108257234972),(2159,13577312605487772475433),(2160,1589806406616612896),(2166,9445818464107209826449),(2167,1153054011731837073),(2169,89070979195029),(2170,201762665545732),(2174,139103926198300),(2177,1148548761561784510),(2178,132507057823962),(2179,106114550341785),(2186,140754468831419),(2188,10872889493),(2189,8389140541),(2191,4685981958111746170921),(2193,1384472),(2196,327704),(2206,12618144956902162448406),(2207,13134644787066249257001),(2210,12617996332616565383199),(2211,97867676278827),(2213,1873554624288948232),(2214,2023572),(2217,9335106469518751998149),(2222,11806479192865823367209),(2226,8412706208291262996684),(2228,16175112236),(2234,1139548159443837101),(2242,140754468700347),(2244,108202919607636519910105135),(2246,1499284),(2250,21)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a540f982d51981 0x168405587b106ee 0xea404582d31386 0x27ac3c283430756) (w 0x27cc14e80a3182a 0x13ec032408b8006 0x38fc4fb40658ee6 0x201c196808b00ca)) (q (w 0x298c430805f13f6 0x238c52588c910e6 0x446c21888df11c2 0x283400189f3084a) (w 0x275401a804f13ca 0x7d44f9404f801e 0x5a4816405f8006 0x68c4e18a0110ce))) (q (q (w 0x10c44708a8114c6 0x1e744f583c307b6 0x17c027876b0efa 0x27cc01a87c113ca) (w 0x2a8c506800f0006 0x32c085404f93aa 0x27dc791828b0ee6 0x2e2c7348009212e)) (q (w 0x400c4e48351017a 0x1e4414e80f3182a 0x2ea02fcaa313ca 0x2f944fb8fc30ee6) (w 0x218402f89eb0686 0x10c446f88e31496 0x3c3f689fb0372 0x2a8c4f2879101da)))) (q (q (q (w 0xc4f9804f13aa 0x1e44091405f806a 0x4fa032c4fb0ee6 0x13c03289eb0782) (w 0x17e02f800313e6 0x199459186a90e5d 0x9fc11380090cc6 0x27ac44e888d017a)) (q (w 0xd1441c805306d2 0xd043ac875d0686 0x2f941be8a170bb2 0x247445b88bb1d3e) (w 0xbe418183171496 0x3fc6c0885d10c6 0xa7402f89f701aa 0x27ec0dc87eb140e))) (q (q (w 0x1e44076800f0fda 0x13c4ea8aa313ca 0x465401a800313e6 0xf8c17e8ec0801f) (w 0x13e1ff870a806b 0xe1a02fc1772159 0x36ca032c34f071e 0x1b145bf408b87b6)) (q (w 0x32e05e8c14812b 0x11ea076c68d1c0d 0x2c045d841238612 0x127425086f28287) (w 0x9d417d82b482bf 0x21dc4568ce5148e 0x1b143c287af133e 0x5de0d685a1078a))))) (q (q (q (q (w 0x64e24e84a10ddd 0xfcc1d482d90f91 0x6d614a83b48347 0x10da0e2c0ad1cd1) (w 0x31820f2c1b30796 0x1b1472441f19606 0xeac0bf87ca83e7 0x85c8a3417f87ea)) (q (w 0x233c46383770752 0x3140b841f58686 0x28ec5318c7283ef 0x1e0435887a883f3) (w 0x1afc1e887b083fb 0x89e5ef87a8843f 0xf4a115ce510f5d 0x1e7c4ae423191a2))) (q (q (w 0x8fe4a9913e846b 0x92e45788c706f5 0x71212ac6871d21 0x41aa0e2c4ef1226) (w 0x11d2131c3431b06 0x1e1454242698a8a 0x9f6645825484e7 0x92e31c82210495)) (q (w 0x2422140c78b1b61 0xc5412f428387e2 0x14b44c3846c852b 0x3e0078a0e8543) (w 0x1b1c15e84af0ca9 0x41c0498e3a8553 0x2b1c5278d648127 0x41e76c8eeb20ea)))) (q (q (q (w 0x3b4156c6c51f95 0x46c08e8c968567 0xb163c583ab16a2 0x114c22581d91605) (w 0x5443c9909683b3 0xab489f41519656 0xb362d0821e855b 0xb3e10182091461)) (q (w 0x8c30c806f04c1 0x298c5c742d1836e 0x1a2432642d3929e 0x82c04a42d58d6e) (w 0x3faa04aca63129e 0x2a243d542dd8ed6 0x254416a42e98756 0x35e1fa80d685db))) (q (q (w 0x2e27e851d0015 0xeaa0bbc20b02ed 0x50c66943038236 0xc5e0d4900e8287) (w 0x419a18cc0d52279 0x1e2c565432b878e 0x52e1fb814a8667 0x323a19cc3091739)) (q (w 0x16343d443418d7e 0x156c29443578f06 0xcec581436f89f6 0xe3622684530703) (w 0x114c226832f1605 0xe862cc8b0e8723 0x1cea1d1d0e1178d 0x29da1d2c4dd062a)))))) (q (q (q (q (q (w 0x1e1419543a78b4e 0xefe062816a8657 0xf4a1ebce4b1b75 0x6dc30c43e391a6) (w 0xfa60148c6c87cb 0xf8a1f5c0c320dd 0x12f427543e39022 0x5260a4810287e7)) (q (w 0x14ba1fac6cd0e91 0x425428843fb8186 0x116c2cc905907ff 0x10463308476881f) (w 0x1c8a20fc6610e49 0x19c450244218cc2 0x10a63898a04884f 0x2812215c6731409))) (q (q (w 0x19d450244358cf2 0x11de33b8a0488c7 0x90a23dc67b1409 0x198438f42438cc2) (w 0x906330824088ff 0x2812241c7771409 0x1c3450244858ee2 0x122e38c8a04890f)) (q (w 0x2812246c71d1409 0x8e450244978e2a 0x8be1178a048473 0x2812119c2331409) (w 0x8dc502423b8476 0x12664908a04846f 0x281224dcdb71409 0x3c8c50244a99e62)))) (q (q (q (w 0x12b63308fda8957 0x2812257c6611291 0x434450244b3a0f2 0x12f65618a04896f) (w 0x2812263c6610d2d 0x2da450244c98b26 0xa961528a048997 0x6ba271cc331409)) (q (w 0xf6c73341af8cc2 0x1d6c11344eb8686 0x116c35b840f0eae 0x1eba113c5990d12) (w 0xe5c229440f97f2 0x140678b855289eb 0x140e2f08d470c25 0x8f2162c3c50589))) (q (q (w 0x120c3b7450785ca 0xc74085450b89f6 0x22085c0070516 0x20402d451395d6) (w 0xb9622682e50316 0xdba28ac0251811 0x33c080436f8186 0x148626d88f08a3b)) (q (w 0x441a299c3951a5d 0x1016299844b080a 0x10c229bcb03076d 0x1dba218c3df0342) (w 0x1f7a1accf4906b2 0x71c19345398852 0x2ee2202c405038f 0x82c669453b9cea))))) (q (q (q (q (w 0x15262d3900c8a8f 0x3bb22a9c89b1fb1 0x1dfc34286bf0612 0x266479585168aab) (w 0x19544aa8951104e 0x1f822b7c45b0d1a 0x9ca2c5c4850852 0xe5c1b342738686)) (q (w 0x3cea2d5c3530b27 0x8c41245b5845e 0x3efa2eccd9904be 0x62458545e39e92) (w 0xca452d45e78316 0x145c3ad82d48bd3 0x13343a9451788b6 0x17b61f881f48bd7))) (q (q (w 0xa92301c82b1cd1 0x167430c42a587e2 0x1bc7704605899e 0x27ea037c6190c26) (w 0x75c4fd46118ff6 0x187e3fa89fa83af 0x27ea31fc7f713f5 0x157c4fd45bd8b7a)) (q (w 0x190e3fe89fa8abf 0x27ea30dc61b13f5 0x7444fd45c58b8a 0x16fe2df89fa83a3) (w 0x27ea328c7f113f5 0x170c4fd45c18b82 0x16ee2dd89fa8b87 0x27ea270c4e113f5)))) (q (q (q (w 0x17c44fd45f58bea 0x17ce2f989fa8be3 0x27ea2fcc5f913f5 0x18744fd45f78bee) (w 0x188631089fa8c3b 0x27ea312c62513f5 0x189c4fd44e789ce 0x18ae31589fa8c4f)) (q (w 0x27ea311c62313f5 0x15644fd455d8aba 0x7760ee89fa8ab3 0x27ea2d7c5af13f5) (w 0x16cc4fd45b18b62 0x17be2f789fa8b67 0x27ea0e5c1cb13f5 0x77c4fd41c98392))) (q (q (w 0x76e0ed89fa83bf 0x27ea31bc63713f5 0x18c44fd462d8c5a 0x18ce31989fa8c63) (w 0x27ea317c62f13f5 0x182430046358c6a 0x13a630484e88c03 0x173a2b1c6090ac5)) (q (w 0x18242e845cf8c12 0x174e30485d28ba3 0x15920f1c60903c5 0x18243ff45658c12) (w 0x179e0c685e68c13 0x10c2329c3cd1b79 0xe5420244318782 0x4e1e68012872b))))))) (q (q (q (q (q (q (w 0xfa2099c49d0265 0x1e2c0bf43e98d0e 0x68e3c581a282ff 0x1d42174c78505d1) (w 0x101602d8327092e 0x18b431b818f03be 0x19862de87ba8caf 0x20e31880830c59)) (q (w 0x18b627085bb0c59 0x1532331c1dd0221 0x15363b985f50aba 0x160e2c185850edd) (w 0x2f822bec57d0afd 0x101e2268453080e 0x31e21cac3950a65 0x77c57f405980b2))) (q (q (w 0x15fe27086368a67 0x7c27b85df1489 0x23ec765853f0a82 0x150623884d711f2) (w 0xeda2c2c0c315a9 0x121429c466fa0c6 0xfd624383f48a73 0x19c61a78f490edd)) (q (w 0x19ce08e80a502a5 0x16bc0f3cfcf03cd 0x77c0e584048ceb 0x1e1415644058c86) (w 0x30c1cc81108cef 0x16c42e084a28cf3 0x19ee19287508b83 0xd0c1f48ad306ed)))) (q (q (q (w 0x139c3a743778442 0x1a561ec88808d27 0x322410482fb1c15 0x88401483e904aa) (w 0x1a6e27386348d2f 0x16a34ecba11af9 0x1d3a352c1cb03be 0x16c43dd46ad8642)) (q (w 0x1af61e78bc28d73 0xe4422585e717c1 0x1bb21c8c3fd071e 0xb0a36bc49d0942) (w 0xb0e16580751642 0x197a371c4e70ea5 0xf7c72646eda11e 0x1c1623a842a8e03))) (q (q (w 0x112c22681cb0645 0x47c5184709872e 0x1f142b9470d823a 0x3ac4162870d0b2a) (w 0x3504008817f1dae 0x38643ae875b00c6 0x374c6b982a90caa 0x1a2c6fc8e131156)) (q (w 0x1dfc35d820b0612 0x4655388c9078e 0x113a031c5d103b9 0x16a0bfc1c30802) (w 0x12fa015c3250056 0x17c429c42a99742 0x12fe2738750864b 0xc9a29ccb030769))))) (q (q (q (q (w 0xe3c6cd8f730bce 0x1c4e2c486328bcf 0x396a38ac5bd0f6d 0x8cc13647198abe) (w 0x1c6e3218e0884db 0x1c761ed8343182d 0x140238fc6c50f61 0xa52391c76d06aa)) (q (w 0x83467542958046 0x1cae043805a8e4b 0x193461884611461 0x7f46b987a90eaa) (w 0x14dc097805a8e5b 0x2f041f4412f86be 0x3ae21afc20b227e 0x1b4307472f9c2a))) (q (q (w 0x1d7c1b8853c8e6f 0x14f639b861286e3 0x2da098c1310765 0x18ca05bc55f0b7a) (w 0x4b41df4405880a 0x2c0c27386330c0e 0x16fc0eb817f089e 0x4941df417f8c86)) (q (w 0x16fc0eb817f064e 0x105c0e68c48824b 0x2cc7218b3b082a 0xbf441240b38f3a) (w 0x45e4417f8616 0xefe27f8008839b 0x7260ed81c900b5 0x7e239bc69f08c5)))) (q (q (q (w 0x15d430047438b4e 0x1d363218a068e8b 0x33da162c1bd0589 0x21a3b6c6390cfe) (w 0x1d541d5408789ce 0x46c56347718eba 0x2c45234777823e 0x157408947799022)) (q (w 0x11ea089c393069e 0x16c47ab478988ea 0x1e4469587bb0f72 0x122626684888f23) (w 0x270a3d1c5830b0d 0x6442c347b38b4e 0x1ed62eb86348323 0x1eba3dbc6c51779))) (q (q (w 0x232443f89930ad6 0x15c4115456b919a 0x8ae2b583ab0ada 0xe5c5678f751831) (w 0xb122b6c9d50ad7 0xec01b82c58686 0x15c62af8662806f 0x266445689510021)) (q (w 0xf1c0028993133e 0x3a3c006860e8023 0x19442c5400d89ae 0x3aaa307c79d0b17) (w 0x199486f46638ab2 0x1f0e30886608ccb 0xc9a3e2c4e70c65 0xb9422547c78396)))))) (q (q (q (q (q (w 0x11343e3844a85cb 0x2e843dd47c78c86 0xf8e1a283e28f9b 0x13cc25dc4bb0305) (w 0x125c17b47cf8eb6 0x1e4c070852685ef 0x38633087bf0ed2 0x61a3e8c48b0fd1)) (q (w 0x3460688d350bc2 0x61e27d85590a51 0x18023e9c7831f41 0xdea0cac581032a) (w 0xdc6525891d06e2 0x342300c5a1160d 0x6d2068c1a507f2 0xa920dac79f06ba))) (q (q (w 0x323422247d58f16 0x1f763c98ec88faf 0x1e223f3c30f16b5 0x17b23f6c2391e92) (w 0x43b427445ed8f16 0x3d440de870c8fe3 0xa0a0dec3c50f16 0xb7c8c447f58ab2)) (q (w 0x69c0dd883885bf 0x18642b486168377 0x13ec06187188ad3 0x1c662ac8a8c8c2f) (w 0x1fd23fbc7970cc1 0x184422647f589f6 0x7ca3fdc39903ba 0x7ce3bf85990416)))) (q (q (q (w 0x298c67083570e59 0x1cb62cc8a3b129e 0x292c44d89cf0bb1 0xfdc1fc897312fe) (w 0x1afc18485550e66 0x155637e86850442 0x1a2466285210925 0xcc44ed45218052)) (q (w 0x88c11285408bb3 0x23e428a8f1301aa 0x168c6e0451588e2 0x55c16a80af014e) (w 0x28ec4a78bb10a22 0x180216ac45b09de 0x14422a0c1ad1e32 0x36d43e747fd8f9e))) (q (q (w 0x124c47a8a3b129e 0xa4346845b1bde 0x253c6da87fc8fff 0x1ff6346845b1476) (w 0x1ea43ad82ed1331 0x116c3bf86b720b2 0x35d478d8eee85db 0x16643d4480187f2)) (q (w 0x404c29e88389007 0xd0c1f88b508a7b 0x201e2ef9144900b 0x202e0dc83130745) (w 0x1afc1a08aaf0f61 0x409403f84e8902b 0x2e8457248178ea2 0xc0437f87329033))))) (q (q (q (q (w 0xa5435b8d7317ee 0x1bfe110868b0e4a 0x3dda40dc0031361 0xe647cf4821877e) (w 0x20be3478a069053 0x20ce110821709c6 0x196241fc47508ed 0x1a3e3478a07220a)) (q (w 0x27c45068b77105d 0x21164198a0f0002 0xf442d08fb510bd 0x27cc06289c31756) (w 0x11544d980a31be6 0x19745b883690d52 0x21264ed83510cb2 0x232445680370579))) (q (q (w 0xfc43d88993133e 0x5ec420484f878e 0x233c41d8b491ea2 0x1f244d689ab118e) (w 0xa5c35a86c91202 0xd0c3bf85a1109e 0x120c4fb417b87e2 0xa9655382a519fa)) (q (w 0x10ec22182f71e6d 0x16644f981f719ae 0x1ec413880330b12 0x22944c982b5057a) (w 0x5ec4e18a2b054a 0x276c42489eb078e 0x92410e821714e6 0x44f8824f049a)))) (q (q (q (w 0x1dfc34785670442 0x1c9c4198a0f108a 0x270c1d3865882f7 0x7de06180bf13e6) (w 0x1aa47f687b30f5d 0x27cc23a8659086a 0x26cc1cc81f70ae2 0x7de064853101aa)) (q (w 0x1aa439f87130f5d 0x118c24b86a50cb2 0x7dc4fb84830bde 0x16cc0b641f78c86) (w 0xfc401980371386 0x75e0eb89c2849f 0x44f88037049e 0x28ac15e424f87e2))) (q (q (w 0x93e1d58119049e 0x7dc5a488bf1196 0x229453989db078e 0x27c41268249042e) (w 0x1dfc34782210002 0xfc41a1817b108a 0x7da152c833141e 0x1dfc00089f1078e)) (q (w 0xa948b48a4b1692 0x21143478221042e 0x7de4198a0f02f6 0x29cc4ed83c7049d) (w 0x264c4cf88c9115a 0x9241a183f103ee 0x21143bf868f049a 0x7de0bd8833141e)))))))) (q (q (q (q (q (q (q (w 0x157c2f980310e55 0x1cfc35286370c66 0x11dc02684970e82 0x26242858475024a) (w 0x16bc3d08643093a 0xa7432c8c83024b 0x27ac507800113e2 0x9140bd81f722d2)) (q (w 0x1a3c1108833042e 0x1b143d7417b905e 0x1e4c80341f78efe 0x2d244e383aa8493) (w 0x1dfc1a183f1078e 0xa966158008849f 0x5ec17bc68d1401 0xe9e81589ea82f7))) (q (q (w 0x3f9434e91530551 0x17ce24187368ae3 0x252098c4010261 0x142c4fb468f87a2) (w 0x276a34ec7630ece 0x1b544ed46b58dba 0xf601e89da8d93 0x26ba36acc4713b5)) (q (w 0xd0c54246dd8002 0x1cae57f844a8e27 0x3f8a39bc3091d19 0xcc637583311776) (w 0x276a18dc0530635 0x7741cc86eb8e36 0x1d063c38da68e37 0x1b2e47f89690d95)))) (q (q (q (w 0x137439c806b0c29 0xb0616089da80d7 0x31da143c28713b5 0x20644ed46159f7a) (w 0x244493853e8e73 0xd2c08e80a509ee 0x13de4608b488123 0x1eba29fc2f508fd)) (q (w 0x2c8c4ed47879bb6 0x1f261cb902a8f67 0xdf240cc0a71845 0x404478d88339002) (w 0x204402f8824908b 0x824823830705f6 0xfa434b82551912 0x35ea02fc2210052))) (q (q (w 0x1e5c1da48498046 0x253c5129016909f 0x2c92429c5991476 0x215e1fe8fbf05ca) (w 0x276a197c32f13b5 0x1b9c4ed432d865a 0x1b8637089da8dcf 0x276a368c6d113b5)) (q (w 0x1ba44ed42cb8596 0x12602489da8dd3 0x276a163c2c713b5 0xa7414c42c98592) (w 0xcf614e833c8533 0x276a194c32913b5 0xa74377428b8516 0x1bce14e86f28ddf))))) (q (q (q (q (w 0x276a378c29d0de1 0xa3c4ed428d851a 0x13614e804c851f 0x276a18fc31f13b5) (w 0xa244ed4285850a 0x11602289da8513 0x276a432cb0513b5 0xc844ed426584ca)) (q (w 0x21b614e8c2e8643 0x276a437cc2d13b5 0x2f844ed487598b6 0x220e48289da9103) (w 0x276a443ce0913b5 0xa74720488994f2 0x223679e89da9117 0x276a447cc6913b5))) (q (q (w 0x318c4ed4897a17e 0xc7618e89da913f 0x276a0bcc17913b5 0x23c4ed48a3957e) (w 0x229650189da811f 0x276a021c04313b5 0xa740af486b90d6 0x22ae7e689da82bf)) (q (w 0x276a255c4ab13b5 0x17a44ed400b8016 0x101e20389da8bd3 0x162085c10b13b5) (w 0xb0c4ed4059853a 0xe461c889da8587 0x276a457d17513b5 0x1ab44ed40b38166)))) (q (q (q (w 0x22c65dd89da8d5b 0x3820c9c29d0325 0xa7409240e1853a 0xa7615289da824b) (w 0x149a152c33113b5 0x1962198c4c1098a 0x116c29044c18426 0x22ce06a8c908a43)) (q (w 0x27ba455c7931155 0x2064518481b9036 0x55c6b98dc50b46 0x253c3fe8db51726) (w 0xa444988991476 0x1bfc1bd415788b6 0x34c22c84de8dff 0x22d605e8d3a89bf))) (q (q (w 0x1dba38ec3c30e39 0x2c7468948bd877e 0xefa467c1b30b42 0x39a2468c7690216) (w 0x234e0d68a9d1c2a 0x235e5e38e15174d 0x236623380af1765 0x2092146c28d0d4d)) (q (w 0x3a4a46dc811034a 0xb6402748dd8d0e 0x11340e381d8809f 0x23ac1c081d891d7) (w 0xe061e8854883b3 0xe3658181df0719 0x152622982c30895 0x48609088691071)))))) (q (q (q (q (q (w 0x3fa434c28705c1 0x1582475c0cf014a 0x18de31b86330bde 0x60a28ec0a50a39) (w 0x253c51d8db51032 0x1b141e882d291f7 0xa9425148ff8416 0x128c19688b09203)) (q (w 0x1e5401e89011396 0x1b843dc81cd0f26 0x206c68a89ba865b 0x206e07985c11306) (w 0xf440d82a51659 0x5444f981cd0f26 0xcb437087b90e72 0xb740318886865b))) (q (q (w 0xf415289b30732 0x54437087b90f2a 0x1ee40e689f1065a 0x5a44f2403d8dc2) (w 0x7361188d7480c7 0x8c618e90f31fb9 0x17a152c3cd0129 0xf4a02fc0291032)) (q (w 0x138435642dd8c16 0x381c3628edc863b 0x3dd2196ca63129e 0x2342255cc150956) (w 0xf3438f460b89fa 0x1c7e0618d608dc3 0x8d429c832f05c1 0x8d632f828b06ba)))) (q (q (q (w 0xe36321838d0f8d 0x1ce632186a51111 0x270a40dc3c91451 0x37c0f248b1a0e2) (w 0x392c61a40df8612 0x15a62b486aa91a3 0x214c288820d0f9d 0x14464a78a3b0b32)) (q (w 0xe743e7cacf1ee9 0x1afc694439d86d2 0x220c7dd48538612 0x24162df89c29203) (w 0x26a416c82d1325 0x2c241dd83b3032e 0x243e1928a0e9213 0x28c05f8bb51385))) (q (q (w 0x246606289c29227 0x118a490c00113e1 0x8ce24b87670466 0xea47a882750eed) (w 0x18ec359864e8eef 0x1a9431587108c9f 0x2c400d881c8e23 0xa8c36381bd0eee)) (q (w 0x3a0200dc45b0f16 0x18fc3df42a38c7e 0x3ba151c2a30b82 0x24e0c58093030e) (w 0x3212077cf550545 0x3be31f80ef0b62 0x62e13b82791461 0x40b2151c79b0649))))) (q (q (q (q (w 0xc9639386431242 0xf641ed860f13d5 0x183e4908a0f13e2 0x18fe1d48ca90755) (w 0x11320e8c1d10461 0x19040f642318732 0x19062dd8b6e83db 0x1a62f780690b0d)) (q (w 0xb0240ec5250cb9 0x9961328329172e 0x19c22dbc5b71385 0x270a491c4fd0f2a) (w 0x1fc41fa45b98b72 0x1b642b88469090e 0x28343fc80ef1fca 0x20bc07289f10d0e))) (q (q (w 0x17b44d6828087eb 0x1dbc3d089eb078e 0x9144f2823d03fe 0x2f46af41ff89fa) (w 0x7fc71684b30012 0x10d488286b5141e 0x7fe21584970dea 0x18c423182370d49)) (q (w 0x10142ac873f1eee 0x6b407e87b0880b 0x31406489c30b42 0x316294898b0146) (w 0x26cc014840512fa 0x27ac1e3865d06de 0x1dbc2be87a10af2 0xfd40ff8475199e)))) (q (q (q (w 0x1aa434380e513e2 0xbdc88284fd0d6a 0x168405188d281fb 0x2dc44e189b306d2) (w 0x177475989eb2006 0xc9c0ef808683ff 0x13417581310a72 0x1ad436d9003024a)) (q (w 0x27ac51a88b2809b 0xc44d98029009a 0x283c12281ff07d6 0x5ec018c9e5220a) (w 0x1d8c7a4869d13ca 0x27c41fa80fd0ece 0x13617b868701ca 0x312043c97d0cb9))) (q (q (w 0x15e41b789b30052 0x13f4241850b0afa 0x3d2410b8030818b 0x27dc21584770ec6) (w 0xf1c4f5403188ea 0x142c06287a101fb 0x1cf466780870062 0x1ad4882804d064a)) (q (w 0x3944f883f50d52 0x1a9a026c2f70d0e 0x13432c408785d6 0x2112026c82f05ee) (w 0x24fc4a58a4b1056 0x3b4405580a507f2 0x177406a88d300c2 0x41044e140e58b42))))))) (q (q (q (q (q (q (w 0x366c29987c6824b 0x42820ffc38f0c86 0x13464143f5999e 0x11de15f89e4809b) (w 0x2caa299c0291365 0x1fe412487f91306 0x15c63598fb28493 0x16644e182491419)) (q (w 0xe640ec42498b36 0x13602682f683b3 0xe82031c06313d5 0x5c44e143a18786) (w 0x24544a8851682e3 0x3a5c27145179332 0x27da254c58b0952 0x1094254454d8a9a))) (q (q (w 0x45078325090a 0x2ce05989c28953 0x13b4277846f0a99 0x246a042c597010a) (w 0x1e1422d851903ea 0x169c4f289eb07b6 0x33020faca0d079e 0xd0c3b883af07da)) (q (w 0x283c1e780b28a9b 0x902059c92113e2 0xa2c44f83f517a2 0x30543ce9119016a) (w 0x283c1cd904f06a2 0x162e65783991242 0x12bc120805710c9 0x412c3c8424187ea)))) (q (q (q (w 0x9c41d48785141a 0x2d44e183c10482 0x2484507839b017e 0x22fc46583db0686) (w 0x27ac0458a4b11be 0xe644f88ad90b16 0x3614657904f13ca 0x1e44258800c816b)) (q (w 0x1e343c78a0d0d96 0x251c1d4877d0f0a 0x239447388c91176 0xb8c20e907711be) (w 0xb2416582711a6e 0xc4c3228921141e 0xf6c1a1839f140e 0x4292006c9f113ca))) (q (q (w 0xb8c05f81c11bea 0xb2416589c31a6e 0x413c1cf800d0782 0x45a44f8839b15b2) (w 0xe644908a0f090a 0x2d428486ed195e 0xb241459118801b 0x2e0c50641c1982a)) (q (w 0x2fc4e18e610f22 0x2484507904f13ca 0x20bc4f88a070626 0x7044f5800d15b2) (w 0x1bb4657839922d2 0x152c087400d8a12 0x12dc3e8847504d2 0x2b541b4829b0ed6))))) (q (q (q (q (w 0x1074040807d001a 0xbac69b82e3067e 0xe6c82782c90596 0x2484507848522d2) (w 0x1bb40e08caf0732 0xeea006c509016a 0x30542c191190516 0x1e6c5c189eb06a2)) (q (w 0x1aa43738213141a 0x12145038313001a 0x413c4f280b522d2 0x248450789f115b2) (w 0x2e0a006ccaf0732 0x270a040ca0d13a2 0x34ac6c280bf03d2 0x281c18980811576))) (q (q (w 0x344908a0f15b2 0x413c4f289eb07b6 0x2d6657839913e2 0x270c0fa8bc9011d) (w 0x28c88c80bf06c2 0x248450789f1209e 0x345008caf0732 0x21205ac0b51b0a)) (q (w 0xf6c1a187850742 0x21604588bf14c6 0x1ecc16480771675 0x22e3ce828b113e) (w 0x16242d381d11385 0x446460a41c18b32 0x248450780b50116 0x962045ccaf0732)))) (q (q (q (w 0x40b437140b59e36 0xc4c04041d1940e 0x350c25440818e4e 0x21450389290f36) (w 0xe7c04083c30f0a 0x27c456c904f13ca 0x32bc1cc8921141e 0x2834045800d1402)) (q (w 0x24544a88e048103 0x1aa43d880859332 0x270a0e0ca0d0382 0x70405983cf1c46) (w 0x3450089f115b2 0x2044f58a0d0116 0x24a2040ccaf0732 0x283c503902d0546))) (q (q (w 0x46147308d2a8167 0x4464598828b1262 0x22c45286a9182a 0x281c34589f10626) (w 0x24845078bc9011e 0x32bc56c80810732 0x270a006c00d1402 0x126405f84eb0366)) (q (w 0x166c51e41c195aa 0x2fc27689c31ad2 0x356456a81c10146 0x27ac1ed8ad90626) (w 0x281c82789e5001a 0x24845078bc9011e 0x32bc1cc89f10102 0x34ac35c400d999e)))))) (q (q (q (q (q (w 0x2045e488a5001a 0xe644908a0f0116 0x16bc294400d995e 0x22040c4fd0abe) (w 0x27cc045c585116a 0x1fc43a4400d801a 0xa944708ec0811f 0x25444941c1860a)) (q (w 0x27c41e680290a1e 0x27c45c189e4812b 0x7d617b900c83d3 0x16643c283c70c8a) (w 0x9e41a58d228483 0x9a64128ac71022 0x35cc0fd824d0569 0x82c31e82770692))) (q (q (w 0x93619482c083f7 0x4860d181210755 0x283a14dc5f5141d 0x2247ff42e38ca2) (w 0xcfe0148ba70206 0x5f2028c25100a1 0x6ec563883104f2 0x10dc0d38ee51aa2)) (q (w 0x19e0338fa282fb 0x1c0456386af02f9 0x10bc1ee81e520fe 0x127c099417d861a) (w 0x32dc3388f088267 0x13ec0f3879b2206 0x121421481d508ea 0x914417868709c6)))) (q (q (q (w 0x6b40ac404d809a 0x1ee450641bb815a 0x27520eac6a90d8a 0x184464241e59832) (w 0xd262708f8684a3 0xc424185ef0809 0x441415186570e7e 0x361429185250cb2)) (q (w 0x3bc5068ccf08da 0xc6192834913aa 0xd3c03282e50711 0xec38642a3871e) (w 0x11d201dc15302b2 0x171c45741598a16 0x3a42fb855085cb 0x17c450740e98ef6))) (q (q (w 0xc0e1ef83028697 0x330a108c5a90421 0x1d9474542d985b2 0x3c404d809c8713) (w 0x2762af83fa8137 0x1ec21d0c6d30d4d 0xf0e2c485bf15f6 0xfca1efc7691cb5)) (q (w 0xd44305407980f2 0x9462d8825087e7 0xb0a1d0c7930741 0xd7408542c395fa) (w 0xd761c788568217 0x1c8a007c001001d 0x1a2c39b43fb8ece 0x10763c68570880b))))) (q (q (q (q (w 0xc0a0ddc59b0375 0x33c04843038782 0x33e1e788ce8123 0x2aa2217c3cf1a01) (w 0x1f3407043f787ee 0x11b6343869681c3 0x8aa01bc3c5006d 0xf14162422b8f06)) (q (w 0x41e1e78106858b 0x1dda24cc5030a79 0x1dd450744a9878a 0x12c63b98a0e895f) (w 0x283a25bc799141d 0x121450744e38f36 0x13ae3f78a0e890b 0x283a294c7eb141d))) (q (q (w 0x104c507453d8fe6 0x152e3ec8a0e8827 0x283a214c429141d 0x1c5c50745718e1e) (w 0x16163ed8a0e8b07 0x283a204c409141d 0x123450744038806 0x162e2ff8a0e891b)) (q (w 0x283a2cbc5fb141d 0x1064507441b8836 0x102e2058a0e8833 0x283a206c40d141d) (w 0x10545074417882e 0x16c62fe8a0e882b 0x283a245c48b141d 0x17e450745bf8c3e)))) (q (q (q (w 0x17be3f28a0e8b8f 0x283a2f8c7e1141d 0x1f7c50745f58fc6 0x17e63f48a0e8bef) (w 0x107a2fdc7c10c0d 0x1f04210441f8f82 0x108e3e084228843 0x270a2fec7c10c11)) (q (w 0x49c4e141298252 0x5860b089c2824f 0x270a096c12d1385 0x17244e145cd8b9a) (w 0x12602489c28b93 0x270a05fc0bf1385 0x172c4e140b98172 0x73e0e789c28b97))) (q (q (w 0x270a0e9c1d31385 0x56c4e1416382c6 0x11602289c282b7 0x270a0e1c1c31385) (w 0x170c4e145b38b66 0x17162e289c28b87 0x270a0b5c16b1385 0x59c4e1416d82da)) (q (w 0x4de09d813682cf 0x31a025c13b0095 0x4ec0f040c78276 0x174e09d85d283c3) (w 0x78a2e8c13b0ba1 0x188c3a9413b8276 0x17fe2c185f083c7 0x17d2303c6d10d59))))))))) (q (q (q (q (q (q (q (q (w 0x101229fc5f70a7e 0x85c37a81231916 0x262a304c4350856 0xa6c23a460b832e) (w 0x187e24585f708f6 0x188e0148dc7174d 0x194627d833122c9 0x19542c489192145)) (q (w 0x224c4a7832d0d1e 0x2412196cc0b0416 0x14ba34bc58911fe 0x17c2297d0db120a) (w 0x4dc1de46a78826 0x1abe1a5853e877b 0x5b2359c04502e1 0xa6c4c5416d808a))) (q (q (w 0x1f2a35cc4fb0ab2 0xec63c583b11a8a 0x12a22e6c5cd0f7d 0xd0c1f8803b0362) (w 0x27940f582f71ba6 0x3cc1ca91192252 0xf41e28a0101de 0x21dc52080a30ff2)) (q (w 0x244448d89171192 0x3bc1cc83651226 0x34544d9403b9402 0x27ac5d189d50076) (w 0x44543b5877d1402 0x2f5c8178f470b9a 0xaa407784a50dbe 0xee25187f913e6)))) (q (q (q (w 0x127c24386cf011d 0xee3fc80ef0076 0x112c119818d0845 0xe5c3e484f506ca) (w 0x23e19b87f91ac2 0xf410581d51c89 0x27cc2cd87f91402 0x16e43dd41b181de)) (q (w 0xb12119c7950ff2 0x22a41e283f119ca 0x82c6f089eb119a 0x27941cc81d903aa) (w 0xafc4d9803d08b6 0x6c405880ad1402 0xaa417b89f30466 0xee01d87950ff2))) (q (q (w 0x6341368adf0845 0xe5c27a81090896 0x27540b78337011e 0xba01dc03b0ff2) (w 0xbe4fb855b01c6 0x2142047c7f902a1 0x1b1c2cf803f08b2 0x9c183883a81c7)) (q (w 0xee047803a804f 0x6c6445886d08c5 0x1d3a0c8c1990321 0x3d4a0ccc6df09ca) (w 0x6643dd87b90aea 0x1034205832700b6 0x2f2421485f10bee 0xee3fc803b090a))))) (q (q (q (q (w 0xd4c628851b06d1 0x3f607e8a0c8333 0x17bc215858b08e9 0x14f42428327081a) (w 0x12dc25142338852 0x6642e7426d89c6 0x102c2ba861d047a 0x1d4413685f10bee)) (q (w 0x14f421482330972 0x173a0ccc03b090a 0x26ca119c5d3121a 0xaa650089d50ffe) (w 0x114c1cc8365941a 0x18ac23a850b13e6 0x128c21586cd0466 0x1d2c2c4803b06a6))) (q (q (w 0x18aa243c751099a 0xbc43a8844f09d2 0x121e243823d00ae 0x314411e805709d1) (w 0x129624385770ea2 0x108c0cb85510e09 0x189c2278b0305e2 0x15dc252862b09ce)) (q (w 0x1d440cc84870aea 0x26cc3bf8f9a832f 0x26ca0ccca0d13ee 0x27944f589f70072) (w 0x14e41b480a30073 0xe6417584e705e3 0x1d4419d82f0890f 0xe641758643090e)))) (q (q (q (w 0x121e40e8c8285e3 0xe4119857b0775 0xbac17883690146 0x13141cc87630ece) (w 0x14e419d84be8073 0x1d8c3b3842705d6 0x18d2119c6431e92 0x10ec178c4e70ac2)) (q (w 0x15ec2d78c4b0a6e 0xd4425185750af2 0x13141c6864303b2 0x12961cc8560884f) (w 0x7dc1f883431059 0x27ac4fb80fd1366 0x128c3668a0d1402 0x162407785b313ca))) (q (q (w 0x1b4425141f7898a 0x7de26285b303ee 0x28344f583c90331 0xe3c07781f70d52) (w 0x129431a44bf8732 0x1a9420084e70bf6 0x12841498c6103e2 0x27cc25f8351084e)) (q (w 0x3e7c0fb41f18c86 0x7de0f881ff071a 0x3c2213cc8302bd 0x12bc2fb44a58c2e) (w 0x9bc273802c897f 0xb8c25f402d8ea2 0x9b448784a2897f 0x1a9437544e985c6)))))) (q (q (q (q (q (w 0x18740cd867a8a73 0x167e24285f70be2 0x1736206840b00b5 0xbc230bc1d708a5) (w 0x102c2e684b10d4a 0xbc632185ef0bee 0x19ee19b86430059 0x1bcc32e8ec708d5)) (q (w 0x1b1e7638c8288d7 0xbd42c187c71241 0x26cc00189f08d97 0x128c2d789f30d9f) (w 0x131436585390da3 0x11ac29ccf9f0d3e 0x11ae262869f01de 0x131429c86750de5))) (q (q (w 0x2229cc69f01de 0x16cc65680c7200a 0x131423585390946 0x298c20740c78d3e) (w 0x1314368440f9476 0x1e04167446b8d3e 0x3cb412c87af08ae 0x258c4ad889b14c6)) (q (w 0x257c23880d90cda 0x18d4343855d13ee 0x160c21481c90442 0x159c2ba85b307a2) (w 0x24844f889e5060a 0x27cc56c84a3001a 0x1bd426286a90b12 0xe4c39f869f0e7a)))) (q (q (q (w 0x128a06cc0c708d6 0x36450642cf8b5e 0x1a7c26280ef059e 0x115e0778a0c81b3) (w 0x3244f583431cfd 0x12c42fa85570806 0x88420885610052 0x2b42c186a50c6a)) (q (w 0x103c45f446b9366 0xecc4f583c91ada 0x11ac20f82f505de 0x1cfc34f86a90b12) (w 0x15ec2bc857508ae 0x27541c789e50aee 0xe644d980ad072e 0x1cf44f980c701b2))) (q (q (w 0x8f41fa42ef8b66 0x6c665b85050362 0x23d42478dbf0201 0x28043fe845b10be) (w 0xa40d886b505ee 0x10a424b81f10906 0x26cc4ea80ad05de 0x15d42bc85770b66)) (q (w 0xe5c1c7869f0b12 0x115c06380d90732 0x1a7c26284a313e6 0x31e262869f059e) (w 0xd9a06cc4c5059d 0xe3c1a786710a36 0x3620d8c0d90d42 0x141c0cb42ef8996))))) (q (q (q (q (w 0x13ec6288008832f 0x31c177846308ea 0xd8a177c0d90d42 0x31c07789d50072) (w 0x121424181b10ece 0x120c01cc0c7107e 0x16d400441b185de 0x142c01c41b18362)) (q (w 0x6c41aa84ff0ede 0x2f42c980d90d42 0xb201cc1b106aa 0x128444386f30d8e) (w 0x185c3a885d50c56 0x13140778397066e 0x36601c8643018e 0x185c44384270ba9))) (q (q (w 0x131407787470c56 0x320a0d8c6430072 0x3f40fa42ef8072 0x7d63bf89d51402) (w 0xbbc3e385cd141a 0x6c43a885d90676 0x31c2c480ef071a 0x364321803913e6)) (q (w 0x65c0da81f48363 0x16240fb848308c6 0x1bcc3508439018e 0x13140af85d5141a) (w 0x3642ec81b1071e 0x3bc321803913e6 0x6d624285f082bf 0x10e437986a102be)))) (q (q (q (w 0x31c26280ef0bb2 0xd920afc1b10c86 0x3bc0af8751099a 0xe44f980c70b12) (w 0x6c41cc80d90c86 0x15dc628819682bf 0x120c23184a30af2 0x57c36684e903e2)) (q (w 0x31c26281b1071e 0xe606c80390c86 0x1ff422d80292295 0x28344d989d51402) (w 0x3f481a89d481b3 0x27942d9892906be 0x209c28c81ff015a 0x2ef422d89551c06))) (q (q (w 0x28344d98a010efe 0xe4354858901de 0x57c33f8a0082bf 0xe5c33d415f8072) (w 0x1a1c06389d5032f 0x3d0441b41b18072 0x27947ff838f0ef6 0x17c08086231aee)) (q (w 0x224c3ad84f31332 0x3e6c45f895b10be 0x103c5f887af0332 0x16cc01483d1015a) (w 0x44144d989d50efe 0x1ad40d88197141a 0x1aa42c480ef02be 0xaca0afc039018e))))))) (q (q (q (q (q (q (w 0x2804494863907a2 0x15b4506877f220a 0x57c4f985af120a 0x20a401c858901de) (w 0x1bcc2d78c8282bf 0x65e25080ef098a 0xbc20ccc00d0d9d 0x152c0cb81990e36)) (q (w 0x16bc4f985790aea 0xc9406385ef0bee 0x2482063c5790aea 0x31e063819782be) (w 0xcdc30b856d0ba9 0x131407789d5072e 0x31820ccc0c7064a 0x6620d8c3510806))) (q (q (w 0x27ac07e87850566 0x162401c86390362 0x128c49480ef141a 0x31c8828a01098a) (w 0x85c30f4039832e 0x82c182848504b2 0x6661e682ad05ee 0xde404684591461)) (q (w 0x1934103820f0456 0x26141a183db167e 0x167c4f2867f0c72 0xc940cc89d502de) (w 0x128c34f86a10d22 0x23245258197098a 0x25444cf889b1326 0xf343c287af1332)))) (q (q (q (w 0x2804494803913e2 0x3bc50680c7220a 0x6664f586a90b12 0x1eba0d8c4af0d4d) (w 0x264c475864d0fa6 0x22dc111885d129a 0x6744d981f19e26 0x18e433f8635162a)) (q (w 0x6ac0f841f588e2 0x24140fa855f1366 0x11c431c867f0b12 0x116c2778e7683e3) (w 0x275427381f113e6 0x10542c28e7900b6 0x27dc1ea83d9082e 0x1214258867f0c72))) (q (q (w 0x1a8c34886a90b12 0x27c41e691051402 0x3bc50689290072 0x6640d889e506a2) (w 0x128c350869f032e 0x7c619284c5018e 0x43c56c80170a1d 0x3cb448488930222)) (q (w 0x175422d86cf017e 0x27c41e6858913e6 0x22fc41e4111941a 0x39e447f8c030c3e) (w 0x7d61e682f70416 0x89438580a521e9 0x3c4c75e8d030446 0x26cc0d5801501aa))))) (q (q (q (q (w 0x167c58a867f0c72 0x1dbc27681f513aa 0xf644fb8111120a 0x175c310861b0536) (w 0x27940f885f70be2 0x27c40cc83510362 0x1a8c50081970072 0x441434886a10d3e)) (q (w 0xc9406389290946 0x16240778727141a 0x1c6201cc4c50d52 0x17da063c29b0962) (w 0x65e14d81118962 0x12a20ccc00313e5 0x119425441b187e2 0x301a0f8c3f1058a))) (q (q (w 0x130c0b841f59232 0x241448c81f50a5a 0x7de44f8f7483eb 0x24641504223982a) (w 0x8ae2ac8650844b 0x17c2150c2870769 0xcf2162c4290a7a 0xb142f88451091a)) (q (w 0x12dc043847a85df 0x17c2043c4850916 0x234485442f18852 0x1a245004325861a) (w 0x4c503433b940e 0x3bc45234013941a 0x3d4219ec3ed07de 0xd56518870d0f1e)))) (q (q (q (w 0x972071c4cf01c5 0x3344098219040a 0xd8e1dc90110046 0x88a1b2c535113d) (w 0x9b416242238a6a 0xeda1bcc4850b9a 0x12142fc43b38132 0x105415043f58852)) (q (w 0x105c1d942a18a6a 0xf9c11143b38a6a 0x135c3eb43e787b2 0x40bc0c985d0881f) (w 0xcd20c9c7bb0f72 0x74c02d433583be 0x74c440872a884f 0xa8a203c4070386))) (q (q (w 0x14da151c409095e 0x1240b8415d82ba 0x12c40ca44578b92 0x65629a85ef0be2) (w 0x220402d81d3089d 0x118e1a882a10766 0x1212150c3510541 0x17bc1da85f5035e)) (q (w 0x18943a741af8a6a 0xfdc18d4465889e 0x32840e68e9487ef 0x97a0e6c25317fe) (w 0x20ca129cf1b07ee 0x7341298f1b01ee 0x18cc01c874e81ef 0x114c206832688d7)))))) (q (q (q (q (q (w 0x14f41cc81cf089a 0x123e1938a2c839f 0x1eea01ec7f90079 0x100c2fa44978b8a) (w 0x132e2e6844e898b 0x2202274c4030be1 0xa2c00445058b8e 0x6942f08ad68a0f)) (q (w 0x173c2838874834b 0x5c40b3812d0252 0x104c4254507808a 0x14d420a85fe8a1f) (w 0x1e0c3c282dc8a33 0x3b7c3d481fd08c2 0x12ea16eca63129e 0x28ec3ad84f31862))) (q (q (w 0xecc02d44bb929e 0x12dc30f43b38542 0x34b424b4537890a 0xc4d944979792) (w 0x1b3c07389f28a73 0xb743d844a7894e 0xbdc04a42dd94c6 0x198204ac9b31402)) (q (w 0x128a2bbcbc91a5a 0x78a2bcc6ad0452 0x171c1a583211252 0x12dc20d857883c7) (w 0x12fe25f85ef09c6 0x15e630386d50945 0x161625b8571032d 0x644318808303c1)))) (q (q (q (w 0x161425184e30b5e 0x1ae427d85590c5a 0xffc80641918536 0x151a1ffc6c508b6) (w 0x169c10f899912a2 0x169c27783fe8b27 0x183a1ffca01001a 0x44c21689e516fa)) (q (w 0x15bc56e80a3028a 0xc1410583cf08b6 0x23842c98a070d8a 0x169c00688ff1126) (w 0x280417b83ff13ee 0x27cc4f884a7079e 0x13bc74381428227 0x133431a414388b6))) (q (q (w 0xbd439a81c9028b 0x15740cb85f50dea 0x50c4fb84b10536 0x22b44138977057a) (w 0x151c4ab895512a2 0x281c17b86bb0416 0xc141e58bc901de 0x27c4253800d141a)) (q (w 0x44e0898a0113e6 0x281c00685931419 0x129c0898d2d05c6 0xc4d98a0113e6) (w 0xad2089c9f113e6 0x22b44a881e90a3e 0x22844cf89990726 0x5c0298107022e))))) (q (q (q (q (w 0x9840ce81a105b6 0x224c6d084370246 0x82c0e082a511c2 0xc4c35b80c3001a) (w 0x14e1e7855f0d16 0x11ea083c5bb059d 0x286c7034123890a 0x22444498a4b129e)) (q (w 0x48a0a1c20b04b2 0x183c0a1821708ea 0x1b141058c110852 0x16140834123801a) (w 0x297c4f2812306de 0xbdc503902d060a 0x129c5008053001a 0x3c2029c11313e2))) (q (q (w 0x67408781170706 0x171c1ec8017085a 0x226c2fb85f104c2 0x128c4ab869f11d2) (w 0xe2422a8b1b0caa 0x2dc38a836f013a 0x1aec5e48d2d0b7a 0x2834040820b0796)) (q (w 0x1a2c18980c3001a 0x157c4f884a71402 0x283205bc11300a6 0x14c05b809f813e) (w 0x2de1a8839c80a7 0xc4c1b68b8313d6 0x104c0fb410f8d6e 0x206c3be89eb182a)))) (q (q (q (w 0x238453182a510ce 0x43c4d989e520ca 0x43e1e7868b0d6e 0x12a091c6990e15) (w 0x1d3c16381d109c2 0x48c63a84290166 0xc0c138884112e2 0xc4446588b90752)) (q (w 0x22fc46182f905fe 0xd0c4fb8be51ed2 0x27ac0c8878507b6 0x26cc1e780b7140e) (w 0x28042538113021e 0x48e1b689f100a6 0xdf43ae817b1c0d 0x2384525894f17ca))) (q (q (w 0x27dc21680d511be 0x304450381910c1e 0x48c10583050d8a 0x43c4d981ab079e) (w 0x27c40298a010226 0xfcc3b74123894e 0xf7a0a1c4af0a6a 0x44c2f885ef03c6)) (q (w 0xc840e8805a833b 0x3dd40ce841b0832 0x12bc05984290fda 0x44c8168a070322) (w 0x128a0cec4a700a6 0x12dc2e38929063a 0x6862f885ef09c6 0x9520e0c8dd13ed)))))))) (q (q (q (q (q (q (q (w 0x20ac44d80290e52 0x68437a81c112c6 0x12bc4d981ab199e 0x7068168a070322) (w 0x139c2bc834b097d 0x72620c841b00b6 0x29440e486f511b9 0x7041ec842d11be)) (q (w 0x6444fb89b30356 0x6820e0d02d140e 0x12420d0c4af0392 0x11c41ad810309be) (w 0x258441588f90052 0x237417f831112c6 0x68437a86810382 0x6444fb819d0c72))) (q (q (w 0x44c50089e5140e 0x27c402989b30356 0xf3c04a902d094e 0x14c087902d0246) (w 0x44c25389f11402 0x44c2bb8a0c80a7 0xdaa029c9d500a6 0xeca04ac0bf15b6)) (q (w 0x14e44f940bf86a2 0x44e00689b2821f 0x14a091c1db0d35 0x22dc4a24191964e) (w 0xf9c60a84710146 0x26ca0cec0d50956 0x27c40298245001e 0x175c0a240538322)))) (q (q (q (w 0x247c47a8c710926 0x1584014845b05aa 0x51634589f701e6 0x132a0c8c40308c5) (w 0x281c05985d903a2 0x354277824b028a 0x75c2df8a0113ee 0x1ffa0d0c9d500a6)) (q (w 0x18d431884cd0b12 0x3cc313901e8383 0x4e436b82ca8393 0x7240b8816d0172) (w 0x10342e68881008a 0x14c2df819103ae 0x23dc24440b98e4e 0x8742e185210c66))) (q (q (w 0x11fc12f81730946 0xc7c27184b70dea 0x17d42f782f91102 0x55c0e080b9089e) (w 0x12c429881d70052 0xd0c3c281a10536 0x16fc4f9819113d6 0x1adc393811300a6)) (q (w 0x2754500868b141a 0x74401c86328173 0x176422785cd09ce 0x68414d80b9140e) (w 0x6444f583430f0a 0x75c2df89f3141a 0x279205cc11300a6 0x16fc05c816d8546))))) (q (q (q (q (w 0x75c0fa40b980a6 0x75c0fa80b88343 0xa6c4fb40b980a6 0x27ac07e846b008e) (w 0xf642018429099a 0x23e42278a070926 0x9844aa82f90612 0x116c1af81570caa)) (q (w 0x14c2df82f70052 0x280450686c50416 0x27cc4ea88b11366 0x5b405c805303ae) (w 0x75c0fa80530b7e 0x14d4262404780a6 0x70620182308173 0x26644a8845b0ca9))) (q (q (w 0x7044f587850f5e 0x1b141e881dd05ee 0x280408989b30416 0x7062d380530b7e) (w 0x1ce42278505035d 0x100c1a882a10d4a 0x38144f941af8b7e 0x1ebc4cc891512a2)) (q (w 0x1e141e489f30b4e 0x76e2f582a88393 0x274402985d90b7e 0x6bc4f581c90d52) (w 0x3cc2d380531402 0x275450689f30382 0xf442b741c9808e 0x2b40e4820b0d8a)))) (q (q (q (w 0x28344f985a70382 0x7060238a0113aa 0xa6c35c80930c61 0x3540a48c248127) (w 0x27dc2ac80928293 0x26643d785890292 0x3cc4ab89511056 0x29442341c986da)) (q (w 0x97431f854d06ea 0x22fc44988c91682 0x1ebc16989931332 0x1d6c3c283c90686) (w 0x217c61241e38e1a 0x28c4fb80cd1086 0x165480a86631f42 0x1d6c38681e30b12))) (q (q (w 0x331c22a845908be 0xa41a19031211a 0x98a0f1c68b1ae6 0x3546128317014a) (w 0x20ac4c98a4b0052 0x122c0cb41f5933e 0x16ec2d784a3096e 0x10d2049c5590126)) (q (w 0x2174525837b042e 0x11d40fa87af0292 0xa40e481e3041a 0xf241a189d51402) (w 0x12140d789eb0f0a 0xdb404989f701aa 0x6be02985bf01e6 0x10447b380c713ed)))))) (q (q (q (q (q (w 0x35435c89f68393 0x7240d741e38192 0x11942f741af93aa 0x10a405981d10b9a) (w 0x14c50385d90b7e 0x27540d780b38392 0x6bc35b80b2835f 0x27540e080471402)) (q (w 0x16fc0b68113141a 0x115404e40b380a6 0x82c4a786970caa 0xa6c091416d8d8a) (w 0x281c20685cd01e2 0x16fc17c830908a2 0x41c57140f183ba 0x48e061855f096e))) (q (q (w 0x6be24285cd05dd 0x157c33c80550949 0x8840d7405583ba 0x3c412d812300aa) (w 0x45c00b816d1126 0x19e40618aeb05ee 0x82c2df836d0732 0x14c0ee8a0113aa)) (q (w 0x279200bc9b30abe 0x14c4d980170e3e 0x5e0598a0d0382 0x226447f8b930291) (w 0x11ea02ac0291126 0x85c1848a070852 0xa402a825d1816 0x280410582f708ea)))) (q (q (q (w 0xdb404989f7090a 0x3c602985bf01e6 0xf6420182ab17c9 0x5b629a83d4822f) (w 0x171c1a584ff026d 0xd442fa876f076e 0x384a0d7c5bf0a6a 0x2534525837b0eb2)) (q (w 0x18e489f82210d02 0x28044ea81e301e2 0x3dd46b040f187a2 0x12bc03282390393) (w 0x3ff20e8c0530812 0x27ac3c281d10c72 0x3c44f284af06ba 0x283405983d1002e))) (q (q (w 0x280402381c113aa 0x17c200bc0530b7e 0x11e24284b70916 0x27aa059c56d13e5) (w 0xe5c19a40f1a06a 0x74608c816a8383 0x14c2df81c10b99 0x72c5b141c1802e)) (q (w 0x1e1a0fac44d0896 0x7de05685a708b6 0x38da10ec22f1ee9 0xcd42e642318662) (w 0x16fc0e087088497 0x14a00bc053002e 0x22943dc41c18732 0x9665e485bf04a2))))) (q (q (q (q (w 0x65c2fb80db13ed 0xd0c714869f090a 0x275450389e50b82 0x9643dc87bb13e6) (w 0x28044f581c11366 0x198420183d901de 0x5c5e480530b7e 0x4dc003886c81b7)) (q (w 0x4de34f86ee800f 0x96600b825900a5 0xbe44ea820b0a75 0x18844f9844f140e) (w 0x1ee43dd86610d52 0x7044d980ef1402 0x14c2df8bc901b6 0x4da0e0c259002e))) (q (q (w 0x17bc09bc7b9205e 0x16fc06d82590382 0x5c0778bc900a6 0x14c1cb8053071e) (w 0x17bc31087ba81b7 0x2f242df844d03ea 0x37dc08a89b28383 0x17dc04d85d70c36)) (q (w 0x65c3dd8e29090a 0x27dc1a185bf1792 0x27ac4ea8a0713ca 0x102420183d91402) (w 0x1f433089f3081a 0x114c1978137032e 0x36c0e085cd03be 0x16fc00b8bc901de)))) (q (q (q (w 0x12340da407d80a6 0xcd42e681c08137 0x5c06d807d0b7e 0x5b44f5401780a6) (w 0x3b0415a83d904e2 0x2e0c4cf88e9115a 0x82c36286e1079a 0x27942cc8113060a)) (q (w 0x28044f98017141a 0x153a029c9f113aa 0x85c5df825708c2 0xb5c050838713ee) (w 0x3b0415e82b507b2 0x23a4456889b122a 0x267c4cc8393034e 0x1b844d9842f0e42))) (q (q (w 0xd3c2cc86c5079a 0x2834089820b060a 0x12bc4f980171402 0x14c0b7805313e2) (w 0x1f6242876e80a7 0x3b9c470894f01d9 0x1eac1ab887d0eaa 0x2861e686c51e4e)) (q (w 0xad41ec827102d9 0x267c47488ad22ba 0xf3410589e50142 0x27aa050c3050d8a) (w 0xc1436280a103d2 0x4347cf40a18226 0x16b429684c302e2 0x280206dc0c3180e))))))) (q (q (q (q (q (w 0x2864f880170142 0x26cc0508a5f00a5 0x13ec3c44053941a 0x14e02989d48143) (w 0x27c4086c003027d 0x2dc031411580a6 0x20343588d7280c7 0xcfc71a80a500de)) (q (w 0x16843468605174e 0x36ac2188d511072 0x20ac4a889471b76 0x267c4cc899d11d2) (w 0xdb40a189eb183a 0xf3c66780f300c6 0x27cc00b81b91402 0x1b1421740638006))) (q (q (w 0x27c408a8063060a 0x283402980171402 0x14a4503405393aa 0x246406d8d5a80c7) (w 0x1214178406f8b96 0x280457c89f2816f 0x182206dc0170226 0x321c3b2897f0aa6)) (q (w 0x2804105822508ea 0x26cc82289e506de 0x5c06d85cb0f7a 0x14c08989f11792) (w 0x16e47aa8a0681b7 0x2f2403187bb0f72 0x280206dc05301b6 0x44c06d801701be)))) (q (q (q (w 0x75460840df93e2 0x238208ac20b060a 0x2dc1ec842d0c1a 0xc145e489e5022a) (w 0x281c2cd904f0416 0x5c0d98a0113e6 0x27c408980db0796 0x14c06f80631366)) (q (w 0x1d142b885f681b7 0x281a08acbc9212e 0x18c06d814382a2 0x301a06dc05301be) (w 0x37e84b8ad10a36 0x229427e83590759 0x12bc5e480df0f7a 0x27cc66780f3073a))) (q (q (w 0x213206fc9f10006 0x86c56483dd04f6 0x186451885df1dc2 0x284c50a8d6b0c26) (w 0x21844a386731c6a 0x238c47288e710e6 0x27ac1e08a9b11c2 0x162484b86910a1e)) (q (w 0x22920cbc3130372 0x37c0cb87bd1526 0x12bc5e4806f002e 0x333c02980f3073a) (w 0x36c4f8800313e6 0x12e02582c080df 0x1bc7e18b4313ed 0x333c0798bc9073a))))) (q (q (q (q (w 0x36c00189f300a6 0x82c207406f93e2 0x27c435d868b0626 0x36c00b8a0100de) (w 0x15c420d85f080df 0x12bc5e49097022a 0x1bc031814281bf 0x14c4f8800313e6)) (q (w 0x2fb2029c9d501b6 0x1ec470189990eaa 0x16841e787b080df 0x14c122800e81b7) (w 0x33a007c9f10226 0x24051886f0066 0x27ac1f380cb182a 0x914398890d02d2))) (q (q (w 0xe00189f3199e 0x128a019c5631c6d 0x1e1400c40cf96da 0x434891401987b6) (w 0x14a086c05313e2 0x5444f94115964e 0x18e50380630d9e 0x26ca0a1c6891cc1)) (q (w 0x280408a806301d6 0x43400783cb002e 0x4743bc817e81d7 0xc0c17e830b04ee) (w 0xd0c1ed83a9167e 0x4561e58785169a 0x17e420b84150055 0x10a44f585d70a6a)))) (q (w 0x2ef408a8a7b090a 0x264c46485a10366 0x26644a8899f10ee 0x1b1406d899d128e) (w 0x57 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1040449),(1,53198971625543881613213721),(2,14020097521898996146236),(3,72241361272592638654390301),(5,1031441426817392684),(6,1253420),(7,125357211500588),(8,38388006967745190874685481),(9,76171181509776764343525401),(10,31435797993660752312082437),(11,15301853280),(12,37782916652444048060506144),(13,2629997322422980476767145902879110829503468712519396466700),(14,402911604487639949898563575517626958413828),(16,703177749821777115434740514833),(19,15827743289148413550609),(21,22015920310911294102638937495068431514200109850653),(22,633898146676225420341676277856),(23,64382089120549229722501206),(24,4888588140412662560392964203135072),(25,564567156730378055689339863137),(26,11806479192865353621549),(27,777464730353653584870536093709),(28,132507057758304),(29,139104395731046),(30,139104395730988),(33,1153060609606721580),(34,79724055724060),(35,1153050709974827110),(36,112709404557340),(37,7527064309076066664477),(38,125908376428585),(39,38085295888491165583130640),(40,84631374634613207042621465),(41,125357211844734),(42,49350124902237514998642388631728398361),(44,1080961228623568941),(47,51513589123186028841003061666380062745),(48,4685909891718998056985),(49,1139516269042581616),(50,1107991623957405862),(51,12101532540045590142993),(52,5071147160726861759037939098255456),(53,7464798278087684779963301612978193),(55,309517654655852345189688967228),(56,126940162754778232313184264),(57,767553956484434837747664027652),(60,16107839629),(62,1126015367509950566),(63,941353489002733713),(64,986405426651365472),(65,9445732885817342435424),(66,14056905428457946259497),(67,71335294218790557849731174),(69,1745049),(71,139104395894977),(72,3210048753236917297171),(73,633890287736051701170282741856),(74,84116934819868),(75,64679929691854860894576665),(76,102815008776220),(77,9445858970111482773606),(78,990909029164458080),(79,8322416736),(80,9076870058088563261542),(84,137455464046805),(89,12952698920),(90,49183545350828580015187317658157711364),(91,9445858998150035914854),(92,9445840973306367795326),(93,16779231442),(95,842252303611559964),(96,1139545959749345443),(98,298123246939873767766140417360889597362217),(99,968391031161602144),(101,14295720083),(103,9335106460721517985940),(104,130881457555898974932819993),(107,945881095376780154737839562781),(108,623990694770340305502665875526),(109,14020088505352818532381),(111,5192923329040641087499013211537505),(112,633901773527633392103808827437),(113,15680187379546964992029),(114,314474552489409740692642832409),(115,959372285021716508),(116,7969961829223414095968),(117,1139536062936236097),(118,13134644785966536302633),(119,16980516960),(120,12953395258),(123,5798282454318275337859647977480166404722713907780852654887786564846378232304780836868),(124,7140017311972227724917156149469216),(126,138550947848237),(131,128657693253728),(132,10805747849),(133,1126019766160744492),(134,125357211500572),(135,14228324417),(136,9445858996502916685950),(137,360472),(139,93698872323603016825888793),(144,34896852981155191428289042924912107046000732028944),(145,1130520614727041120),(146,117110941868060),(147,120407194820636),(148,102814740275228),(149,2892073),(150,120409073868828),(151,9224241334398873657488),(152,986394433816969375),(153,132506520821965),(154,3122241815330356378726473568613487779220946948),(155,77380587633869428493156397),(157,5940563244048148340765),(159,688156),(161,279807093602304735901710155805),(162,2854786702345791468797317189205547709448396825),(164,84628238859265158303391752),(165,15237582624162864029737),(167,37783101282034712773369881),(171,6024185169939201968253673016729625),(172,1126017018187104358),(173,88521089130524),(174,75564985011397773837336604),(175,8892398118148678606944),(176,121506437898268),(177,88520686411804),(178,475157),(179,720660612707876892),(181,990879889287708700),(182,104466155389054),(183,1499176),(184,990879888884989980),(186,1585320401322631191),(187,20771236197687480270429526012243157012),(188,1058448728715903020),(189,57728051781671),(190,435611278000795640362248651152119019446313),(192,12349358108),(193,484618585220795953409587248946360388567044),(195,990910129816895584),(197,27203635112165480195047428),(200,9445602263280166207516),(201,5192923331761425220956569072934941),(202,77380033961302096868261985),(204,14227611673),(206,4320616286232824437474700191596569),(208,1026937825981628444),(209,115464000900465517767573551),(210,38387896215218206978334745),(215,609130881749600573447803240477),(216,427415756821848233555080683415348458004496),(221,85837312243827926678839308),(222,52174774963043871980353569658660691972),(223,29016581061176261829951504),(225,106113677910044),(226,3579060210200169652249),(227,1085473624947957913),(228,117110941868194),(229,106113677910112),(230,17075617224254922170750886567906969346232297472321604466933764),(231,1085473623337058332),(232,990879888884072475),(233,106113677795356),(235,106113677393948),(236,1153054008711536793),(237,42540184510208401793922123086309326933),(238,106113677860960),(240,7084274890716094791709),(241,7858880481733566996503),(242,12953223208),(243,132506520862933),(246,13208337187766832242723),(247,1108014715043799218),(248,3501389879884580791183245384953058223531991056),(249,38388006913699798067814441),(251,309521886043794945131508113433),(252,15385147558010426982420),(253,68628616563011850228200275941207121955),(254,1711436585059000412),(255,132504104656992),(264,7708018837113382072417403835490324),(265,130307497607212),(266,3689546993468761587716),(270,959359640570863718),(271,14020088508101261893661),(273,959371186784944172),(275,563012082607071317),(276,132507057627180),(277,8744783632614077145184),(278,7220795340956863731536012347850756),(279,92919941062758),(280,8744783632614144254162),(281,611615224308895115160333369440),(282,71335072925421716334993452),(283,96218475946086),(284,100616522457190),(285,100617059360870),(287,14056981990751726837801),(288,37782658542155948097904681),(289,819750800901554279),(291,990910679572824217),(292,1085473619578691669),(293,77378373758837414308069472),(294,869288197913411628),(295,38388006724525521289560086),(296,139102919336032),(297,2341885183022151876888323870416014960036518679829540831236),(298,10920936388788704559129),(305,6287693070680896271613367851024388),(306,70729281728430707427049516),(308,28683330100590361112347419116522316636333254246404),(309,101166412513432),(310,16845996158),(313,15237573608719084118071),(318,13614161023550299095065),(320,1720444884026351671),(321,124829560837039681943593015),(322,96218744381484),(323,102816082649132),(324,129204361715756),(325,102815814148140),(326,9224444023324233981996),(327,129205167022124),(329,1058452027854962863),(330,89464680084040121072164881),(331,1837537374759501869),(332,1053944579064422445),(333,122609975935072),(334,842270997994422316),(337,140750441865342),(340,68914970508658498379358288),(342,309521885859327508242703425577),(345,309521885785527021148983107625),(351,1581239),(352,96768432898092),(353,129755191189548),(354,75566940609472214338617446),(356,129753781731372),(357,129754184384556),(358,14020088508101597437981),(360,7140141072424295327036539052171281),(361,1032479775680835256241600561188),(364,4095375366388906606596),(366,69288544848915680617522736948863926300),(367,13208337187768711503919),(368,129754184630316),(370,1139548158974074924),(372,37782916638933249178353690),(373,100067035119783),(374,4686036006804833140821),(379,15301681193),(395,10330361344806667599889),(396,103367843486942514777612313),(397,33852284353152725176008720),(399,106114751782956),(401,106114751733918),(402,279807093712985189348515618841),(403,132504104607902),(404,106114751733804),(405,1711436585461309485),(406,35893476348955961030055412389841805320),(407,106114751537196),(409,1720444882952609847),(410,9445602261633785274464),(412,89464680084042320296747013),(413,16107995241),(414,3166831052571242656612460455629318674125553668),(416,111225787599528249327460393),(420,9445818445962650452064),(421,122610244370528),(422,1744924),(426,427412266665259512521213538155756335022084),(427,1711436585126076507),(429,12101532543345400250376),(431,37782732347130147831619609),(433,4471702353152913804182693890680039839478521860),(434,855786744477368364),(439,120960709206169),(440,124825059254944125572923414),(443,31132127517084458569465881),(444,8892249483964524249190),(447,11437553315291882373142),(448,37783433336941039128518685),(450,14295719964),(453,274854729019146898384798203934),(454,1085473625619234912),(456,1153027620029784108),(458,1153054008711504025),(464,1139541563380900010),(465,34155733486830477711376416),(466,111225344855152483302187025),(467,12349243450),(472,4259869748674953807316435832596689536313122820),(476,220455168622608),(478,5071142200200922347499324775219229),(479,14295916706),(481,114856107283605798574096449),(491,13614134011299658858521),(496,15237474508084322050083),(497,1298225260849953479494164990279684),(498,12986944727638283067409),(500,10920936392636995239961),(501,14295769241),(503,1783460091014864912),(505,117112149860396),(506,9224457526423514497126),(507,63476924660177487211854976572870344720),(509,7969961822626277384344),(513,106115691405438),(514,13577312605488040747049),(515,9445602261634723971100),(516,106115691372670),(517,106115691307134),(518,106115691176062),(519,279807093712985180001391640601),(520,1630311),(521,105015911309438),(526,124825649640847370432765997),(527,1076488965479981159),(528,1080995313886421095),(529,7047494005754975993983),(531,869290396399943708),(532,132507191197798),(533,135255903748198),(535,4612172460517820334109),(537,94906986324346615494041650),(546,10920981424784978247705),(555,7859236301294742634524),(558,59157542141215884140425944866973433881),(566,89464310928484464364560407),(571,1581110),(572,871613154393576503571420692549),(573,1108016363505762406),(577,16577650790),(578,16576921702),(579,15369740437),(581,131407411134566),(582,131403384602726),(583,77380144655275688941789329),(586,1058448728716042268),(587,139096677416988),(588,970660456202591184728017846364),(589,130854165962854),(596,52174673550995853722001449922404261904),(598,94019519832167),(599,16577388670),(600,16577650814),(601,108863933407334),(602,126941195970631135958433804),(603,16846250110),(604,9445818464106203160752),(605,1032479775533247784056345100329),(606,7896035226495378194534),(608,15369715756),(609,15302434957),(611,619041354936859388411511070823),(612,1022598318963727440927959474201),(613,9445602257235134775422),(624,132505178579040),(625,16846119038),(628,77380476935389485127393406),(629,141304224292990),(634,1153027619291472032),(635,1896085266071216150),(636,14757800630218742456338),(640,609131789255712101706524459154),(641,115465402853049207104438303),(643,41874982201103597483019781765073305628),(645,1126018118638256230),(648,1032479775533247790653549084713),(649,12953338009),(650,1062186709698647080562992799769),(651,115154796513274145683447828),(652,9445840983751325507710),(654,10330568510389526618120),(656,54500639992037059992199652914860638233),(660,141304224686206),(663,7969952814325564178460),(665,10200883209),(666,16845856894),(667,9445791402919644151904),(669,279807093602250672363605884953),(670,141303418986622),(671,633900867054719691905198702695),(672,37782510891611376148725768),(673,12349284436),(675,13134590742770135441449),(676,9445795921366571417644),(677,135805726613630),(682,314474553079777608645654945817),(684,119311441764448),(686,119311441272928),(687,119311307055200),(689,119311374155873),(690,119311239938145),(692,32156827301789357034885438385143602690788442710020),(693,14295769257),(694,14295769128),(696,132507192090750),(697,124826092304153396034289690),(702,135254897287346),(703,77380144776890474221011040),(705,132507191599230),(709,122609976205438),(711,12987079838376621506589),(715,122610245099646),(725,106114214813844),(727,121510733455456),(728,122610244640894),(729,121510732496924),(730,1085473624411103334),(731,121510733455388),(732,139103053766684),(733,121510330736736),(734,139103053717600),(735,141300197212256),(736,139103926198368),(737,121509792972828),(739,122606217838688),(740,121510330736668),(741,139103053717532),(742,106115691053182),(745,9298154428527721324573),(748,132504104607788),(753,7121285486749557244006),(755,1153054008711536823),(756,1153027620230996012),(757,1153054011597127761),(758,130872787748330411039088695),(759,1153052361390276734),(760,9445859000902036734078),(761,1067482318732836966),(762,9445859000900962992254),(763,9445859000902036996222),(764,9224480053219892379774),(765,1004422578033639551),(766,1157563658806485089),(768,12987070831176628543513),(769,130869799033477313912315924),(770,1585335794821341216),(773,8191327264458147356831),(774,15385039471619369934884),(776,141304224292960),(778,38387564200851425773183014),(779,9445602261634254635036),(782,122610379268192),(785,1261030437732687892),(788,1925046380469463303072765934306650375632582150667981103133),(791,8191345279406278180960),(792,9445732885817342558304),(793,9445732885816805687392),(795,633891799114822287118694547552),(799,3501383071578177811993991674164262495066538013),(800,8449581680390569566304),(801,141303418986592),(807,13134563722822712401956),(808,8744783632614144270549),(809,96718677692073662367473689),(811,633898146012286766470004523104),(817,990910129817288800),(818,911158024868910162984988647463),(821,1212474),(823,9482752459908975050906),(824,137453047832678),(825,703177749821822151431014260755),(827,309516143387856812470385877033),(839,126035128849273408454991901),(841,77380144857966260683677792),(842,767580552594189419611634663428),(843,8458312038600022753794833166737449),(846,135803981054038),(850,106114550341728),(853,56494482003045594499124634995273179140),(854,77380144857966262831267884),(855,5192915902912263716085738505035872),(857,8117288049746173591580),(858,132507057823788),(860,968391027940376672),(862,11806479192865823236121),(864,13577312604388730470417),(868,129207985799212),(871,12886147157),(874,9445818464105128927276),(878,105563317854232),(883,139104127590444),(884,130307497500716),(887,8855504637150434525229),(888,9298240007368015970349),(893,2292187135104995111894308496736260),(895,33618507613255424522992687131112638977651706740761),(900,1153027620230996064),(902,32039338390617948640468996),(904,5192893616969057504202394837459040),(905,15237560097920202006583),(906,9445872513899808071776),(910,37782141889192402234900505),(914,89464348029135995418124293),(918,8458074322377402419133942254084121),(919,1265573624208408608),(920,442408),(928,1720444884228071486),(929,15385147554160458309652),(930,1004424227301081185),(934,141300197097568),(944,1927607717301207090),(950,1603338098971418660),(964,1108016364579504230),(977,75566940523918666772398258),(979,37782732347147742702182408),(985,1062952328209129516),(986,9445705857618749947999),(987,13134644787066249584685),(993,1139548158973976672),(994,77380144785899869478985824),(998,140754468774108),(999,14295695509),(1002,15238118560218256728119),(1006,140754468823269),(1011,111225344855152483302219793),(1018,124829523934498703456821303),(1019,1153060607123480672),(1021,1139516821348753504),(1022,126035128835757664454909977),(1023,37782658519637951370305561),(1024,6287861432944607303451670386704388),(1025,14020088513050138386517),(1026,11585127268431583174698),(1027,12618009843415447494687),(1028,14130669882906021011494),(1029,34155733486830477711319065),(1030,216056316706820),(1031,6936898553258594094173236882489360),(1032,218255339962372),(1033,220454363217924),(1034,309519165813086324480763338793),(1035,77380144857937673381552225),(1036,10330559517483923038216),(1037,1711436585125765149),(1039,234973840362461255965449623938842395960839134672732176),(1040,120960776315042),(1041,3481897),(1042,217706389553168),(1043,3514709),(1044,1581209),(1045,3547417),(1050,3350797),(1052,215507366297616),(1056,224853215133712),(1060,89464347776934416151158801),(1063,1139515171880190122),(1065,13577366650332568199209),(1069,3350807),(1072,3449113),(1076,1062952328209227820),(1077,1058443780108345388),(1078,131403116462125),(1081,3416349),(1083,3547421),(1084,130568490019389275818967082),(1085,1878068121400131634),(1087,1896082519909613618),(1088,106114751643692),(1089,532372554574101435022629404716),(1090,38388006967749042118598741),(1092,9445818439365110792236),(1094,72844643613306030530854956),(1095,1085496714625048620),(1098,3449129),(1099,125908377247788),(1101,3547433),(1102,3219755),(1103,1126004372997955628),(1105,15772459052),(1107,3416365),(1109,140754468823084),(1110,3547437),(1112,12953264156),(1113,38386604771975918021410824),(1114,1745043),(1116,3481959),(1117,3481969),(1118,1126035161068486818),(1120,3449143),(1123,3547447),(1124,3383611),(1125,3416379),(1131,34155733486817281692606484),(1132,881516070503235676833637933061),(1133,240174271522816571110995394564),(1134,13208364209366475923497),(1140,3547457),(1141,10330568512039062544403),(1143,3252551),(1144,3763523139640452431888),(1147,3449161),(1148,3514697),(1149,4650086510915883430916946940778583402827948040),(1151,1032479775533247787902085439517),(1152,40877675845912500132640726009523666988),(1153,217710416576588),(1154,121510329843740),(1155,224307486343244),(1157,216061149134924),(1158,14295646236),(1162,3449173),(1164,14295408668),(1166,3383639),(1168,1572991),(1169,1139531116543664230),(1170,31132238197548901095252000),(1172,132507057733676),(1174,120409073926299),(1180,990909029164671124),(1181,1130522268021588116),(1187,3514721),(1191,3416421),(1192,3449189),(1202,4605276767211846636697727248482646512569040900),(1203,135802438246554),(1213,12953395363),(1218,1603340847884836900),(1226,4612172460518827106333),(1243,10872856604),(1252,12549718044),(1255,1396146123604959251),(1256,138554573095021),(1292,108203030288100962167349295),(1304,3911115109376611991556),(1309,3416405),(1312,3481957),(1313,3166831054731258442075770483596567635896172548),(1317,3383607),(1320,3383655),(1322,33249445000048514215288873),(1324,828759099802132625),(1326,117110941827225),(1327,14295687321),(1329,3416445),(1343,14295572633),(1346,1860053722890649650),(1347,11275149415),(1349,30527148017367840857464854),(1352,108202919607636519910039593),(1357,96718234826097956214775833),(1363,3383679),(1365,14295695507),(1366,314473646385444452012183240752),(1369,37783433305411993916112928),(1382,106390084321065884673318929),(1383,1507491),(1386,1335444),(1391,1532088),(1398,12349284499),(1404,4169419077552741654569),(1407,106115691372688),(1409,106115691405456),(1417,14020097521898190503981),(1429,140754468872412),(1432,102814336778268),(1440,1396148323769245737),(1444,1396185707433091094),(1445,37783433354953238615048212),(1452,1711437685778645052),(1455,25993897523213369436422148),(1458,3121463),(1464,12953542809),(1467,139104396026049),(1468,6288279868767143998676470635765785),(1475,11437445230550093021225),(1476,140754468700204),(1481,3514649),(1488,16980599013),(1492,102767143839039121334444052),(1493,10330613552983138574356),(1498,12544240887016877957140),(1502,1603340847884836949),(1508,16980598910),(1511,10330613577173199724569),(1513,12953469097),(1514,257511175429753319072771342344),(1516,37783433377473435774976036),(1522,11437373172956055093273),(1524,2535581007550171788191001263603741),(1531,16624427273292065200537604),(1537,309517654655852345188011106340),(1538,4169401056554209484825),(1539,1728660),(1541,10920927381589718278152),(1544,32644797613767974040444964),(1545,19647258394216945212899336),(1546,1532052),(1548,12953395348),(1549,15385156583352428888093),(1550,1711436584387567645),(1554,10330568524683177787400),(1555,1720444885033271358),(1567,107598235323379625314517013),(1574,1711437685778513980),(1576,1126035160867070115),(1579,37783433282889047305846804),(1592,12617996332616766644249),(1594,13208364209366676987945),(1600,1720444880603570199),(1601,1876180),(1603,13577312600539970150445),(1604,89464347821972611783745544),(1609,16624242828369326241873924),(1610,111225861386506195044180016),(1615,12101573072442370629657),(1616,767561209928672056132652630020),(1623,184),(1624,4169419077552741523481),(1627,137455463973027),(1632,32038231518424479794610180),(1634,12101519022649772417032),(1639,179),(1644,1507349),(1645,38387896287255459245973545),(1647,2056340),(1648,1531274456545304595),(1650,742796666782169733297973993489),(1652,72237302682620305099563049),(1661,14093884491596093177915),(1662,14093884482798926389303),(1663,12544222866021097381913),(1672,107598382910851810972770345),(1674,3726679198785180246041),(1686,141304223744096),(1694,973128469445687188618243383332),(1697,37783433323428041223274537),(1700,124826276785104381853261853),(1712,12953510036),(1718,11437553339481406758953),(1721,13134568226422339739683),(1722,1765480877145907216),(1723,10330361344806667583505),(1729,1396148323769114649),(1730,148),(1735,89464348029139843910148101),(1742,1261025489527668753),(1743,1396185707433091110),(1745,14020088513050473832525),(1748,10330613560679854186504),(1751,141300197744788),(1754,126034354072502717410123781),(1760,3726688208735562776580),(1764,1711436583582261277),(1765,14056905430107817541668),(1769,13134563722822712401961),(1774,137455463973011),(1775,4685981958108927680553),(1776,127246231402704786892169284),(1778,309521886043808459780023418888),(1779,4685909891718796730393),(1781,37783101264013717127012377),(1782,703177749821822150881258446868),(1785,37783433354953238614933524),(1794,107606942218116410311876649),(1795,107599010100150317097525289),(1801,309521885896220999688657412137),(1810,32644797613767974040477737),(1812,4169428086949006385193),(1818,10330361346456203501573),(1834,1507476),(1837,1026939476592181396),(1845,1126035161202991282),(1846,487303126885849985664835592086817492566020),(1851,267426484283635825972804730948),(1855,16624574865259053319356424),(1863,13577312605487772336169),(1866,767547911855336759653988171780),(1874,314474553079773130338285092889),(1881,572008833682432038),(1883,609131789255712101706524459157),(1891,14295695513),(1896,12987070831177568067609),(1899,38387564236874176417480720),(1914,1769961385082691605),(1928,12544736298369857265684),(1929,3837386685925653004313),(1930,562187348295793579882683085095202246246438),(1933,16624242828372074685399044),(1940,1261096408027660296),(1946,14228693133),(1949,132504104542374),(1956,16577388646),(1959,15385147566806989971476),(1962,139104396091610),(1963,139104127590618),(1971,463918594066292761),(1973,38388006967746293205270566),(1975,970660447901533819813868453904),(1976,37783433377474536360345636),(1978,14295515285),(1981,14093884491596093153335),(1984,101167284011036),(1985,139100973129882),(1989,1661896990164615260),(1990,1720444883154198590),(1994,37782916823603376439337020),(2000,3911164656671443402770),(2006,1585320401322909713),(2012,12544240887016877957145),(2017,14160674900),(2020,37783101263999972292141081),(2023,16175161573),(2035,66498742336049359281422377),(2056,10330613552982870114321),(2058,120960574849172),(2061,107606942218118060183298068),(2066,1153054011731583152),(2069,12550865044),(2070,141295700803680),(2071,140754468946125),(2074,12953542825),(2079,107599010140682712871411717),(2095,139104060407995),(2098,96718677764131256136867865),(2106,14020088508100255383581),(2107,11806425149670295044137),(2132,96718234970215894344900633),(2144,1053968221517553861),(2167,1153054011731837073),(2174,139103926198300),(2178,132507057823962),(2186,140754468831419),(2189,8389140541),(2191,4685981958111746170921),(2196,327704),(2207,13134644787066249257001),(2214,2023572),(2222,11806479192865823367209),(2226,8412706208291262996684),(2228,16175112236),(2246,1499284),(2250,21)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478501 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac08aca7f13e5 0x9143988a070736 0x5409a402b941a 0x18e433f89850c9a) (w 0x175c4f5853507ea 0x3eb400c803507b2 0x26cc35e89951da2 0x20ac4a889470056)) (q (w 0x267c4cc899d11d2 0x283436280db0b42 0x6cc1228a070e62 0x135c5f440198796) (w 0xc3435d81428057 0xf5c6434035822a 0x10bc18683cb136a 0x6435d830d006a))) (q (q (w 0x5c0298a0101d6 0xeba007c10d001e 0x12d200cc2bb0282 0x9a201ac03f099e) (w 0xb7c10382b900ce 0xea400c81410236 0x2c401a818b075e 0x23244568827176a)) (q (w 0x25443ab84f109e6 0x39dc4a6895712aa 0x116c2cd8639177a 0xac415781ba806b) (w 0x21dc520876d0c9a 0x3ee422d891b122e 0xf641aa40538c72 0x3c4f840678be2)))) (q (q (q (w 0x2c65558008801f 0x172c3dd40eb8326 0x103424785cc821b 0xf142d08676826b) (w 0x112c0e3844c8283 0x3b1c0c94135826a 0x2f242128017012a 0x3c1cc84eb026a)) (q (w 0x50e1f5800e812b 0x64c5038e291f01 0xa8c09a80950286 0x5c50084eb1792) (w 0x2204ac00f0732 0x27cc0618aed0b56 0x1ebc4cc8951177a 0x16844f586c50f0a))) (q (q (w 0x7644ea8a0d07a2 0x4d61cc853d039e 0x281c50682270229 0x5c0078095026a) (w 0x27aa08ac9d51402 0x14f40e781d90282 0x25444bb8853140e 0x25408a8a0d227e)) (q (w 0x256500800f002e 0x1ee459585b91ea9 0x17d40c78426822b 0x14d42018519089e) (w 0xa4443641358a7a 0x74c1da819502ba 0x4d4227876712ce 0x4d629e84030a6a))))) (q (q (q (q (w 0x5461cb897b0301 0x13d42258a590b99 0x3c2758397066e 0xe5c4bd815101d6) (w 0x3c275801713aa 0x38a44f240eb9792 0x27da0a8c115140e 0x29540e286f50222)) (q (w 0x3d544f289f30aea 0x1ee435487bb011e 0x2544d980eb02a2 0x3c2758bc90546) (w 0x2792088ca01002e 0x44450383091c4a 0x1ee43548a0101d6 0x3c27582a31792))) (q (q (w 0x114c0e985cc8223 0x1e140fb41518896 0x13e20aec3d10d8a 0x28c2988153023e) (w 0x13b4293852d0ac6 0x11f41ba8102823f 0x1074334866706aa 0x294446483430c72)) (q (w 0xfbc03941698cfe 0x45c2f740738686 0x128c2b3857509f2 0x47c0b486f50972) (w 0x193410384551026 0x19fc00a898501c6 0x26644a8882b1336 0x6b44cf88770ce6)))) (q (q (q (w 0x9cc525815d13e6 0x1b143c287af1326 0x54431c83d10b42 0x14f44ea8397066e) (w 0x4445068731001e 0x280400b80951366 0x12c41038066823f 0x19fc00a898501c6)) (q (w 0x1a442b885d30066 0xd0c08f849f0942 0x26644a888c91336 0x267c43b867309da) (w 0x9cc0ae89f3035a 0x1b143c287af1326 0x54431c83d10b42 0x14f44ea8397066e))) (q (q (w 0x4445068731001e 0x280400b80951366 0x5425b811e802b 0x5600789d501e2) (w 0x27ac1f0881100e5 0x273c39282f9026a 0x27941108c111092 0x1a04105853d0546)) (q (w 0x33a40ca40339496 0x179c1a883b713ca 0x5044f585350806 0x25344ab889b0066) (w 0x28343628015227e 0x5c500853d1366 0x560888095001e 0xce2e681c30899)))))) (q (q (q (q (q (w 0x1aec1e3845b00dd 0x56c22440678cfa 0xedc04c832303ca 0x27ac29a840306a2) (w 0x15b44f9859900ce 0x19e4ea8397141a 0x2034174811b1071 0x286433987e7067a)) (q (w 0x21dc45d8207041e 0x267c4cd8f7114a2 0x16843c283431326 0x18e45068731059a) (w 0xf140d6867d0d76 0x275407880671366 0x8fc1664067940e 0xadc19c804080df))) (q (q (w 0x5b44838271106a 0x27ac37b84d30806 0xd5c20287e70e76 0x226c4cc89770656) (w 0xc244ab8951115a 0x2744503913f00de 0x82c34089b3141a 0x5c500801500ce)) (q (w 0x560888095001e 0xde2020c53509d1 0xcdc812875100fe 0xe5c00a853d0852) (w 0x27ca033c00f13aa 0x28342b6806f844e 0x3c07580171402 0x281a033c067140e)))) (q (q (q (w 0x54007807f8076 0x27dc4038268812b 0x24ec2eb855b0ae6 0xebc16285ef04ea) (w 0x117c254870d07b2 0x9044f980c301c6 0x344432a875b08aa 0x25446728dd31ae6)) (q (w 0x26644cd88c9115a 0x247c3d78993133e 0x27ac47f8c030f0a 0x7641e885a105ee) (w 0x5c29e8429039e 0x82c00a8485001e 0x281c50086c500ce 0x283204ac095141a))) (q (q (w 0x1fe00a800f00fe 0x10a4020824113d5 0x19a075c4850a7a 0x7441d540f185ee) (w 0xb12088c3d90876 0x1ebc2c4811119be 0x280436288cd1332 0x3c3c28015090a)) (q (w 0x1a542f741119232 0x28423a852b0a8a 0x85c22a845f08f6 0x2544424825d0caa) (w 0x82c24288951182 0x4441b540a18052 0xa8c4f283430142 0x1e9407e86c51232))))) (q (q (q (q (w 0x19c07589f301e2 0x1044f58a01002e 0x54242853d0852 0x2544d9807f001e) (w 0xfc2b98dc08143 0x46c1d58155030a 0x644088275104a 0x34440bb875b0156)) (q (w 0x25443398ce503f6 0x26644648877115a 0x1ebc6018993133e 0x3c405085a1035a) (w 0x1044f580fd0f0a 0x3c00b853d0852 0x19c1058015090a 0x1b143d280951366))) (q (q (w 0x665038a0100fe 0x13ac5e481430325 0x3c00b88b1141a 0x283201fc0190e4e) (w 0x14ec4d9407f89d6 0x280435d820b012b 0xfc03380190612 0x28345e4810c807f)) (q (w 0x3c03f803f13e6 0x5c5e48192807f 0x1fc50680190e4e 0x17ca01fc03f001e) (w 0x1d142858353047a 0x17c42fb840d0816 0x4dc3dd82a30dde 0x5c5e487b9205e)))) (q (q (q (w 0x91400a8485001e 0x283400c872700ce 0x56007807f007e 0x26ca01fc5c90945) (w 0x3c45880a1881e 0xc2434586bb0416 0x6400b8a0100ce 0x3ac1e8802a81d7)) (q (w 0x1a2c35d8017002a 0x19c00c83091402 0x22ac87e87ba802b 0x1ac46d86128033) (w 0x15d429f402b99c2 0x32407a80f880cf 0x27541cb8cae80d7 0x27ca078c00f01d7))) (q (q (w 0x10c08980191a2a 0x13ac00a80171402 0x660788bc9001e 0x1ec12686a304c9) (w 0x100c2e682c300ea 0xca41cb85e908a6 0xcbc0e9850680f7 0x6600c8a0c81eb)) (q (w 0xcbc18f812f0011 0x14f42ec815081f3 0xcbc0198880821b 0x116c288403382a2) (w 0x47e00a81128223 0x132a097c39713a9 0x14f4165804502c6 0x11416541358bb2))))))) (q (q (q (q (q (q (w 0x10ec35941378b9a 0x35427c41418b9a 0xdec4e7872506c6 0x2a14415889b1b06) (w 0x19344a689571496 0x50e1a186390442 0x3c00a85d9026d 0x2e1c08888be82a3)) (q (w 0x10a42be85f682ab 0x24a42718155090a 0xd0c0868361026a 0xf6429e819113d6) (w 0x59c2bd892882ab 0x1140aa81370282 0x4342ec85cd0876 0x58c14282c0826f))) (q (q (w 0x45342f84155936e 0xaa20adc92909c6 0x5540ad874f099a 0x70c0e9805b0b06) (w 0x28042cc8137089e 0x47c0798019002e 0x3c417b85d9048a 0x3c29e82a313ca)) (q (w 0x24a209bc015140e 0x4340a881410b6e 0x43648c800f002a 0x16c2c1815b0e95) (w 0x43422781c303a6 0x176409b89f31232 0x3c00a8a070a7a 0x138c2cb85f4821b)))) (q (q (q (w 0x337c2fa41378962 0x34545004151831e 0x434078811f002e 0x8443928a4282ab) (w 0x230c4398a631046 0xf241108b87117e 0x1f20adc3430f0a 0x1b5425184e309fa)) (q (w 0xd4c447815b0852 0x1740518f7503d6 0x1a6408d804e82b7 0x22e41d483ab18ea) (w 0x2e1c45f88c31196 0x45c4fb404f8686 0x264c2fb8a4b0b2e 0x1aa449487af09c6))) (q (q (w 0x13c242842921de 0x27ac02e83c90f0a 0x27941ec84030b9a 0x1684503853d0546) (w 0x1ebc358870c809f 0x298c0a982110e4a 0x258c4ad88771136 0xdc208bc7850792)) (q (w 0x1ebc4fb899301aa 0xb2c25186a9026e 0x4ec03a815b0daa 0x1bd42f785d7031e) (w 0xf243c2811718ea 0x8840d685a101e6 0x3dd444781eb0146 0x45c1b289ea822f))))) (q (q (q (q (w 0x45340a841179eea 0x19ac1cf888c8237 0x46c09d805700ea 0x2794079811715aa) (w 0x27cc027844f0546 0x3c417b810d02aa 0x280400b8019023e 0x54503853d0bb2)) (q (w 0x13943564075801e 0x63c49484a30276 0x2dc02385ef09c6 0x13c22780750852) (w 0x281c29e85d9021a 0x5400c80171402 0x3c408f80f3001e 0x162448c9014809f))) (q (q (w 0x200c3d4845513e6 0x22fc4a78a630c9a 0x59a03ac639170e 0x2d2c05182c10866) (w 0x23244a8903f1d2a 0xb744c98999117e 0x1a2c35b85991006 0x377205bc3430f0a)) (q (w 0x16dc2518139096e 0x301c0a0845702ce 0x121405b89f31232 0x10ec02e804500ea) (w 0xf6420685cd0872 0xcc34586b7084a 0x6444f583430f0a 0xaa019c2a313ca)))) (q (q (q (w 0x1bd42eb87330602 0x28c66f85f10bea 0xfbc2428e951696 0x40fc6b9881100e6) (w 0x24544a88acd19c2 0x266445f894112ea 0x1adc2cc880305ba 0x1bfa015c7850d16)) (q (w 0x292c44d89511176 0x264c4cf89991336 0x11540a140738442 0x1ea41ab8589202a) (w 0x1adc03a83ed00e6 0x24641a187850d16 0x337c04d407593e6 0x24640e181d300b6))) (q (q (w 0xcc015807513e6 0x27940c889eb084a 0x47c078804f0546 0x5c00a8019001e) (w 0x16c42c3409b9402 0x128c09384e30b6e 0x26c22784571102 0x24646038075008e)) (q (w 0x27ac019802b13e6 0x2804151819113ca 0x3c00c8425002e 0x13c00a80f1023e) (w 0x11405b80748057 0x10fc4f589e500ba 0x100c20485cd0882 0x98a019c42507b2)))))) (q (q (q (q (q (w 0x2cc40f589eb1cda 0x11e11089cf136e 0x1e141a180731005 0x3d405f40738d6e) (w 0xa54023807313d6 0x22fc4ad88930e4a 0x1094284859905ba 0x18e434586b70f4a)) (q (w 0x246433540478442 0x11e02389f300ea 0x200c4cc845b1bc1 0x27ca039c68b0d6e) (w 0x27ac3c28073024a 0xe3c03284ad02da 0xcc02389e5095e 0x301c05d4033848a))) (q (q (w 0x13c01984851232 0x5c00c811f01e2 0x111c22b826d1402 0x2464007802b06d6) (w 0x5c500806f002a 0x235a007c04f0032 0x560d685a10146 0x5433583c9029d)) (q (w 0x640278a0101e2 0x3e00b811f001e 0x113c1db8099064d 0x281c04789f2802b) (w 0x6634c81bc802f 0x3c00088b113e1 0xdc381801a8057 0x23245488035100a)))) (q (q (q (w 0x25344aa895b11ea 0xd0c1f8876d0c1a 0x9244f589e5078a 0x7641ca86390d02) (w 0x1fe401d80170416 0x44f88a012252 0x6e01580f3001e 0xe642a18f951401)) (q (w 0x144a019ca010d8a 0xac1e880330b6a 0x27c44ea801b141a 0x2802019c00f0002) (w 0x11e007803583e6 0xe9c00781f11401 0x193c02389f30186 0xbdc67286551806))) (q (q (w 0x27c41cc80330416 0x264c46486c50002 0x26644a8899f115a 0x28042d0877f0f5a) (w 0x6c50683d1001e 0x177423c40338056 0x11c4f980c3005e 0xbdc70986550eb6)) (q (w 0x1cc44f282450416 0x24744a889470066 0x1eb44c98999133a 0x1b143bf83d10b42) (w 0x2804015801b141a 0x3c00089f10732 0x1e4c87e401b940e 0x4ea015cb2b022a))))) (q (q (q (q (w 0x2b7c0c6842300ae 0xe5c19b84f50896 0x1fe401589d502de 0xbe506800113e2) (w 0xac017868100a5 0x28343fc803b002e 0x3c00089f11402 0x2802017c01b1366)) (q (w 0xce2b689f30f6e 0x16d4023c9b703c9 0x200c4cc89510066 0x1b144ea856d13e6) (w 0x27c4017877f1402 0xba019c00f0002 0xd6019800f006a 0x1ea41ab859d120d))) (q (q (w 0xc1c06889991082 0x255c4a887070e06 0x44fc52a8c11129a 0x82c007877f0d8a) (w 0x2124090404f9402 0x2d247c6808d02f6 0xd0c1f882e91b3e 0x1dfc3d289eb01fa)) (q (w 0x226c55388c91496 0x14e4c9899f01a2 0x7bc29687a1007d 0x27dc7e1869d0a16) (w 0x19543ad84550632 0x14c1a882f71c0e 0x264c4cc891d12a2 0x2804105800f0d8a)))) (q (q (q (w 0x27ca01fc9f31232 0xfc5ac80fd070a 0x24646b089e5009e 0x27c4019803513e6) (w 0x1e9400d89b30002 0x3c0178a010d8a 0x1dfc36281f68067 0xcc1e8801b1366)) (q (w 0x2cc0078a01005e 0xd6007800113e2 0x254448a86c51c09 0x3c1e88b131332) (w 0x259201fc5a11402 0x117c0818ab30112 0x19540148bab01c6 0x1b1417b8c030c9e))) (q (q (w 0x20ac4cd8993035a 0x2c4c4cc8951133e 0x3c3bf83d10416 0xd401f85a11402) (w 0x6c4d9802f0066 0x64140401b940e 0x661a183f1100a 0x62017c78b0e25)) (q (w 0x30445e4019878a 0x27a019c3510f2e 0x248400740358036 0xfc41489b2807f) (w 0x14e2fd87c4809f 0x190c1cb83370c2d 0x279402f89d480af 0x15c525882b1136)))))))) (q (q (q (q (q (q (q (w 0xe044a6895703fe 0x1be362867f177a 0x23c44768ef50c45 0x15843da407388e6) (w 0x1334039853118e2 0x20ac47c8493198a 0x255442482fb123a 0x302c644894d12ae)) (q (w 0xbdc014865502ae 0x15c4f289d50416 0x190c36281ff03ae 0x3cc284806f08b6) (w 0x3c3bf804f007e 0x15e500801b006a 0x1b1402b83d103ed 0x3c01a877f1402))) (q (q (w 0x10040294057809e 0x13f44f580151606 0x24e4296824f0ed2 0x27dc261811901aa) (w 0x27940c3817102d6 0x7fc0eb89051232 0x190c0278035001e 0x15c4f9801b007e)) (q (w 0x27cc2b5803e802b 0xc9c1a4405380ae 0x13ec331916501d2 0x3e82037c6430ab2) (w 0xd6c46e80910e06 0xf8403789f708e2 0x179c52888f913d6 0x25344aa85890b2a)))) (q (q (q (w 0xa489f82ad13ca 0x19fc02989d506be 0x3c3bf8a010c72 0x6c01f8643009e) (w 0x541e8805713e6 0x16d40584053806a 0xc9c3a9406f872e 0x45942bf84e10396)) (q (w 0x1ce2ac86430ca2 0x27941ec823900c9 0x7bc4f58ca1037a 0x117c2958f7506a6) (w 0x339432a845508b2 0x266446488ad12a2 0x22fc31d8993133e 0xacc3d78c030946))) (q (q (w 0x16242d785bb0d2e 0x156427d848300e6 0x13c007877f0d8a 0x82c01a801507a2) (w 0x1bc4ea82f71402 0xfc02b89f300a6 0x524169401b8036 0x196493891f1056)) (q (w 0xacc4ab882b0291 0x1d601483d101da 0x16a422c8dcb0f5d 0x18ec17d880e811b) (w 0x302c42480650eb6 0xa402a80d500ea 0x1dfc1e8820b011a 0x15650086c5001e))))) (q (q (q (q (w 0xe3c07984bd0391 0x6c4fb805513ca 0xd417b804f002a 0x27cc029806f13aa) (w 0x56503803f00ae 0x27541cb8acf008d 0x16417384228037 0x7741cc87fb08a6)) (q (w 0x32c489440358c22 0x27c400a8a010036 0xfe4f9800f0002 0x11e2d284d10969) (w 0xc3c01284db00e1 0x9e402381b10352 0xd0c1e280370752 0x37844f588cd0f16))) (q (q (w 0xcd43848b0307b2 0x184400d83972252 0x1aec4ea8731007e 0xcec007800113e2) (w 0x27cc22d80150e4e 0xd2012ca0d1402 0xdb404a839915be 0x44f886bb0e4e)) (q (w 0x3c57c820b048a 0x11dc00a83091402 0x44f88a0d004a 0x27c2012c9f3001e) (w 0xe0400780010036 0x3c3bf87270676 0x280400a89f3004a 0x15742998cc4806b)))) (q (q (q (w 0x179431789f708e6 0xde0078a010bae 0x5c201fcd75184d 0x11244db805b00ee) (w 0x178c1fe849b0476 0xdc01f89e5071e 0x240c485817311de 0x133426d86f51dae)) (q (w 0x101464a85890b22 0x75c6d187a90682 0x2a9c47c899912ee 0x25544a889eb07a2) (w 0x151c0088bd9129a 0xd488f820b0612 0x27cc012877f044e 0x44f88a010d76))) (q (q (w 0x54393833b001e 0x42b689f0804b 0xde0128035801e 0x22c4815801913d5) (w 0x9405083990186 0x11644b98aa71192 0x25d44a7865508be 0x1aec26b83090e76)) (q (w 0x1c9c19d80370416 0x44f88a01002a 0x44f88477001e 0x22cc23b4019801e) (w 0x27dc05189b30052 0x27ac1158cdf0abe 0x1fdc3dd87bf01c2 0xdc00c86110b7a)))))) (q (q (q (q (q (w 0x27c400a8727141a 0x66012800f0002 0xd041fc806d037d 0x25dc06a84c91516) (w 0x11d44fb814b0d1e 0x15644488893112a 0x26cc014832d088a 0x27c41a88a5d0142)) (q (w 0x444f580250002 0xdc88f820b0612 0x1aec393833b0032 0x11dc00780151402) (w 0x46007800113e2 0x3ac4f84015801a 0x1ab200cc00f0002 0x66c30e842305ea))) (q (q (w 0x2e22012c011001e 0xd1c40040378b7a 0xb2201fc37b06fa 0x4429382310986) (w 0x14e18a86c0808f 0x20841f9828b008d 0x1e7c08540478022 0x2834308803680ab)) (q (w 0x6a401040378022 0x21e2010cded0636 0x242c76b827f0c76 0x20e42d48595113a) (w 0xfe46b987a900a6 0x13244a78a631176 0x217c431882b0296 0x1adc3bf801110ba)))) (q (q (q (w 0x15e7b3800f1402 0x3c6c4c98a4b007d 0x2ac0a3819f189a 0x40c0a4851d062e) (w 0x27dc06a80570202 0xa417b855908ea 0x128a02bc035001e 0x3dd42d785bb00aa)) (q (w 0xfcc02b8e5b008e 0x11e0088113073e 0x292c3fa8be513ed 0xd0c1f8881b1326) (w 0x44089804713d6 0x11e0078a010d6e 0x15e6b0838f0f9d 0xa743d0823318a1))) (q (q (w 0x27dc3d98f671252 0x305403980bd1eea 0x17640898035048a 0x15c4f28047140e) (w 0xd441f980370342 0xa3c17040598022 0x16bc2dd815f0946 0x281c2ec800f00b2)) (q (w 0x68402b89e5008e 0x40a02cc011006e 0x232c5c983ab027a 0x22cc5f288bf118a) (w 0xfc41a1802901aa 0x108c012860a80b7 0xb843888289089e 0x16bc2dd815f0946))))) (q (q (q (q (w 0x27dc7e1855900e6 0x1644f583c900b6 0x11c3a68a070bb2 0x44c0d0805713ca) (w 0x1dfc01a85090022 0x2222012c00f006e 0x9449040359606 0xb0c2294025801e)) (q (w 0xde19483970bd2 0x280410b8615045d 0xec2023c267001e 0x1665a483f11902) (w 0x1aa435b874d006d 0x44f880111402 0x17045c44037801e 0x4450686111156))) (q (q (w 0x196007800113e2 0x292c4648b410c51 0x3c1f8878b0022 0x9c4170406d8686) (w 0x7fc4f285d9100a 0xf24007800113e2 0x35dc5fb406f8022 0x840bd82191b1e)) (q (w 0x23045a08b491b3e 0x21c4448806f119a 0x7fc4f2806d10ba 0x1adc35886c313a2) (w 0x1e9400c8a010d52 0x27ac03283c90b4e 0x2b4007800113e2 0x44c0fb80110226)))) (q (q (q (w 0x3c3c58a010022 0x864f580650792 0x281c036c5170f51 0xe5c1c6803700df) (w 0x28044ea89b3015a 0x3c3bf800113e2 0x8603280210b4e 0x1d3435485eb0ffd)) (q (w 0x27442ec8a010d6e 0x44f880110f4a 0x280201bc5a7001e 0x3c2d3877f00de) (w 0x169c0ed406f815a 0x1764010824500ca 0x3c00089f10022 0x844d9803700de))) (q (q (w 0x1b43a6407180ca 0x44f88a0100e2 0x2b400785a70efe 0x19401089b3006e) (w 0x1be03789b280db 0x1ff431b885f1e51 0xbdc06c84cd0902 0x169c3d28a010552)) (q (w 0x27c432180ad048a 0xe400780250002 0x26cc01b806f1252 0x1b400880650042) (w 0x275419484f48043 0x27c401081d70022 0x23ca01bc00f0002 0x1b60078ddf0faa))))))) (q (q (q (q (q (q (w 0x28ec4a784bb08b9 0x14846c188bf00df 0x120c176859100da 0x75c0a2845b0a62) (w 0x9400089f10042 0x377c500868b1366 0xdc032877f19b6 0x1b65038343001e)) (q (w 0x23f447a882b11f5 0x91415484930b46 0xa4500845b05ee 0x1942f580719366) (w 0x27c400885d9006e 0x1c2039c00f0002 0x840eb8637099a 0x3c012800113e2))) (q (q (w 0x24a401c803700ca 0x27ac036801100e6 0x128c02a8008806f 0x5ac0248129025a) (w 0x584160404982e2 0xa3c02a817901f2 0x170c2d984a30f3e 0xdc1a88b310092)) (q (w 0x27c401081d70022 0x26da01bc00f0002 0xca460c8397008e 0x1d34010801113aa) (w 0xfc400089f1006e 0x1ba023c9eb001e 0x148202ac45b0d16 0x22fc47a8d8317ca)))) (q (q (q (w 0x2804176859100aa 0x1dfc66d8ddf07e2 0x26cc023800f0686 0x44f880370e9a) (w 0x11e4f58065001e 0x1e7c1478daf0769 0x1242e185b30946 0x1260eb83511662)) (q (w 0x27c40088037008e 0xde00780210002 0x5ac0228aff1201 0x3d2425989b702e2) (w 0x220a022c38f069e 0x1e9c67d89f707b2 0x3314002846f008a 0x1546f088f51332))) (q (q (w 0x1dfc0eb845b0052 0xd3c2c885891366 0x1a2c1c787a513a2 0x27c400881ff140e) (w 0x2a9c500800f0002 0x336480d400593d6 0x1a2c0028911129a 0x7fc1c78a0713a2)) (q (w 0x3c00089f11402 0x1cc403280210f4a 0x1ea2002c03713ca 0x28040ff89d1010a) (w 0x1dfc3d2800113e2 0x1cc40328005001e 0xe42002c03713ca 0xdc4f280050092))))) (q (q (q (q (w 0x44f880210022 0x27cc008800d001e 0xbc1e94005804a 0x143416888d50c92) (w 0x2bc0c180f71026 0x217c45f80010022 0x250428189931126 0x2454670872d134a)) (q (w 0x26644a88d730b32 0x14007877f1006 0x732010c0191402 0x445008df308ce) (w 0x266448a80190002 0x14007877f1006 0x3dc26a83e4804b 0x338401280af0042))) (q (q (w 0x26944cc8503122a 0x22fc42f88931282 0x2804008872d1006 0x142cc877f0002) (w 0x2d2010c019001e 0x1400882d107ee 0xbe44988bf001e 0x3bd451885db0931)) (q (w 0x142cc800f0efe 0x2bc50086c30d62 0x253c61f4037814e 0x8141a2802f10f6) (w 0x280428180370c7a 0x642cc877f0002 0x29c057800f000a 0x21fc65083e2806f)))) (q (q (q (w 0x191c325850d05a2 0x269c463889b0a22 0x4401b89ad134a 0x16643bf80011402) (w 0x8400c800f000a 0x97201bc0a7015e 0x8c808876106e6 0x3dc323864b0a1a)) (q (w 0x226c0688a3b0a22 0x251c5258aa71056 0xdc49f894b1282 0x280400880af014e) (w 0x3c002877f0002 0x732010c0210032 0x20ac4638a3b1b6a 0x4450089ad134a))) (q (q (w 0x64002800f0002 0xfdc6c78252806f 0x2694022cda91032 0x136445f885f1126) (w 0x1a3408880290ffe 0x40088a0113ca 0x544d980190b32 0x1400785fd0e4e)) (q (w 0x2b3c4db40478f4a 0x11e023838f1ac2 0x29c4128d731021 0x2b340a58951015e) (w 0x264c4cc80250a06 0x22fc42f8941134a 0x2744345872d1006 0x1dfc3d28a01140e)))))) (q (q (q (q (q (w 0x26cc00780050b32 0x112012c019002a 0x136445f885f1126 0xdc08880290ffe) (w 0x40088a010042 0x6400780050b32 0x2794012872705ee 0x8600a89b30032)) (q (w 0x11c010838f080d 0x350c00c40218022 0x3c3bf8a010042 0x345400c4021800a) (w 0x26cc00280211402 0x5600a86cf002a 0x3c6c69e85db1d65 0xb4467088d91072))) (q (q (w 0x2244488893f129a 0xd0c66d8a010d16 0x143c583f1034a 0x4ac1304021801e) (w 0x8c0db83150c32 0x864066838b103e 0x2d2414087411f1a 0x292c4648aa71b3e)) (q (w 0x280434580110042 0x6941a18cdb1bbe 0x3c002878b07e2 0x20341d28f6e8043) (w 0x24444b98ce10d56 0x8343458005001e 0x3302011ca01040a 0x23245a48059019a)))) (q (q (q (w 0x1d047c680231496 0x336c1f880050022 0x834007878b0686 0x8e5008021040a) (w 0xe9426e81b70ad1 0x28ec4a388bb1942 0x26944d589a9118e 0x8341028023135a)) (q (w 0x1a2c002800f0042 0x2b3c0c040219402 0x3f9c5c484470047 0x27244f580210b12) (w 0x27c400a8a0d0032 0x4400785090002 0x664f2804f01e6 0x6450387f90055))) (q (q (w 0x44f88015141a 0x44f882bf001e 0xf45034019801e 0x646588a008043) (w 0x44010804f000a 0x2834007800113e2 0xd344f98015802a 0x3e841a289648033)) (q (w 0x253c531822d03fa 0x163c76880a5005e 0x2eac71a8da90c0a 0x400a8b93128e) (w 0x3c3bf8a01035a 0xa400280190b42 0x1e844944001954e 0xd4400487b30a16))))) (q (q (q (q (w 0x3c49080110bb2 0x28047528a070196 0x6407289f70b42 0x3c490856d000a) (w 0xb62010c0110226 0x2eac33982190156 0x21dc6cf88050502 0x292c4648aa71056)) (q (w 0xf2460e8993133e 0x6b42d0802113d6 0x24842b680050032 0x8600780110226) (w 0xcc4f587d5001d 0x1aa012c4fb0906 0x2eac0818c9f08de 0x9442e88f3127e))) (q (q (w 0x6b427d84830052 0x2794089856d0032 0x24840088015002e 0x128a012c00f000a) (w 0xae44f892d051e 0xd447c1884f05ca 0x1844f583d90f2e 0x283401289f71bce)) (q (w 0x44c00780050042 0x972010c01113ca 0x601480011132 0xa2c02e82290095) (w 0x20340048f6f0f66 0x410682050196 0x2a9c4e78a910e0e 0x18e40898a4b14a2)))) (q (q (q (w 0x281c2ec877f0d02 0x28042b682211ed6 0x248400c80050b42 0x952000c011001e) (w 0x217444883e900a2 0x640d683510002 0x15b41108113000a 0x6008800f1242)) (q (w 0x27ac6b68b651839 0x15b400c80050002 0x213a000c00f1242 0xb9421e8f830056) (w 0x1e5c56f83510086 0x283400b8ddf13d6 0x15b44f280210002 0x3c49080150022))) (q (q (w 0x2482000c01513e6 0x27cc000800f00ae 0x163228001802a 0x6ba007d1690001) (w 0x87413540118806 0x27541cb8ccf06ce 0x165c0f3401581e6 0x9b421585f708ea)) (q (w 0x4cc24284290a7a 0x14d428540178002 0x1964000401986a2 0x1afc1e88b588043) (w 0x1aa429180c4804b 0x19640f3865d07a2 0xd4c46b8a0722d2 0x27dc6c280a31eea))))))))) (q (q (q (q (q (q (q (w 0x27940d685a101ca 0x1e4319402b8002 0x220421e85810582 0x4c4352889f0776) (w 0x84c11b85af0f42 0x41458235053a 0x233406484f6805f 0x15642eb863f0aa2)) (q (w 0x1a7483a83330e82 0x336c4cf89ad13ee 0xf241f885ed00b6 0x281c01789eb0686) (w 0x2f43bf91690016 0x3dd41a98acf03d6 0x1d1c32b402f8002 0x16bc27e85230062))) (q (q (w 0x1d340f386590cba 0x1962018c001140e 0x1c9c24e84a10de2 0x7bc25140338002) (w 0x156427d84830c82 0x298c01240378002 0x960148c2510be 0x3dd41a98033006d)) (q (w 0x1c34649824e8067 0x14c83a833904be 0x25fc4cf88910df2 0xfc42f68283155a) (w 0x27dc2ac803313d6 0x1afc18480251f86 0xd4c01783d10062 0x36140518f7503d6)))) (q (q (q (w 0x914284802b0052 0x27943bf834d009a 0x465446b40258002 0x9b2015c5a1035a) (w 0x2c1a9807d112e 0xbe0008d851eea 0x1e24100848d0531 0x39fc1a982170a6e)) (q (w 0xbc6c280a31eea 0x24c4f580290686 0xac0f185bf0022 0x281c24289e501e6) (w 0x541a68025002e 0x56136850a8023 0x11a4214848b0de1 0x121432c865d0856))) (q (q (w 0x248401740178002 0x11d42348014804b 0x5600080170cba 0x4cc13681590855) (w 0x333c00a40178852 0x440128921002b 0x967e780008023 0xd2c2d784fd0f45)) (q (w 0x121400b402b89c6 0x4450640178002 0x441f589b28023 0x5436e802e8063) (w 0xc449040158dba 0xce0088112805f 0x19aa01bcccf002d 0x163447488ad02fa))))) (q (q (q (q (w 0x214c40a897f0b3a 0x122c215403d89ae 0xdbc86084750087 0x157c24289050a5e) (w 0x11600080c30102 0x1e242e382eb0779 0x1ccc1ec86f50bf2 0x266c47488bb22ba)) (q (w 0x6435f8305133e 0x12141a8876f09fe 0x27402190c0808f 0x6423a80470786) (w 0x48c35f848514fe 0x402280c30102 0x238453183c28033 0xf6c56a9077048e))) (q (q (w 0xf42af801913d6 0x134503911b0d7e 0xdc4f889e513aa 0x30c53f802f0066) (w 0x40088031002a 0x197c04390c08023 0x4450640158002 0x6636c80008023)) (q (w 0x2017c6b50001 0x11a400040318cb6 0xde37280008067 0x201ec6e90001) (w 0x1b4c00040438cba 0x11e5d48000808b 0x2024cf570001 0x4304000404b912e)))) (q (q (q (w 0x1466418000809f 0x2029c8a30001 0x2ddc000400b8016 0x15e5d0800080ab) (w 0x202cc7dd0001 0x1410a405b8f9a 0x1763648000800b 0x2030c4c10001)) (q (w 0x441400040658dce 0x136026800080d7 0x2036c3a10001 0xafc0084001890e) (w 0x128c01e803080df 0x3dd48c6403d809e 0x1ce2d0880a80e3 0x1d627184fd0ce1))) (q (q (w 0x2b5203bc86b0079 0x32435c40799232 0x53437a80fb0f12 0x22ec15c87b10e66) (w 0x23944538a6310c2 0x6ac83288e111c6 0x1afc014832500f2 0x134503911b0626)) (q (w 0x1dc4f887311366 0x1c411c820104e2 0xd3c00b8f4906da 0x283452f892100ea) (w 0x2b52008c01100de 0x22d43de80090a4a 0x194018806500ae 0x13f42ac8068802f)))))) (q (q (q (q (q (w 0x1be02b87c280cb 0x1c602b8ccf0a15 0x246461281ad0e5d 0x27ac1a883690146) (w 0x1c44fb85dd1bce 0x15b4014803b140e 0x444d989e51242 0xee008892100de)) (q (w 0x10c02280a9009d 0x4424280570042 0x248c251403b8076 0x440108037008a) (w 0x18c201dc03b00df 0x4203ac34b0b5e 0x114043407180e2 0x1de02b80a8808b))) (q (q (w 0x30c06780370029 0x1142428077009e 0x1c423a803b14fe 0x4401d88291242) (w 0x3cd4165401180de 0x460088050802b 0xde42986bf1f15 0x8422a86a91bc9)) (q (w 0x16487e403b8086 0x11e02381f8808b 0x15c12880490f71 0x11402d40598c22) (w 0x16e1df852c808b 0xd443d0812d0cdd 0x20ac808803e80df 0x8844c9899f1496)))) (q (q (q (w 0x3dec008403f8022 0x1de2aa801080e3 0xedc09b858b000d 0x14d405c804102da) (w 0x1e25883510806 0xee414b820919c9 0x215442c885b101a 0xeac0d1811d01ba)) (q (w 0x3524456837f01ae 0x292c4648aa707c2 0x31341f88993133e 0xd0c11087850b42) (w 0xbcc20f40418022 0x1a94221886880f3 0x108424a806c80fb 0x12482f90fd0526))) (q (q (w 0x377c4f5835100de 0x154503801b008a 0x128403340458022 0x13c01840678022) (w 0x6a46ce406d80d6 0x5600a803080df 0x52040cf350061 0x281c1a6802f0bb2)) (q (w 0x201414f8254802b 0x230c1bb88cb1046 0x3f46b683f1117e 0x216008822113d6) (w 0x22fc42f889300bd 0x3d3a02fc0110d0e 0x28ec1b480a3008e 0xe144f9824900be))))) (q (q (q (q (w 0x1e94503808506a2 0x3ac4f289b3002a 0x1aa4442813e802b 0x26ca023c0110042) (w 0x11c00a407780ee 0x2eac141885c802b 0xa2c29180a313d6 0x333c004803106d2)) (q (w 0x20408988b509f6 0x17644fb82e10596 0x279450380e5005e 0x2600a80eb0226) (w 0x1ec2023cc1b1125 0x11b410482a7007e 0x88402383e904aa 0x241e889e51366))) (q (q (w 0x4400a85a101d6 0x377c0b288d68013 0x3ac08989e5035a 0x4400480150b42) (w 0x11e1e88814807f 0x168400484d7007e 0x440758687002a 0x33f200ac8b10013)) (q (w 0x4411085dd1012 0xfac02089f2807f 0x3cc5b889eb007e 0x244f2800d07a2) (w 0x42004c0eb002a 0x3cec19b802d00f2 0x190c4ea8397004a 0x2ca006c009140e)))) (q (q (q (w 0x1c44d28a631b92 0x275481a89eb13ca 0x36414801b001a 0x1a4a00ac34d0101) (w 0xa1c1478035083e 0x1764170854900fa 0x2012016c011005e 0x35b41e488bf1196)) (q (w 0x9c400a802d13d6 0xbc2ec82e10596 0x56008874d140e 0x192016c38500a1) (w 0xc4263804f0a4a 0x2f42ac85010ec6 0x104427d835106d2 0x1a403540358022))) (q (q (w 0x14043b180350072 0x156427d8f75017a 0x3412280090822 0xd6008835106d2) (w 0xd44f9874300bd 0x27dc50383690146 0xb41e883511ece 0x26cc00a87a5010a)) (q (w 0x44004800d13ca 0x403240159052 0x2c75b80610ec6 0x14400884110ab2) (w 0x3c4c4f589f7182a 0x2403b81131bbe 0x3400a82210d0a 0x641489e50022))))))) (q (q (q (q (q (q (w 0x45068055140d 0x2e02c8a0c8013 0x5c184827d1d1d 0x26cc0228c0513e6) (w 0x283400882210dfa 0x2400080eb0016 0xeda000c82913ca 0x31c0284009832a)) (q (w 0x2e4c23681028017 0xa446188c51046 0x92c384400d8022 0x2ca00ac3970b7e) (w 0x14f44d98a071bd6 0x275481a89eb0002 0x32dc2a58450805b 0x138c27e8e550212))) (q (q (w 0x90c137802500da 0x419b88170b06 0x281c02880111e76 0xb403d89b31f92) (w 0x40d44f580230792 0x8e00089d5025e 0x11b42cb80530079 0x252c064889b0aae)) (q (w 0xa420886010a82 0x27dc27d80010962 0xd34016c0111ece 0x281c26b80231366) (w 0xd602880010a7a 0x333c1b485230061 0x104401788b50a02 0xc600880010962)))) (q (q (q (w 0x2e4c0138e350679 0x224c44c83e110e6 0x2d045c38b791122 0x3400389eb0686) (w 0x44fb8fc30062 0x3d9c2d08509006a 0xd344d981ad0046 0x44a003ca070022)) (q (w 0x135c1a68023005a 0x1a1426b8047000e 0x8c1a685a1000e 0x4d41b440078022) (w 0x3c4475b400d805e 0x17c51d83690146 0x27dc1fd84b1001a 0x281c4d98f670aca))) (q (q (w 0x27cc01180010822 0xea006c011000e 0x64401489eb0f0a 0x4434380010226) (w 0xd442018008805b 0x294454889eb0dea 0x25cc3be87550f0a 0x135c0168853006e)) (q (w 0x8c0008687001a 0xd400389f30b32 0x1d6c78a40098022 0x28ec67f84ed0ebe) (w 0x27dc42e885f0962 0x1a1c7b38bcf0aca 0x8c11080011366 0x44004800713e6))))) (q (q (q (q (w 0x1243b38066800f 0x1543dc87bb17a6 0x403f8a0d00ae 0x12425880668013) (w 0x1543dc87bb13ee 0x26cc5068f6700ae 0x244ea800100fe 0x1e00380098022)) (q (w 0x26cc7b3800b13ed 0x1c00d80010822 0x1284357400b8022 0x16bc2c3400d8022) (w 0x400380148037 0x155c2768c56802b 0x1e141e48e7f0192 0x2b42d389eb0686))) (q (q (w 0xa6c25889f30172 0xa47b389f7018e 0x26cc00a89d50442 0x400385bf0822) (w 0x279400480110016 0x2484000c2bf1052 0x2600089f0800f 0x88a005c5291655)) (q (w 0x560038413000e 0xa007c00f140d 0x168400783a305f2 0x6ac00b8a0d2236) (w 0x246678199121a 0x6744f540038226 0x104406389f70e3a 0x1cc400b8a0d000e)))) (q (q (q (w 0x333c0cc890d0356 0x4408982450012 0x1cc00740038006 0x39c00b8a0d2236) (w 0x275400481130332 0x22f2007c0010006 0x12bc667803304da 0x31c4fb8f6713ca)) (q (w 0x3c00189d50822 0x1c08980090332 0x41c02d40238022 0x6647ba802300ba) (w 0x8e00780090226 0x9b401e85710519 0xbc011804b0056 0x3d9c4f284af199e))) (q (q (w 0x275420880c713ee 0x240cc800f0006 0x8e00880070226 0x21840f68e350009) (w 0x237c4718bd514a2 0x8c5038a9b0626 0x279400a89eb0122 0xa44fb84711ece)) (q (w 0x1340078411018e 0xc07389d50356 0x66400b8a0d2236 0x4400480070226) (w 0x180c4cf40038002 0x1aa425880db13ee 0x28c7ba8021196e 0x1b427184fd1b0a)))))) (q (q (q (q (w 0x1e942d08013004a 0xd340018009000e 0x1dba002c2450e62 0x14544fb8fc30962) (w 0x18c854868311ce 0x1cc40028a0d00ae 0x333c2848007048a 0x24001834d0796)) (q (w 0x2d7a002c0010022 0x11b40ba801d0112 0x22544a380271756 0x239c101820910c2) (w 0x194c6098bd511c6 0xc141e581b90b42 0x4401480090006 0x12bc73580de801f))) (q (q (w 0x44544f5892513ca 0x1c29480190016 0x240dc8ccf0006 0x327a005c01100ae) (w 0x23dc45d82550cca 0x42a447188e5112a 0x3c506800b140e 0x144ea8a87060a)) (q (w 0xc004834d0796 0x2408789b30022 0x20c0c481e0800b 0x2464021852300ea) (w 0xd2c2d7801b06d2 0x9403684e309fa 0x1c8168a07199e 0x1bea000c001000a)))) (q (q (w 0x1ccc2ca80d3003e 0x3fc475806f020a 0x218445d9075043e 0x238447188e514c6) (w 0x24640f581ab086e 0x1a0c6c280a31eea 0x27dc000830d0d7e 0x140038411018e)) (q (w 0x440018009079a 0x25c4f240019366 0xc3400684af0962 0x1c5450389eb0092) (w 0x34b407787f7092e 0x240038a0d00ae 0x1400089b30006 0x1440458009021e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h66 h82 h90 h94 h100 h113 h116 h122 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u36 := (R (R (R Z4111 u60 60) u100 100) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3312 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z859 u82 82) u113 113),(R (R Z4155 u60 60) u124 124),(R (R Z859 u82 82) u113 113),(R (R Z859 u82 82) u113 113)⟩,Z1582,(R Z2430 u103 103)⟩,⟨⟨(R u71 Z368 71),Z3488,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1046 u5 5),(R u36 Z1825 36),Z2651⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3663,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1189,(R u121 Z2102 121),Z2815⟩,⟨⟨(R u7 Z722 7),Z3833,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1372,(R u101 Z2317 101),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3333,(R u36 Z157 36),(R u36 Z157 36)⟩,Z926,Z1604,Z2465⟩,⟨⟨Z436,Z3524,Z436,Z436⟩,Z1080,(R u101 Z1901 101),(R u101 Z2734 101)⟩,⟨⟨(R Z621 u5 5),Z3719,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1212,Z2156,(R Z2856 u103 103)⟩,⟨⟨Z761,Z3880,Z761,Z761⟩,Z1448,Z2345,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3390,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z968 u67 67),Z1642,(R u57 Z2503 57)⟩,⟨⟨Z479,Z3575,Z479,Z479⟩,(R (R Z1123 u82 82) u94 94),(R u101 Z1937 101),Z2769⟩,⟨⟨Z657,Z3759,Z657,Z657⟩,Z1235,(R (R Z2195 u44 44) u59 59),Z2889⟩,⟨⟨Z785,Z3976,Z785,Z785⟩,Z1503,Z2369,Z3211⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3434,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z996 u28 28),Z1729,Z2594⟩,⟨⟨Z523,Z3615,Z523,Z523⟩,Z1151,Z2051,Z2794⟩,⟨⟨Z687,Z3791,Z687,Z687⟩,(R u90 Z1317 90),(R (R Z2273 u100 100) u124 124),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z805,Z4043,Z805,Z805⟩,Z1557,Z2392,Z3259⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3317,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨Z876,Z4163,Z876,Z876⟩,Z1586,Z2435⟩,⟨⟨(R u1 Z389 1),Z3501,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1053,(R u36 Z1834 36),(R u36 Z2659 36)⟩,⟨⟨Z583,Z3674,Z583,Z583⟩,Z1195,Z2117,(R Z2829 u39 39)⟩,⟨⟨(R u71 Z733 71),Z3841,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1390,Z2329,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3338,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z942 u3 3),Z1609,Z2473⟩,⟨⟨Z447,Z3530,Z447,Z447⟩,Z1090,(R u37 Z1909 37),Z2753⟩,⟨⟨Z631,Z3733,Z631,Z631⟩,Z1219,(R Z2166 u122 122),Z2860⟩,⟨⟨Z769,Z3884,Z769,Z769⟩,Z1469,Z2349,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z293,Z3397,Z293,Z293⟩,Z974,(R Z1653 u94 94),Z2551⟩,⟨⟨Z493,Z3589,Z493,Z493⟩,(R (R Z1127 u82 82) u94 94),(R u101 Z1941 101),Z2773⟩,⟨⟨Z665,Z3763,Z665,Z665⟩,(R u57 Z1253 57),Z2209,(R Z2906 u116 116)⟩,⟨⟨Z791,Z3983,Z791,Z791⟩,Z1510,Z2373,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3443,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1019 u82 82) u116 116),Z1755,(R Z2616 u59 59)⟩,⟨⟨Z538,Z3619,Z538,Z538⟩,(R u71 Z1165 71),(R (R Z2059 u100 100) u103 103),Z2798⟩,⟨⟨Z700,Z3810,Z700,Z700⟩,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R u37 Z2278 37),(R u121 Z2940 121)⟩,⟨⟨Z810,Z4057,Z810,Z810⟩,Z1562,(R Z2406 u39 39),Z3263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3322,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z885 u26 26),Z1591,(R Z2457 u44 44)⟩,⟨⟨Z410,Z3508,Z410,Z410⟩,Z1060,(R (R u36 Z1843 36) u44 44),Z2700⟩,⟨⟨Z595,Z3707,Z595,Z595⟩,Z1199,(R (R Z2138 u44 44) u58 58),Z2836⟩,⟨⟨(R u71 Z742 71),Z3868,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u90 Z1422 90),Z2335,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3373,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,Z948,(R (R Z1629 u28 28) u64 64),Z2484⟩,⟨⟨Z458,Z3540,Z458,Z458⟩,Z1095,(R u37 Z1913 37),Z2758⟩,⟨⟨Z641,Z3750,Z641,Z641⟩,Z1223,Z2170,(R Z2880 u64 64)⟩,⟨⟨Z773,Z3954,Z773,Z773⟩,Z1473,Z2358,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3408,(R u7 Z305 7),(R u7 Z305 7)⟩,Z982,Z1657,(R Z2565 u58 58)⟩,⟨⟨Z499,Z3599,Z499,Z499⟩,(R u7 Z1137 7),(R u36 Z2023 36),Z2783⟩,⟨⟨Z674,Z3778,Z674,Z674⟩,(R u121 (R u90 Z1268 90) 121),Z2219,(R Z2910 u116 116)⟩,⟨⟨Z797,Z3994,Z797,Z797⟩,Z1520,Z2377,Z3246⟩⟩,⟨⟨⟨Z360,Z3451,Z360,Z360⟩,Z1023,(R u36 Z1773 36),Z2638⟩,⟨⟨(R Z545 u67 67),Z3651,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u71 Z1172 71),(R u57 Z2070 57),Z2803⟩,⟨⟨(R Z704 u94 94),Z3825,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1353,(R u37 Z2294 37),(R u121 Z3036 121)⟩,⟨⟨(R u1 Z821 1),(R (R Z4076 u60 60) u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,Z1566,Z2411,Z3298⟩⟩⟩,⟨⟨⟨⟨Z152,Z3327,Z152,Z152⟩,Z919,Z1597,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u65 Z424 65),Z3514,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1073 u69 69),(R u37 Z1885 37),(R u37 Z2716 37)⟩,⟨⟨Z599,Z3713,Z599,Z599⟩,Z1205,(R (R Z2143 u44 44) u58 58),Z2843⟩,⟨⟨(R u71 Z749 71),Z3876,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u90 Z1432 90),Z2341,(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z263,Z3384,Z263,Z263⟩,Z958,Z1637,(R u57 Z2490 57)⟩,⟨⟨(R u90 Z472 90),Z3555,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1100,(R u101 Z1933 101),Z2765⟩,⟨⟨(R Z651 u69 69),Z3755,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1227,(R (R Z2191 u44 44) u59 59),(R Z2884 u64 64)⟩,⟨⟨Z777,Z3963,Z777,Z777⟩,(R Z1497 u94 94),Z2365,(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3427,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z992 u28 28),(R u36 Z1724 36),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122)⟩,⟨⟨Z509,Z3610,Z509,Z509⟩,(R u7 Z1145 7),(R u36 Z2029 36),Z2790⟩,⟨⟨Z678,Z3784,Z678,Z678⟩,(R u121 Z1276 121),Z2250,(R u57 Z2925 57)⟩,⟨⟨Z801,Z4000,Z801,Z801⟩,Z1553,Z2383,Z3255⟩⟩,⟨⟨⟨(R u71 Z364 71),Z3460,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1032,(R u36 Z1819 36),(R (R Z2644 u113 113) u116 116)⟩,⟨⟨Z551,Z3656,Z551,Z551⟩,Z1182,(R Z2086 u33 33),Z2808⟩,⟨⟨(R u7 Z714 7),Z3829,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2310 101),(R u121 Z3040 121)⟩,⟨⟨(R u1 Z830 1),Z4145,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1572,Z2418,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3313 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z865,Z4158,Z865,Z865⟩,Z1583,(R Z2432 u103 103)⟩,⟨⟨(R u71 Z369 71),Z3491,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1049 u5 5),(R u36 Z1828 36),(R u36 Z2653 36)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3665,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1191,(R u121 Z2106 121),Z2817⟩,⟨⟨(R u7 Z723 7),Z3835,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1373,(R u101 Z2320 101),(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z158,Z3335,Z158,Z158⟩,Z932,Z1605,Z2466⟩,⟨⟨Z440,Z3525,Z440,Z440⟩,Z1083,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2736 101)⟩,⟨⟨(R Z625 u5 5),Z3721,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1213,Z2158,(R Z2857 u103 103)⟩,⟨⟨Z764,Z3881,Z764,Z764⟩,Z1449,Z2346,Z3155⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3392,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z969 u67 67),Z1649,(R u57 Z2506 57)⟩,⟨⟨(R u90 Z482 90),Z3577,(R u90 Z482 90),(R u90 Z482 90)⟩,(R (R Z1124 u82 82) u94 94),(R u101 Z1938 101),Z2770⟩,⟨⟨Z659,Z3760,Z659,Z659⟩,(R u57 Z1248 57),Z2198,Z2894⟩,⟨⟨Z787,(R (R Z3977 u60 60) u124 124),Z787,Z787⟩,Z1504,Z2370,Z3225⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3436,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1001,Z1730,Z2604⟩,⟨⟨Z529,Z3616,Z529,Z529⟩,(R u71 Z1158 71),Z2052,Z2795⟩,⟨⟨Z689,Z3792,Z689,Z689⟩,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z2274 u100 100) u124 124),(R u121 Z2935 121)⟩,⟨⟨Z806,Z4046,Z806,Z806⟩,Z1558,Z2394,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3318,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z877,Z4164,Z877,Z877⟩,Z1588,Z2437⟩,⟨⟨(R u1 Z392 1),Z3503,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1054,(R u36 Z1837 36),Z2660⟩,⟨⟨Z588,Z3675,Z588,Z588⟩,Z1196,Z2124,(R Z2830 u39 39)⟩,⟨⟨(R u71 Z736 71),Z3854,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1391,Z2330,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z184,Z3339,Z184,Z184⟩,(R Z943 u3 3),Z1614,Z2476⟩,⟨⟨Z451,Z3531,Z451,Z451⟩,Z1091,(R u37 Z1910 37),Z2754⟩,⟨⟨Z632,Z3739,Z632,Z632⟩,Z1220,(R Z2167 u122 122),Z2862⟩,⟨⟨Z770,Z3885,Z770,Z770⟩,Z1470,Z2351,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3401,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z976,(R Z1654 u94 94),Z2560⟩,⟨⟨Z494,Z3591,Z494,Z494⟩,(R (R Z1128 u82 82) u94 94),Z1957,Z2778⟩,⟨⟨Z668,Z3764,Z668,Z668⟩,(R u57 Z1254 57),Z2214,(R Z2907 u116 116)⟩,⟨⟨Z794,Z3984,Z794,Z794⟩,Z1514,Z2374,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3445,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1020 u82 82) u116 116),(R (R (R Z1760 u66 66) u97 97) u100 100),(R Z2618 u59 59)⟩,⟨⟨(R Z540 u67 67),Z3620,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u71 Z1167 71),(R (R Z2060 u100 100) u103 103),Z2799⟩,⟨⟨(R Z701 u94 94),Z3820,(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R u37 Z2281 37),(R u121 Z2941 121)⟩,⟨⟨Z811,(R (R Z4062 u60 60) u124 124),Z811,Z811⟩,Z1563,(R Z2407 u39 39),Z3292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3323,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z888 u26 26),Z1592,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u65 Z415 65),Z3509,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1064,(R (R u36 Z1844 36) u44 44),(R u37 Z2703 37)⟩,⟨⟨Z596,Z3708,Z596,Z596⟩,Z1200,(R (R Z2140 u44 44) u58 58),Z2837⟩,⟨⟨(R u71 Z745 71),Z3873,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u90 Z1423 90),Z2336,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z247,Z3375,Z247,Z247⟩,Z950,(R Z1630 u64 64),Z2485⟩,⟨⟨Z467,Z3545,Z467,Z467⟩,Z1097,(R u37 Z1915 37),Z2760⟩,⟨⟨Z644,Z3752,Z644,Z644⟩,Z1224,Z2183,(R Z2881 u64 64)⟩,⟨⟨Z774,(R (R Z3957 u60 60) u124 124),Z774,Z774⟩,(R Z1494 u94 94),Z2359,Z3186⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3410,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z986,(R Z1658 u94 94),(R Z2566 u58 58)⟩,⟨⟨Z500,Z3601,Z500,Z500⟩,(R u7 Z1139 7),Z2025,Z2784⟩,⟨⟨Z675,Z3780,Z675,Z675⟩,(R u121 (R u90 Z1270 90) 121),Z2220,(R Z2911 u116 116)⟩,⟨⟨Z798,Z3995,Z798,Z798⟩,(R Z1521 u26 26),Z2379,Z3251⟩⟩,⟨⟨⟨(R u71 Z361 71),Z3452,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1024,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R Z2641 u113 113) u116 116)⟩,⟨⟨Z546,Z3652,Z546,Z546⟩,(R u71 Z1174 71),(R u57 Z2074 57),Z2804⟩,⟨⟨Z705,Z3826,Z705,Z705⟩,Z1355,Z2299,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z823 1),(R (R Z4137 u60 60) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1568,Z2412,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u36 Z154 36),Z3328,(R u36 Z154 36),(R u36 Z154 36)⟩,Z921,Z1598,Z2462⟩,⟨⟨(R u65 Z427 65),Z3515,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1075 u69 69),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u37 Z2719 37)⟩,⟨⟨Z602,Z3715,Z602,Z602⟩,Z1206,Z2150,Z2847⟩,⟨⟨(R u71 Z751 71),Z3877,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u90 Z1434 90),Z2342,(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z264,Z3385,Z264,Z264⟩,Z961,Z1638,(R u57 Z2493 57)⟩,⟨⟨Z473,Z3557,Z473,Z473⟩,Z1101,(R u101 Z1934 101),Z2766⟩,⟨⟨Z652,Z3756,Z652,Z652⟩,Z1228,(R Z2192 u44 44),(R Z2885 u64 64)⟩,⟨⟨Z778,Z3965,Z778,Z778⟩,(R Z1498 u94 94),Z2366,(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3430,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z993,(R u36 Z1726 36),(R (R (R Z2590 u82 82) u113 113) u116 116)⟩,⟨⟨Z512,Z3612,Z512,Z512⟩,(R u7 Z1146 7),(R u36 Z2030 36),Z2791⟩,⟨⟨Z679,Z3786,Z679,Z679⟩,(R u121 Z1277 121),Z2253,(R u57 Z2926 57)⟩,⟨⟨Z802,(R (R Z4014 u60 60) u124 124),Z802,Z802⟩,Z1554,Z2385,Z3256⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3467,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1034,(R u36 Z1821 36),(R Z2646 u113 113)⟩,⟨⟨(R Z567 u28 28),Z3658,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1183,(R u121 Z2093 121),Z2810⟩,⟨⟨(R u7 Z716 7),Z3830,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2311 101),(R u121 Z3041 121)⟩,⟨⟨Z833,(R (R Z4150 u60 60) u124 124),Z833,Z833⟩,Z1579,Z2420,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z3315 u124 124),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z868,(R (R Z4159 u60 60) u124 124),Z868,Z868⟩,Z1584,(R Z2433 u103 103)⟩,⟨⟨(R u71 Z370 71),Z3495,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1050,(R u36 Z1830 36),Z2654⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3666,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1193,(R u121 Z2109 121),Z2821⟩,⟨⟨(R u7 Z725 7),Z3837,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1385,(R u101 Z2322 101),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3336,(R u36 Z159 36),(R u36 Z159 36)⟩,Z935,Z1606,Z2470⟩,⟨⟨Z441,Z3527,Z441,Z441⟩,Z1087,Z1905,(R u101 Z2742 101)⟩,⟨⟨Z628,Z3722,Z628,Z628⟩,Z1215,Z2161,(R Z2858 u103 103)⟩,⟨⟨Z765,Z3882,Z765,Z765⟩,Z1450,Z2347,Z3158⟩⟩,⟨⟨⟨Z287,Z3394,Z287,Z287⟩,Z970,Z1650,Z2541⟩,⟨⟨(R u90 Z485 90),Z3578,(R u90 Z485 90),(R u90 Z485 90)⟩,(R Z1125 u82 82),(R u101 Z1939 101),Z2771⟩,⟨⟨Z663,Z3761,Z663,Z663⟩,(R u57 Z1250 57),Z2201,Z2900⟩,⟨⟨Z788,Z3980,Z788,Z788⟩,Z1508,Z2371,Z3231⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3437,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1017 u82 82),Z1731,Z2613⟩,⟨⟨Z531,Z3617,Z531,Z531⟩,(R u71 Z1161 71),Z2053,Z2796⟩,⟨⟨Z696,Z3801,Z696,Z696⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z2275 u100 100) u124 124),(R u121 Z2937 121)⟩,⟨⟨Z807,(R (R Z4047 u60 60) u124 124),Z807,Z807⟩,Z1559,Z2401,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3319,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z880,(R (R Z4165 u60 60) u124 124),Z880,Z880⟩,Z1589,Z2444⟩,⟨⟨(R u1 Z398 1),Z3505,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1056,(R (R u36 Z1839 36) u44 44),(R u36 Z2663 36)⟩,⟨⟨Z591,Z3689,Z591,Z591⟩,Z1197,Z2126,Z2833⟩,⟨⟨(R u71 Z739 71),Z3861,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1393,Z2332,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3341,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,Z945,(R Z1627 u28 28),Z2482⟩,⟨⟨Z453,Z3534,Z453,Z453⟩,Z1092,(R u37 Z1911 37),Z2755⟩,⟨⟨Z635,Z3743,Z635,Z635⟩,Z1221,(R Z2168 u122 122),Z2869⟩,⟨⟨Z771,Z3886,Z771,Z771⟩,Z1471,Z2353,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3403,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z977,(R Z1655 u94 94),(R Z2562 u58 58)⟩,⟨⟨Z496,Z3593,Z496,Z496⟩,(R u7 Z1132 7),Z2011,Z2780⟩,⟨⟨Z670,Z3775,Z670,Z670⟩,(R Z1256 u26 26),Z2217,(R Z2908 u116 116)⟩,⟨⟨Z795,Z3992,Z795,Z795⟩,Z1515,Z2375,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3446,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1021 u116 116),(R (R (R Z1761 u66 66) u97 97) u100 100),(R Z2619 u59 59)⟩,⟨⟨(R Z541 u67 67),Z3644,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u71 Z1169 71),Z2064,Z2800⟩,⟨⟨(R Z702 u94 94),Z3823,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1341,(R u37 Z2285 37),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z814 1),Z4063,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1564,(R Z2408 u39 39),Z3293⟩⟩⟩,⟨⟨⟨⟨Z61,Z3324,Z61,Z61⟩,(R Z889 u26 26),Z1594,(R Z2459 u64 64)⟩,⟨⟨(R u65 Z418 65),Z3510,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1067,(R u37 Z1875 37),(R u37 Z2710 37)⟩,⟨⟨Z597,Z3710,Z597,Z597⟩,Z1201,(R (R Z2141 u44 44) u58 58),Z2839⟩,⟨⟨(R u71 Z746 71),Z3874,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1426,Z2339,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z259,Z3380,Z259,Z259⟩,Z952,(R (R Z1631 u28 28) u64 64),Z2486⟩,⟨⟨(R u90 Z469 90),Z3546,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1098,Z1931,Z2762⟩,⟨⟨(R Z646 u69 69),Z3753,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1225,Z2185,Z2882⟩,⟨⟨Z775,Z3958,Z775,Z775⟩,(R Z1495 u94 94),Z2361,Z3198⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3424,(R u71 Z320 71),(R u71 Z320 71)⟩,Z989,Z1712,(R Z2567 u58 58)⟩,⟨⟨Z503,Z3602,Z503,Z503⟩,(R u7 Z1141 7),Z2026,Z2786⟩,⟨⟨Z676,Z3782,Z676,Z676⟩,(R u121 (R u90 Z1271 90) 121),Z2221,(R u57 Z2923 57)⟩,⟨⟨Z799,(R (R Z3996 u60 60) u124 124),Z799,Z799⟩,(R Z1525 u26 26),Z2380,Z3252⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3454,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1025,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R Z2642 u113 113) u116 116)⟩,⟨⟨Z547,Z3653,Z547,Z547⟩,(R u71 Z1175 71),(R u57 Z2076 57),Z2806⟩,⟨⟨(R u7 Z710 7),Z3827,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1358,(R u101 Z2304 101),(R u121 Z3038 121)⟩,⟨⟨(R u1 Z825 1),Z4143,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1569,Z2414,Z3300⟩⟩⟩,⟨⟨⟨⟨Z155,Z3330,Z155,Z155⟩,Z922,Z1600,Z2463⟩,⟨⟨(R u65 Z428 65),Z3519,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1076,(R u101 Z1891 101),Z2722⟩,⟨⟨Z605,Z3716,Z605,Z605⟩,Z1209,Z2152,Z2850⟩,⟨⟨Z758,Z3878,Z758,Z758⟩,(R Z1445 u124 124),Z2343,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z266,Z3386,Z266,Z266⟩,(R Z964 u67 67),Z1639,(R u57 Z2497 57)⟩,⟨⟨(R u90 Z476 90),Z3572,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1102,(R u101 Z1935 101),Z2767⟩,⟨⟨Z653,Z3757,Z653,Z653⟩,Z1231,(R (R Z2193 u44 44) u59 59),Z2887⟩,⟨⟨Z780,Z3972,Z780,Z780⟩,Z1499,Z2367,(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨Z334,Z3432,Z334,Z334⟩,(R Z994 u28 28),(R u36 Z1727 36),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122)⟩,⟨⟨(R Z515 u3 3),Z3613,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u7 Z1148 7),Z2031,Z2792⟩,⟨⟨Z683,Z3787,Z683,Z683⟩,(R u121 Z1279 121),Z2256,(R u57 Z2927 57)⟩,⟨⟨Z803,Z4034,Z803,Z803⟩,Z1555,Z2388,Z3257⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3469,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1038,(R u36 Z1822 36),Z2648⟩,⟨⟨(R Z568 u44 44),Z3660,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1184,(R u121 Z2096 121),Z2811⟩,⟨⟨(R u7 Z719 7),Z3831,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2313 101),Z3105⟩,⟨⟨(R u65 Z849 65),Z4153,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1580,Z2424,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z3316 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z871,(R (R Z4162 u60 60) u124 124),Z871,Z871⟩,Z1585,(R Z2434 u103 103)⟩,⟨⟨Z386,Z3500,Z386,Z386⟩,Z1051,(R u36 Z1831 36),(R u36 Z2657 36)⟩,⟨⟨Z573,Z3670,Z573,Z573⟩,Z1194,(R Z2112 u97 97),Z2824⟩,⟨⟨Z728,Z3840,Z728,Z728⟩,Z1389,Z2325,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3337,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z940 u3 3),Z1608,Z2472⟩,⟨⟨Z444,Z3528,Z444,Z444⟩,Z1089,(R u37 Z1907 37),(R Z2748 u113 113)⟩,⟨⟨Z629,Z3724,Z629,Z629⟩,Z1217,(R Z2164 u122 122),Z2859⟩,⟨⟨Z768,Z3883,Z768,Z768⟩,Z1451,Z2348,Z3178⟩⟩,⟨⟨⟨Z288,Z3395,Z288,Z288⟩,Z971,Z1651,Z2547⟩,⟨⟨(R Z488 u66 66),Z3579,(R Z488 u66 66),(R Z488 u66 66)⟩,(R Z1126 u94 94),(R u101 Z1940 101),Z2772⟩,⟨⟨Z664,Z3762,Z664,Z664⟩,(R u57 Z1251 57),Z2207,Z2901⟩,⟨⟨Z790,Z3982,Z790,Z790⟩,Z1509,Z2372,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3439,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1018 u82 82) u116 116),Z1732,(R Z2615 u59 59)⟩,⟨⟨Z535,Z3618,Z535,Z535⟩,(R u71 Z1163 71),Z2057,Z2797⟩,⟨⟨(R Z699 u94 94),Z3809,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2276,(R u121 Z2938 121)⟩,⟨⟨Z809,Z4049,Z809,Z809⟩,Z1560,(R Z2404 u39 39),Z3262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3321,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,(R (R Z4166 u60 60) u124 124),Z883,Z883⟩,Z1590,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u1 Z401 1),Z3506,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1058,(R (R u36 Z1842 36) u44 44),(R u36 Z2666 36)⟩,⟨⟨Z594,Z3703,Z594,Z594⟩,Z1198,Z2135,Z2834⟩,⟨⟨(R u71 Z740 71),Z3866,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u90 Z1421 90),Z2333,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3372,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,Z947,(R (R Z1628 u28 28) u64 64),Z2483⟩,⟨⟨Z455,Z3536,Z455,Z455⟩,Z1094,(R u37 Z1912 37),Z2757⟩,⟨⟨Z637,Z3746,Z637,Z637⟩,Z1222,(R Z2169 u122 122),Z2875⟩,⟨⟨Z772,Z3945,Z772,Z772⟩,Z1472,Z2356,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3405,(R u7 Z304 7),(R u7 Z304 7)⟩,Z980,(R Z1656 u94 94),(R Z2563 u58 58)⟩,⟨⟨Z497,Z3596,Z497,Z497⟩,(R u7 Z1135 7),(R u36 Z2022 36),Z2781⟩,⟨⟨Z673,Z3776,Z673,Z673⟩,(R u121 (R u90 Z1265 90) 121),Z2218,Z2909⟩,⟨⟨Z796,Z3993,Z796,Z796⟩,Z1516,Z2376,Z3241⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3449,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1022 u82 82) u116 116),Z1765,(R Z2620 u59 59)⟩,⟨⟨(R Z544 u67 67),Z3645,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u71 Z1171 71),(R u57 Z2067 57),Z2802⟩,⟨⟨(R Z703 u94 94),Z3824,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1352,(R u37 Z2291 37),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R u1 Z819 1),Z4073,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1565,Z2409,Z3294⟩⟩⟩,⟨⟨⟨⟨Z141,Z3325,Z141,Z141⟩,Z917,Z1595,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u65 Z422 65),Z3512,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1072 u69 69),(R u37 Z1876 37),(R u37 Z2712 37)⟩,⟨⟨Z598,Z3712,Z598,Z598⟩,Z1202,(R Z2142 u58 58),Z2841⟩,⟨⟨(R u71 Z748 71),Z3875,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u90 Z1431 90),Z2340,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z261,Z3382,Z261,Z261⟩,Z956,(R (R Z1632 u28 28) u64 64),Z2487⟩,⟨⟨Z470,Z3550,Z470,Z470⟩,Z1099,(R u101 Z1932 101),Z2764⟩,⟨⟨(R Z647 u69 69),Z3754,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1226,Z2188,(R Z2883 u64 64)⟩,⟨⟨Z776,Z3960,Z776,Z776⟩,(R Z1496 u94 94),Z2362,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3425,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z991 u28 28),(R u36 Z1723 36),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z505,Z3604,Z505,Z505⟩,(R u7 Z1143 7),(R u36 Z2028 36),Z2788⟩,⟨⟨Z677,Z3783,Z677,Z677⟩,(R u121 Z1274 121),Z2222,(R u57 Z2924 57)⟩,⟨⟨Z800,Z3998,Z800,Z800⟩,(R Z1526 u26 26),Z2382,Z3253⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3458,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1028,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z548,Z3654,Z548,Z548⟩,Z1177,(R u57 Z2080 57),Z2807⟩,⟨⟨(R u7 Z713 7),Z3828,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2307 101),(R u121 Z3039 121)⟩,⟨⟨(R u1 Z827 1),(R (R Z4144 u60 60) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,Z1571,Z2415,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u36 Z156 36),Z3332,(R u36 Z156 36),(R u36 Z156 36)⟩,Z924,Z1603,Z2464⟩,⟨⟨(R u65 Z431 65),Z3521,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1077,(R u101 Z1892 101),(R u101 Z2729 101)⟩,⟨⟨Z609,Z3718,Z609,Z609⟩,Z1210,Z2154,(R Z2855 u103 103)⟩,⟨⟨Z759,Z3879,Z759,Z759⟩,Z1447,Z2344,(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z267,Z3388,Z267,Z267⟩,(R Z966 u67 67),Z1641,(R u57 Z2499 57)⟩,⟨⟨(R u90 Z478 90),Z3574,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1112,(R u101 Z1936 101),Z2768⟩,⟨⟨Z655,Z3758,Z655,Z655⟩,Z1233,(R (R Z2194 u44 44) u59 59),Z2888⟩,⟨⟨Z782,Z3973,Z782,Z782⟩,Z1502,Z2368,(R (R Z3210 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3433,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z995 u28 28),(R u36 Z1728 36),(R (R (R Z2592 u82 82) u113 113) u122 122)⟩,⟨⟨(R Z519 u3 3),Z3614,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u7 Z1149 7),(R Z2035 u39 39),Z2793⟩,⟨⟨Z685,Z3789,Z685,Z685⟩,(R u121 Z1280 121),Z2262,(R u57 Z2928 57)⟩,⟨⟨Z804,Z4042,Z804,Z804⟩,Z1556,Z2389,Z3258⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3477,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1044 u5 5),(R u36 Z1824 36),(R u36 Z2650 36)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3661,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1187,(R u121 Z2100 121),Z2813⟩,⟨⟨(R u7 Z720 7),Z3832,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1367 u59 59),(R u101 Z2316 101),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z851 65),Z4154,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1581,Z2427,(R Z3311 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
