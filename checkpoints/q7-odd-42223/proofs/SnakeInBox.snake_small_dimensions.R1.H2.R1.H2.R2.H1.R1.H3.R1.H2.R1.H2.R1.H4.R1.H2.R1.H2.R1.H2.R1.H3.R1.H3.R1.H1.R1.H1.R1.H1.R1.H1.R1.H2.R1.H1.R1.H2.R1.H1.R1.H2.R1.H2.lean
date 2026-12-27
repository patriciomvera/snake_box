import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2468369 : Store4 := (node (node (node (node (node (lf 286725) (lf 32438747504683) (lf 59930162274341) (lf 3424613)) (node (lf 1695889) (lf 1499191) (lf 130307497500845) (lf 15301927012)) (node (lf 10330573015638421454856) (lf 105015911309487) (lf 1720444884831944766) (lf 12214337590)) (node (lf 2214830097) (lf 1958095) (lf 3244331) (lf 2214830097))) (node (node (lf 2483200005) (lf 1351139264859291684) (lf 61029808136231) (lf 3408241)) (node (lf 11879587985) (lf 136901614297241) (lf 140203773452463) (lf 10201194520)) (node (lf 50031738724379) (lf 565315) (lf 3260675) (lf 126456320278586)) (node (lf 11476983971) (lf 12617996333166656798742) (lf 3473719) (lf 11476983971))) (node (node (lf 581639) (lf 7449600047) (lf 1925227) (lf 3441021)) (node (lf 10182728842672787832836) (lf 855787295844155546) (lf 140754200363224) (lf 10469687324)) (node (lf 103914654638221) (lf 4765294601) (lf 3244303) (lf 15435874371)) (node (lf 125905692565667) (lf 6241755165) (lf 3227975) (lf 125905692565667))) (node (node (lf 83572078723204) (lf 3959840803) (lf 8389501029) (lf 11543830572)) (node (lf 47830836387863) (lf 1564735) (lf 208915598884956) (lf 16644407340)) (node (lf 12819112095) (lf 7315628109) (lf 3490073) (lf 15301640278)) (node (lf 56628540203047) (lf 14966964382) (lf 3408215) (lf 56628540203047)))) (node (node (node (lf 1106053) (lf 10994736881380318601250) (lf 1603340847750348836) (lf 3359079)) (node (lf 1695903) (lf 1396146124410372118) (lf 1135037413930401964) (lf 2031751)) (node (lf 119307280507017) (lf 140200551866527) (lf 140754603065534) (lf 12214517814)) (node (lf 4362346521) (lf 1777861) (lf 3440941) (lf 4362346521))) (node (node (lf 11074084997) (lf 130303739125925) (lf 1612349146650951718) (lf 3506545)) (node (lf 1812111379) (lf 136351858458776) (lf 24696963180) (lf 126454038577176)) (node (lf 10604478619) (lf 6778626117) (lf 3350935) (lf 548928)) (node (lf 3557072931) (lf 5973401625) (lf 3277119) (lf 3557072931))) (node (node (lf 1630343) (lf 16040452267) (lf 109412288176133265261609002) (lf 3359103)) (node (lf 99516071190661) (lf 103916399665309) (lf 1153058409375531192) (lf 138548935098396)) (node (lf 8117414157133615939732) (lf 180325813108744) (lf 3457297) (lf 704591)) (node (lf 125905692565637) (lf 16980353229) (lf 3424585) (lf 125905692565637))) (node (node (lf 9887797112474236461060) (lf 169328347856932) (lf 8389500973) (lf 12214919222)) (node (lf 84022336846697872777953286) (lf 69823350956091) (lf 141304224522429) (lf 102266661453876)) (node (lf 14966579355) (lf 14832738501) (lf 3522845) (lf 17046683734)) (node (lf 127005875364007) (lf 1585318752055656480) (lf 3539287) (lf 127005875364007)))) (node (node (node (lf 1089541) (lf 129204227498147) (lf 130307497435301) (lf 3506535)) (node (lf 1140957193) (lf 105015642742935) (lf 8523735147) (lf 17046757502)) (node (lf 6789122479188201341064) (lf 1144019321196232862) (lf 17249059068) (lf 138550679928886)) (node (lf 88521290514576) (lf 1613973) (lf 3391797) (lf 88521290514576))) (node (node (lf 13221601413) (lf 130303739076749) (lf 130857454854310) (lf 3424627)) (node (lf 1220629) (lf 11585104751532957909034) (lf 1007715) (lf 94568469331996)) (node (lf 51129505521685) (lf 13758931077) (lf 3514795) (lf 15301640256)) (node (lf 3020201989) (lf 6376104027) (lf 3408193) (lf 3020201989))) (node (node (lf 1677795333) (lf 11879694480) (lf 130857723322538) (lf 3473791)) (node (lf 10537312389) (lf 139100906021021) (lf 8389615675) (lf 102266124582956)) (node (lf 4228128799) (lf 1695949) (lf 3277077) (lf 15435874383)) (node (lf 1026919682161262724) (lf 138553297830044) (lf 3162443) (lf 1026919682161262724))) (node (node (lf 95118293082253) (lf 169328347742228) (lf 59930162339885) (lf 1105984)) (node (lf 100066162565254) (lf 69823350956079) (lf 139104060407996) (lf 13893009460)) (node (lf 1318945) (lf 8707854109071898083468) (lf 3227943) (lf 139653278580836)) (node (lf 2617548809) (lf 6913040483) (lf 3408225) (lf 2617548809)))) (node (node (node (lf 4630585349) (lf 1053937981860438178) (lf 129757741613220) (lf 3211631)) (node (lf 10805715085) (lf 101167352037526) (lf 69826438324327) (lf 100065759117336)) (node (lf 7969822190145161576584) (lf 175926223028256) (lf 3187075) (lf 12482895930)) (node (lf 3422855203) (lf 52232641372183) (lf 3522869) (lf 3422855203))) (node (node (lf 1105927) (lf 8707709974640019669132) (lf 136904835916005) (lf 3219847)) (node (lf 15944596496389) (lf 105016045559979) (lf 141303956185305) (lf 10469507100)) (node (lf 10478164982626875768844) (lf 6912925767) (lf 3195149) (lf 17046683712)) (node (lf 6778298373) (lf 8389369947) (lf 3522881) (lf 6778298373))) (node (node (lf 139273) (lf 3557187603) (lf 7315742765) (lf 10201653272)) (node (lf 1237015) (lf 139100905906333) (lf 2072701) (lf 13892943916)) (node (lf 6375596055) (lf 1679437) (lf 3375385) (lf 16912449615)) (node (lf 6912532515) (lf 6376087583) (lf 3293515) (lf 6912532515))) (node (node (lf 9961593105864873607174) (lf 103366442524836) (lf 130307900350637) (lf 1695879)) (node (lf 18143619768329) (lf 69823216672815) (lf 69827243532351) (lf 16644472884)) (node (lf 4362346527) (lf 909391) (lf 3457321) (lf 16913465468)) (node (lf 162730271342600) (lf 6913024035) (lf 3514795) (lf 162730271342600))))) (node (node (node (node (lf 548869) (lf 58827831877675) (lf 1603340847750594628) (lf 3457381)) (node (lf 1302663) (lf 34638307581975) (lf 139104127393965) (lf 15435874311)) (node (lf 10330573015638421438472) (lf 105015911309471) (lf 1720444884026638398) (lf 12214362166)) (node (lf 4362346525) (lf 14027440332) (lf 3309867) (lf 4362346525))) (node (node (lf 4630683653) (lf 1351139264859291660) (lf 1612349146651181126) (lf 3441009)) (node (lf 14027071633) (lf 136901614280857) (lf 1144045712696787118) (lf 13892780056)) (node (lf 50031738740763) (lf 581699) (lf 3285391) (lf 16644522042)) (node (lf 93469629776035) (lf 1777753) (lf 3522871) (lf 93469629776035))) (node (node (lf 1122439) (lf 12819243183) (lf 7449976939) (lf 3473789)) (node (lf 86321931657349) (lf 103366643761306) (lf 140754200363192) (lf 125354795368476)) (node (lf 121508719763613) (lf 5973254153) (lf 3260687) (lf 2031683)) (node (lf 125906229436579) (lf 8389369885) (lf 3342663) (lf 125906229436579))) (node (node (lf 1155085) (lf 3959840787) (lf 7315693645) (lf 12080021511)) (node (lf 47832447000599) (lf 35738356244535) (lf 1711436586065690716) (lf 138550008840236)) (node (lf 14966595743) (lf 6241755149) (lf 3522841) (lf 15435874390)) (node (lf 88859811120685952352403462) (lf 6376103969) (lf 3424599) (lf 88859811120685952352403462)))) (node (node (node (lf 1335429) (lf 96218878664867) (lf 130307766132933) (lf 3408231)) (node (lf 1695919) (lf 1396149973036613654) (lf 1135037413527748780) (lf 16912449543)) (node (lf 119309428007063) (lf 140200551833775) (lf 140754602934462) (lf 125356540198966)) (node (lf 4362346513) (lf 1777813) (lf 3457325) (lf 4362346513))) (node (node (lf 13221568645) (lf 130303739125901) (lf 131407277777063) (lf 3539313)) (node (lf 1812127763) (lf 1531963) (lf 24696963180) (lf 16644243480)) (node (lf 12483543195) (lf 6778560517) (lf 3416479) (lf 647232)) (node (lf 6778298403) (lf 729113) (lf 3326271) (lf 6778298403))) (node (node (lf 1122313) (lf 12819226791) (lf 16040960235) (lf 3383707)) (node (lf 10268876933) (lf 139100906021045) (lf 8523849851) (lf 139648446742556)) (node (lf 8117414155484147122316) (lf 180325813092360) (lf 3490065) (lf 1695830)) (node (lf 125906229436549) (lf 14832738461) (lf 3457353) (lf 125906229436549))) (node (node (lf 9887797121270329483268) (lf 169328347856916) (lf 7315497005) (lf 12482723847)) (node (lf 84023517546408279781031942) (lf 35738356211759) (lf 140754468831452) (lf 12080119860)) (node (lf 12819095703) (lf 15906480325) (lf 3178789) (lf 126459138850916)) (node (lf 819750800901554310) (lf 193520355475488) (lf 3277149) (lf 819750800901554310)))) (node (node (node (lf 872488965) (lf 129205167038635) (lf 129757943210180) (lf 3539303)) (node (lf 2214731785) (lf 855785096552431766) (lf 8523735143) (lf 85772107743256)) (node (lf 7969714099905612644488) (lf 1144019320927797406) (lf 17249059064) (lf 139650191573046)) (node (lf 88521290481808) (lf 14832836805) (lf 3424565) (lf 88521290481808))) (node (node (lf 11074183301) (lf 6936768500368374268044) (lf 1071984270166769830) (lf 3252619)) (node (lf 15944596496403) (lf 11585104751532957909018) (lf 1007667) (lf 98966515908636)) (node (lf 51129505521677) (lf 15369543813) (lf 3547567) (lf 15435874368)) (node (lf 6778363941) (lf 6241869851) (lf 3440961) (lf 6778363941))) (node (node (lf 73733) (lf 3691421747) (lf 1941613) (lf 3506559)) (node (lf 12147990677) (lf 103915996946589) (lf 8523833451) (lf 11543248940)) (node (lf 2080595991) (lf 1925325) (lf 3211543) (lf 15436734566)) (node (lf 1026919682631049348) (lf 1826911) (lf 3195211) (lf 1026919682631049348))) (node (node (lf 95118293049477) (lf 103916265447589) (lf 68726792233005) (lf 1105987)) (node (lf 1253401) (lf 69823350956063) (lf 2089087) (lf 12080300084)) (node (lf 35736342749213) (lf 1695823) (lf 3375401) (lf 16644882534)) (node (lf 162730271342600) (lf 7181475939) (lf 3440993) (lf 162730271342600)))) (node (node (node (lf 1409392645) (lf 1053944579064430763) (lf 1062977070777794724) (lf 3285391)) (node (lf 10805715081) (lf 104465886920854) (lf 110621361574202983892762670) (lf 102264782405656)) (node (lf 7969822190145161560200) (lf 175926223028256) (lf 3195139) (lf 13893058618)) (node (lf 2886000675) (lf 1540282755513507910) (lf 3359031) (lf 2886000675))) (node (node (lf 73735) (lf 8707709976289488437388) (lf 15638249700) (lf 3375485)) (node (lf 29139004497941) (lf 105015911211163) (lf 141303956185273) (lf 10469531676)) (node (lf 88521223397525) (lf 98531217821735768159698950) (lf 3244301) (lf 1695811)) (node (lf 55528894341157) (lf 6241869853) (lf 3547567) (lf 55528894341157))) (node (node (lf 204809) (lf 3959873587) (lf 68726792478821) (lf 10469212167)) (node (lf 30238247673875) (lf 851282596235411612) (lf 68727732019293) (lf 11543429164)) (node (lf 6375858207) (lf 6241755205) (lf 3408153) (lf 16913129596)) (node (lf 3691372583) (lf 8523604055) (lf 3342667) (lf 3691372583))) (node (node (lf 1187975) (lf 103366442524820) (lf 139104127639725) (lf 704519)) (node (lf 10330320810210796666888) (lf 69823216672799) (lf 69826438225983) (lf 138550545711156)) (node (lf 35736342732825) (lf 1712335) (lf 3506473) (lf 17047683198)) (node (lf 19864535048) (lf 1876069) (lf 3539297) (lf 19864535048))))) (node (node (node (node (lf 548899) (lf 10994520702001000833058) (lf 1603340847750594596) (lf 3506533)) (node (lf 1433735) (lf 1396149973036711974) (lf 1135037413930598572) (lf 15436144742)) (node (lf 119307280507029) (lf 140200551866551) (lf 141304358887615) (lf 12214460470)) (node (lf 35736342700049) (lf 14027440272) (lf 3326251) (lf 35736342700049))) (node (node (lf 4630814725) (lf 1351139264859242508) (lf 1612349146651181094) (lf 3457393)) (node (lf 7674638256168252833928) (lf 101717040857240) (lf 24696963180) (lf 10201251864)) (node (lf 10404368998033204142098) (lf 811075) (lf 3293443) (lf 138550948364346)) (node (lf 1351717) (lf 729175) (lf 3359035) (lf 1351717))) (node (node (lf 1237127) (lf 11745452199) (lf 7315742763) (lf 3506557)) (node (lf 99516339658901) (lf 104466155389082) (lf 140754200232120) (lf 126454307012636)) (node (lf 6936696433977169445004) (lf 180325813108804) (lf 3293455) (lf 16912449603)) (node (lf 99517413499013) (lf 68725718491165) (lf 3375433) (lf 99517413499013))) (node (node (lf 15944059559941) (lf 1482805) (lf 7315693613) (lf 12080701492)) (node (lf 47832446984211) (lf 35738356244527) (lf 208915598770268) (lf 139649520484396)) (node (lf 10671579287) (lf 12249124504285601103884) (lf 3326235) (lf 2031702)) (node (lf 100617059360931) (lf 6241853473) (lf 3473751) (lf 100617059360931)))) (node (node (node (lf 1335431) (lf 102816082665643) (lf 130307766132901) (lf 3424615)) (node (lf 927837191354318982) (lf 105015777091751) (lf 1957999) (lf 16912539772)) (node (lf 119309428007061) (lf 140200551833759) (lf 140203706269886) (lf 126456051843126)) (node (lf 88521357631641) (lf 1810629) (lf 3522861) (lf 88521357631641))) (node (node (lf 10000375941) (lf 130304007577765) (lf 128108608413863) (lf 3359091)) (node (lf 3422740499) (lf 67624193450027) (lf 3014766) (lf 138548666662936)) (node (lf 1286173) (lf 11953940561512599404548) (lf 3449251) (lf 1695808)) (node (lf 29140078338083) (lf 16711884953) (lf 3350935) (lf 29140078338083))) (node (node (lf 1140924421) (lf 16040452263) (lf 15906726059) (lf 3408255)) (node (lf 12147957909) (lf 103916399599773) (lf 8389615723) (lf 98967589650476)) (node (lf 8117414157133615890572) (lf 630851) (lf 3522835) (lf 15301640271)) (node (lf 1026919682631049378) (lf 16980353181) (lf 3490121) (lf 1026919682631049378))) (node (node (lf 9887797121271134789636) (lf 1387137825643986964) (lf 68726792429645) (lf 12483354682)) (node (lf 100615985504407) (lf 35738356211743) (lf 140754468831420) (lf 12080144436)) (node (lf 14966579351) (lf 13758931085) (lf 3309861) (lf 16644866148)) (node (lf 1035923583015338118) (lf 193520355442720) (lf 3318163) (lf 1035923583015338118)))) (node (node (node (lf 1409359877) (lf 129205167022243) (lf 129757943210148) (lf 3359083)) (node (lf 1224996691971768328) (lf 104465954168998) (lf 7449927727) (lf 94568200896536)) (node (lf 7969822190145161576596) (lf 175926223028256) (lf 17249042680) (lf 12482773050)) (node (lf 1335331) (lf 14832836757) (lf 3473717) (lf 1335331))) (node (node (lf 13221798021) (lf 8707655931444491223180) (lf 127558852591782) (lf 3449251)) (node (lf 29138736029715) (lf 11585104751532957843482) (lf 811059) (lf 100066027552796)) (node (lf 51129237020685) (lf 125358017388676) (lf 3383707) (lf 2031680)) (node (lf 3557072901) (lf 6376087579) (lf 3473729) (lf 3557072901))) (node (node (lf 1677860873) (lf 3959857203) (lf 7315742821) (lf 3539327)) (node (lf 12147925125) (lf 139100905971885) (lf 8523833435) (lf 11543273516)) (node (lf 6375596059) (lf 1925327) (lf 3227927) (lf 2031695)) (node (lf 1368103) (lf 6376087639) (lf 3244363) (lf 1368103))) (node (node (lf 112711552966797) (lf 103916265447573) (lf 110016824868412175078228012) (lf 1695751)) (node (lf 18143619768341) (lf 69823216705591) (lf 69827243663455) (lf 125356405981236)) (node (lf 35736342749209) (lf 647239) (lf 3408169) (lf 138553901154406)) (node (lf 19864535076) (lf 6778806307) (lf 3473761) (lf 19864535076)))) (node (node (node (lf 2483134469) (lf 1417261) (lf 1892455) (lf 3342703)) (node (lf 11879456905) (lf 101717107974297) (lf 140203773485287) (lf 10201071640)) (node (lf 32437673631771) (lf 175926223028256) (lf 3227907) (lf 12482953274)) (node (lf 11208532131) (lf 1540282755513507862) (lf 3408183) (lf 11208532131))) (node (node (lf 188423) (lf 4228243495) (lf 16644907238) (lf 3391869)) (node (lf 29138736029701) (lf 104466222637226) (lf 141303956054201) (lf 10469629980)) (node (lf 121506840682651) (lf 13826056326) (lf 3162383) (lf 704579)) (node (lf 88255274414894044026257412) (lf 68725718605853) (lf 3178821) (lf 88255274414894044026257412))) (node (node (lf 84122371432581) (lf 3691405347) (lf 59930565189677) (lf 10470088732)) (node (lf 47830433718291) (lf 1135011022429847708) (lf 1711436586065690716) (lf 125355869110316)) (node (lf 10805829787) (lf 7315497029) (lf 3424537) (lf 17046683727)) (node (lf 6912598055) (lf 6376054815) (lf 3457357) (lf 6912598055))) (node (node (lf 1302673) (lf 101167217803412) (lf 139104127590605) (lf 1106006)) (node (lf 10330573015638421454868) (lf 96114251527134608588390430) (lf 1720444884832075870) (lf 139650057355316)) (node (lf 2214830105) (lf 1695943) (lf 3522857) (lf 139654889193596)) (node (lf 19864518664) (lf 59930162520133) (lf 3375461) (lf 19864518664))))) (node (node (node (node (lf 9518817198302440767492) (lf 10994736874783114616866) (lf 1603336999258325028) (lf 3539301)) (node (lf 1433759) (lf 1396149973036711958) (lf 1067481769849749676) (lf 2031623)) (node (lf 119307817394327) (lf 140200551866543) (lf 140754603065566) (lf 13893025846)) (node (lf 2214797329) (lf 1810649) (lf 3391789) (lf 2214797329))) (node (node (lf 10000343173) (lf 103915460059301) (lf 1612345298024710182) (lf 3482023)) (node (lf 1543675923) (lf 136351858475160) (lf 24696963180) (lf 125354526933016)) (node (lf 102815008792731) (lf 1613893) (lf 3326211) (lf 139650460008506)) (node (lf 3020202019) (lf 5973401625) (lf 3522875) (lf 3020202019))) (node (node (lf 1368199) (lf 12819226795) (lf 7181459499) (lf 3539325)) (node (lf 10537345173) (lf 103916399665325) (lf 136904768684216) (lf 16644276252)) (node (lf 8117288054694580748428) (lf 1477229060987322376) (lf 3326223) (lf 17046683715)) (node (lf 125906229502117) (lf 12839492372788972978204) (lf 3408201) (lf 125906229502117))) (node (node (lf 24740957921293) (lf 29140480991253) (lf 8389501005) (lf 12214255623)) (node (lf 47832447049751) (lf 35738356244511) (lf 141304224653501) (lf 100067638165556)) (node (lf 12819095707) (lf 15906513101) (lf 3490077) (lf 16912449622)) (node (lf 127005875298467) (lf 193520355475544) (lf 3490135) (lf 127005875298467)))) (node (node (node (lf 10872733828) (lf 102815948431523) (lf 128108474179749) (lf 3457383)) (node (lf 1187857) (lf 105015777091735) (lf 7449960551) (lf 17046683655)) (node (lf 119309428072601) (lf 860289795624386718) (lf 141304359002361) (lf 16644489270)) (node (lf 88521223381137) (lf 1810581) (lf 3375413) (lf 88521223381137))) (node (node (lf 11074117765) (lf 130304812884133) (lf 130857454854342) (lf 3391859)) (node (lf 10109040946669330530323) (lf 11584834533905444192282) (lf 3014764) (lf 139648178307096)) (node (lf 51129505521691) (lf 15369609413) (lf 3482023) (lf 704576)) (node (lf 3557138469) (lf 16644776088) (lf 3375425) (lf 3557138469))) (node (node (lf 1677795333) (lf 16040583343) (lf 16040943787) (lf 3441023)) (node (lf 99516339626117) (lf 139100906021037) (lf 8389615707) (lf 100067101294636)) (node (lf 2214846491) (lf 12175328519692063703106) (lf 3178773) (lf 15302516836)) (node (lf 1026915284114751620) (lf 139103053652125) (lf 3539273) (lf 1026915284114751620))) (node (node (lf 86321394720901) (lf 1387137825643986964) (lf 68726792429613) (lf 524295)) (node (lf 86871620378758) (lf 69823350956087) (lf 140754468700348) (lf 12080242740)) (node (lf 14966841503) (lf 15906611405) (lf 3211559) (lf 138553766936676)) (node (lf 1035927981531652230) (lf 193520221224992) (lf 3375457) (lf 1035927981531652230)))) (node (node (node (lf 2483101701) (lf 837765199746654370) (lf 127558718357668) (lf 3178861)) (node (lf 9731940489) (lf 104465954168982) (lf 8523735087) (lf 98966247473176)) (node (lf 7969822186296669536392) (lf 21475369022) (lf 3162371) (lf 12482797626)) (node (lf 2617548835) (lf 120960776175764) (lf 3506485) (lf 2617548835))) (node (node (lf 7231862348606289805445) (lf 8707709976289488486540) (lf 130857387475110) (lf 3187075)) (node (lf 29139004465171) (lf 11585104749883086422042) (lf 203417839222834) (lf 102265050841116)) (node (lf 10478164982626875818004) (lf 1630279) (lf 3178765) (lf 16912449600)) (node (lf 6778429477) (lf 1810525) (lf 3506497) (lf 6778429477))) (node (node (lf 1677860873) (lf 3557187619) (lf 8389501035) (lf 10200743943)) (node (lf 810733705035423876) (lf 139100905971869) (lf 8523833403) (lf 11543371820)) (node (lf 4228112407) (lf 15705161932) (lf 3277079) (lf 2031823)) (node (lf 3691307043) (lf 8523604059) (lf 3260747) (lf 3691307043))) (node (node (lf 918828891648401540) (lf 846777897163456660) (lf 139104127639781) (lf 1105999)) (node (lf 13745439023113) (lf 69823216705583) (lf 69827243663423) (lf 126455917625396)) (node (lf 2214846489) (lf 778319) (lf 3424553) (lf 139653412798566)) (node (lf 162730271342600) (lf 7181492323) (lf 3490145) (lf 162730271342600)))) (node (node (node (lf 4630618117) (lf 1351104630041640972) (lf 61029808365607) (lf 3375473)) (node (lf 14026940553) (lf 136901614297269) (lf 140203773485231) (lf 10201096216)) (node (lf 32437539397651) (lf 21475368992) (lf 3252619) (lf 125356808634426)) (node (lf 11476967587) (lf 1540279456911376406) (lf 3424567) (lf 11476967587))) (node (node (lf 319495) (lf 7449468967) (lf 16644907236) (lf 3416479)) (node (lf 29139004465157) (lf 104466222637210) (lf 136904835801273) (lf 13892812828)) (node (lf 121506572230805) (lf 126457663250566) (lf 3211535) (lf 15301640259)) (node (lf 99517413499043) (lf 8389369933) (lf 3227973) (lf 99517413499043))) (node (node (lf 79174032212100) (lf 3691405331) (lf 68726792478765) (lf 11543085063)) (node (lf 30238650343447) (lf 1135011022027194524) (lf 208915598884972) (lf 126455380754476)) (node (lf 10805829783) (lf 5167947789) (lf 3473689) (lf 17047347326)) (node (lf 6912663591) (lf 8523603999) (lf 3359063) (lf 6912663591))) (node (node (lf 1433745) (lf 103366241058964) (lf 139104127590573) (lf 15301640199)) (node (lf 10330573011789929414664) (lf 96114251522628260181950494) (lf 1720444884832075838) (lf 102266795671606)) (node (lf 35736342732817) (lf 1827023) (lf 3195179) (lf 35736342732817)) (node (lf 1400875) (lf 59930162520101) (lf 3391845) (lf 1400875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa23bfc2e3062d 0xfba3c0c3bb07aa 0x125421247838782 0x12d4142478583c2) (w 0x1e260ef84250f0f 0x8da3c5c19f001d 0x164215dc2cd0576 0x14a4293478d8c7e)) (q (w 0x134426f4527800e 0x1e4629685928f1f 0xd3c28e86330ba9 0xc1416d4793800e) (w 0x1e5e1e483568f2b 0x9aa2dcc5330b71 0x954134479984a6 0x1e7631386028f37))) (q (q (w 0x147c28e479f8b2a 0x47c29d851d800e 0x1ae09c813700d6 0x1e428d86390a7d) (w 0x18d42d94137800e 0x1e86325859a8a3f 0xc5414287a38b5e 0x192c30447a583be)) (q (w 0x1ea614f84c28f4f 0x1eae0e281bf001d 0xa843d6c3ad0989 0x1ec631f863c8f5f) (w 0x1ed618c87b38b62 0x19023dbc25504d5 0x62418c47b98f22 0x1ef60db82688f77)))) (q (q (q (w 0x12da3dfc2a30f59 0x9a2317c52b0c5e 0x6bc13447c18376 0x1f161e183e88f87) (w 0x14a603c85290a8d 0xb2413f45478b86 0x1f26069827e8f8f 0x1f2e29a862d096d)) (q (w 0x18ea3e6c0cd04f9 0x138431687cf8c96 0x18fc2ad462d896e 0x14cc2cc47d18b22) (w 0x70c0e5800e8b33 0x1f5632585ae8fa7 0xd5a3ebc45309d9 0x18d42f147d988fa))) (q (q (w 0x167a3edc64f0bc7 0x1f76327859f8c6a 0x11fc3efc3cd09e1 0x1f6623b87d88fc3) (w 0xfa23f1c17b063d 0x124c25347e587b6 0x14d42ef839c8fcf 0xe361c684188fd3)) (q (w 0x1fae30686350c9d 0xc6a3f6c64b0c91 0x1f4c13e47ef8306 0x168e29985a28fe3) (w 0x1922306c6350c19 0x1fce27f87d58faa 0x187a3fac1c704f1 0x1ec431047f78fda))))) (q (q (q (q (w 0x1fee1c884188ff3 0x17c23fec5b1063d 0xfa43ffc63d0c7e 0x200e1d684c69003) (w 0x17e42fb48058546 0xc7a403c5b70bef 0x10e426148098f66 0x20361e684ee9017)) (q (w 0xc7a407c389082d 0x16bc18b48118b72 0x14d62cd85351027 0xd3c29f86390ba5) (w 0x192c30f459b80f2 0x205e0b48128902b 0xa2440cc7a10ae5 0x20763e9827e9037))) (q (q (w 0x1e9240fc7ed0bdd 0x1f5418d482185c6 0x209621c84c09047 0xc5a413c29f0989) (w 0x19b400748298fe6 0x180631a86009057 0x19c400745898b12 0x15fe31c857e905b)) (q (w 0x16c2330c661001d 0x11fc276482f8f1a 0x20ce332800e9063 0x161a41ac689001d) (w 0x162420445878c7e 0x17fa2c4c46f044a 0x20e631088378c7e 0x162a41dc4af0812)))) (q (q (q (w 0x20f6321858b8c4e 0x16522b4c5330ad1 0x584046483f8a5e 0x9b2421c2431083) (w 0x189c321484584a6 0x89441e84de908f 0x21260ce800e907b 0x137a425c4d109c1)) (q (w 0x1ff2426c4cb08de 0x9c4295c5910a56 0x1ff616a82788b23 0xda61b5836909d5) (w 0x13aa427c30d052d 0x1ff2428c453076e 0x11fc20a47fd837e 0x21560df827e90a7))) (q (q (w 0x91c046485785aa 0x216e16882be90b3 0x130242ec0c7022d 0xeb442e485f8a1e) (w 0x182640a860890bb 0xc6a40ac7ed0c75 0x1114104486185c2 0x44a431c21f044a)) (q (w 0xc1c15e4865818e 0x21a6182829690cf 0xf34435c2d109dd 0xb0c0b0885890db) (w 0x140242cc15d057e 0xc24046486f87b6 0x143c2774871860e 0x11ec241835690e7)))))) (q (q (q (q (q (w 0x21de1e684f110eb 0x13aa298c5310acd 0xc0415e456788a6 0x21ee16382be90f3) (w 0x21f612d82e30565 0x21e22e9c5d3069d 0xc0c15f4879841a 0x21e4046887f824e)) (q (w 0x220625984e090f3 0x1db2441c2f5050d 0x9a2442c6f9036e 0x12cc20388878f3e) (w 0x12cc28048898962 0x22361f884249117 0x223e17784930f11 0x128c12782490579))) (q (q (w 0x1ee426f48918896 0x137a449c25504de 0x18e428d48958996 0x22661f88404912f) (w 0x226e24983db0a05 0x146628c85d1069d 0x163a2e8c7a10c75 0x1692324c6490c96)) (q (w 0xbbc18b47cf8f9e 0x145c31b854e913b 0x2322a7c0070182 0x186c2d4489f8142) (w 0xbfe03c82ff0a86 0x66612981990379 0x7360e6800b03a5 0x137a0e9c64b0bbd)))) (q (q (q (w 0x7e22d4c1891012 0x59409445df83be 0x12cc41448a1858a 0x22960ef81f49147) (w 0x229e20284b109bd 0xc5a2ffc5ff0c7a 0xb8c26f863d8f66 0x6dc20448a989a2)) (q (w 0x22b60ef82849157 0x8e2457c2550f85 0x1012458c2cf0426 0x190430184e30962) (w 0x164c2ca852d0a5e 0x14b628f855c89c7 0x4aa2b0c5f90ac1 0x1d411d459382ca))) (q (q (w 0xd3c29185d68477 0x6c60d881fc8a47 0x40a2ebc32f0831 0xa52459c17d00b6) (w 0x20dc2ba48b58542 0x15e4313855e916f 0x7f445dc1031173 0x22fe0c488bd80b6)) (q (w 0x17222eac5d5069d 0xd2c18e88c18a3e 0x147c2bb48c38312 0x23160fe831d0a3f) (w 0x7f22bbc6350aed 0x96c41048c78a3e 0x14be29785789043 0x1d411c48c9914a))))) (q (q (q (q (w 0x16cc2cf88ac9197 0x233e069827a919b 0x9ea468c79f04dd 0x1f4408148d3819a) (w 0x14fe29f807891ab 0x1572299c5330ac5 0x118426f455d8c6a 0x22ce1d588b28ac7)) (q (w 0x180a46bc3ab07dd 0x5f41f74603908e 0x23662308402908f 0x12ba46dc0e3050d) (w 0x237e26f88dd8ff2 0x21122bcc83f0af1 0x36c09b483f836e 0x94c13440db81be))) (q (q (w 0xc543d188da91c3 0x101218ac2e304b6 0x92c42048e38c06 0xa22420c299052e) (w 0x1f4413548e584a6 0x18fc2ff48e78206 0x229445b84048bff 0x14b418f463f87e2)) (q (w 0xa7c14b48b78202 0x23ae0db81fc91d3 0x9fa476c5110989 0x1e8c18c48ef858e) (w 0x176e2ed834e8f47 0x1344478c3c309c1 0x23d61d7839691e7 0x171247bc3a50ed1)))) (q (q (q (w 0xd141cd88f983a6 0xe7a47ec33911f7 0x18cc2df48ff81b2 0x18dc28b80068b7f) (w 0x1c40c7814c8a2f 0x240e26585009203 0x862482c3d50735 0x19b40464907889e)) (q (w 0xc2c186808c9213 0x243612987c29217 0xaf2487c0d90739 0x15e40fa491185c2) (w 0xf6c38e491384da 0x94c45649158e4e 0x24660db86dc922f 0x44a2a1c61b0a85))) (q (q (w 0x132c270491b8096 0x247e24684ac923b 0x1a9a490c49d0a11 0x84c15e4923836e) (w 0x2422493c2cd124b 0x11c14d49098e36 0x1ee41384929808a 0x24b610881a29257)) (q (w 0x1012497c20f0579 0x2844214931896a 0x169632585a48143 0x10222d3c5bb0b4d) (w 0xf4c28648438f3a 0x146e28d80069267 0x96412b81b50a39 0x1c44b8552926b))))))) (q (q (q (q (q (q (w 0x150e2a180788aa7 0x241a09fc13f0251 0x10c03048978492 0xf861bf83e080c3) (w 0x7aa251c3810945 0x11c0f641eb808e 0x7be02381ee83db 0x3ba078c04501e1)) (q (w 0xdec1c140ef808a 0xdee1bd83848707 0x143202fc04300bd 0xf40754385860a) (w 0x106020833a81d7 0x126a196c3210659 0xf4074433b86f2 0x78e01f81e281d3))) (q (q (w 0x22c224dc25b1105 0x22442c488388f6 0x22461c0889090b3 0xf9a06dc03d01b5) (w 0x148400348b1874a 0x1e29280068a43 0x1e2292c54100f1 0x151403c453d8a7a)) (q (w 0x15062a5809480f3 0x2ba04ac5490129 0x17641a740af8a9a 0xd962ee8364869f) (w 0x12da224c6150891 0x192c22444b78c62 0x151631385ca8893 0x18922a4c6270c1d)))) (q (q (q (w 0x189c04a454b8c4e 0xd963138364812b 0x179a2a6c5f90b99 0x17e42a045cb8bf2) (w 0x172631a85c88a83 0x163225bc635096d 0x16ec2be458d8b76 0x2be2dd80ae8afb)) (q (w 0x14e229ec6370a79 0x18e428d45398c72 0x16ee31c85d28a37 0x15522e0c6330b81) (w 0x18cc2b845558c66 0x148630d85208ae3 0x1e2003c5ed000d 0x17b41a740798bda))) (q (q (w 0x15962d68564869f 0x16aa2c2c5ad0b09 0xc8c02045ab8b5a 0x19e4007404186ea) (w 0xcfe1be833e8647 0x3a19ec37d0679 0x1a4400745ad8cee 0x174e340800e8b9b)) (q (w 0x3a2ecc65d001d 0x19f400745dd8d0a 0x17b6334800e8bcf 0x3a2fcc659001d) (w 0x20c42c460f8d1a 0x186e26888928c2b 0x22fa312c2cd10f1 0x84c1ab46278756))))) (q (q (q (q (w 0xc8c04646318e5a 0xa12319c20d041e 0x94c143463584a6 0x18e60db86c28c6f) (w 0xb02325c3050579 0x1472160c1270606 0xda32cc25704b2 0x1142114c22b0452)) (q (w 0x1c4119422b893a 0x594078465d859a 0x216624e842e8cfb 0x7f243cc1db0509) (w 0x14b408148938366 0xdd42a38040917f 0x241e0ef82888a8f 0x12bc49bc5770c45))) (q (q (w 0x24ee2e5839e9273 0x142a06dc1d701b5 0x36a49ec2e107a6 0xeac1a440db83b6) (w 0x160c103493f80b6 0x23041a54941800e 0x230e02d88c29287 0x25162d8878d0f85)) (q (w 0x13fa4a3c059026d 0x76c24b82850fba 0x252e2be85ce9293 0x8924a6c50f0e71) (w 0x16c0fe494f80ce 0x1540c3810292a3 0xf5c1ef859a92a7 0x255e0ea81f892ab)))) (q (q (q (w 0x13fa4acc5c90c45 0xcdc1a2495b8926 0x1234209842f064e 0x152c25784ad08a6) (w 0x10e4429495d8a8a 0xc5c3ea895a90a7 0x258626b82e912bf 0x258e229848d094d)) (q (w 0xe6a4b2c4651075 0x259e27e87db8fb6 0x10bc21a824d0945 0x25a643787088947) (w 0x256a4b5c29f04f1 0xa7c263496d89ae 0x25c621c841492df 0x25ce3b081b30db5))) (q (q (w 0x18a24bac4d710dd 0x20e425349778bee 0x25e60e985589073 0x3ba4bdc70706ad) (w 0x25f614a829902d6 0xa6405880d901fd 0x7ec0d281d504fa 0x6cc202497f83fa)) (q (w 0x260e37883569303 0x261626b82e910dd 0x261e23e84771305 0x26262be853312fd) (w 0x149245dc8bb11d5 0x16424c5c2f105e6 0x1234217498d835e 0x26464178318931f)))))) (q (q (q (q (q (w 0x25424c9c52b0f6d 0x6bc48c4995835e 0x1edc17489909233 0x265e21b87529323) (w 0x14da4ccc72d06ad 0x88403482030a32 0x1234284499b844a 0x267e4178268933b)) (q (w 0x129a4d0c47709e1 0x75421847f78fee 0x8fc0f149a383ea 0x124422a84a6934b) (w 0x11541f98404934f 0x26ae24984fc9353 0x26b60e281bf0c1d 0x193a4bbc9770959))) (q (q (w 0x11fc27849af896e 0x26ce24684309363 0xbdc4dac49709fd 0x1542a042f789ae) (w 0x26e619287ca936f 0x26ee1bc837709f9 0xc5a2a9c55301d5 0xddc1f649bd85ca)) (q (w 0xb5416b86b0937f 0x270e1bc84ac9383 0x271601e803b0201 0x7ea4e3c2e9062d) (w 0x7d24e4c1f5002e 0x14024e5c1d5034a 0x33c41549cd89aa 0x6ae0d58404939f)))) (q (q (q (w 0xbe617d82f90a7d 0x260a17dc2e10a11 0x1d6c1ab49d188f6 0x186630c833a93a7) (w 0x7ea4e5c9cb0861 0x7f24eac1fd032e 0x6f20dcc04f0372 0x36c14341bd8ad6)) (q (w 0x75c0fa456b850a 0x13c0d849d7834e 0x27660e9839e8363 0x19820d5c3f50355) (w 0x19860e581c70386 0xaca4edc46709b9 0x37c080415382a6 0x61418f40df82ee))) (q (q (w 0x277e12d88ac93bb 0x146a4f0c49d0a19 0xc5a4f1c53f0352 0xbcc18c49e585e2) (w 0x279e4f2859b02ea 0x16ec17c89b50b35 0xa0e14181fa85f3 0x26d62ea83f50a39)) (q (w 0xaca0dec5170379 0x8fc0fa414f829e 0x9841fa862e93d3 0xb9c0a7831893d7) (w 0x27b61f98980829f 0x16a24f3c9dd13cd 0x1f744b649ef89a2 0x27c612d82f5115a))))) (q (q (q (q (w 0x96c4ba87dd11b5 0xa7c13e47dd85ea 0x27d623488de93e7 0x111409285650bb5) (w 0x2ac4fbc2b10566 0x9340f549f98566 0x27f621a842f13f7 0x212a4ffc46f1301)) (q (w 0x6940f94a018f72 0x280e14c89f303aa 0x40408180d90162 0x11844f74a05853e) (w 0x137c3dc826893df 0x282623081b7140f 0x137c3fcc7f90949 0x28361ed84fc9417))) (q (q (w 0x283e3ce864309bd 0x273a508c9ff08de 0x273e4b5827b037e 0x17ca509c54b095d) (w 0x23e41a44a158aba 0x1fe444a4a178736 0x1f9e2a587e68ff3 0x139250cc7f709f9)) (q (w 0x172c1cd4a1b9012 0x97c28d4a1d8c22 0x119431f4a1f84ba 0x37409b4a218366) (w 0x11744f64a2381c2 0x13c05c810288bb 0x278e0da89e28173 0x27b612982ef050d)))) (q (q (q (w 0x289612281a10431 0x22fa513c55d0205 0x2f42c8831f002e 0x92c1268508917f) (w 0x28ae3d984de9453 0x152c2da4a2d8636 0xc6c518c4af145f 0x28d60b8811a9467)) (q (w 0xbb451bc1790631 0x72c0e1882a9473 0x231e463831e9477 0x7540ef84350e41) (w 0x28fe28f81fa947b 0x3a520c71b0fb1 0xc7a521c1c10392 0x15142fa4a45945e))) (q (q (w 0x230e1d588c2948f 0x1312524c50f0989 0xa7c13d8a4b89d2 0x292e1c38a4a949b) (w 0x22e60fe88b90201 0x143c2844a4f80b6 0x294e0be80fc94a3 0xe7a3cbc71b0f2d)) (q (w 0xea438e497992f2 0xc7427d83ec94ab 0x152c2d985f3095a 0x16c081855f0aba) (w 0x16c5134a578312 0x14cc4594a278b66 0x13bc23d879694b3 0x290438f479789da)))))))) (q (q (q (q (q (q (q (w 0x29761c784ea94b7 0x1c7252bc3ab14ad 0x3544154a5f8672 0xbbc466889c94c3) (w 0x29962be895094c7 0xce44ec4a678c0e 0x29ae2bc895094d3 0x6bc4b8847f0da1)) (q (w 0xeb434d4a6d834a 0x287650e842294df 0xfb2538c54b0959 0x1824211497792ee) (w 0x29ce20e843a8c13 0xc7a53ac7af0d35 0x29e634d8a778312 0x12bc31585b90f5e))) (q (q (w 0x29142574a7b8e2a 0x1f5c53d4a7d8312 0x6dc05d82708faf 0xb5416c86e90d6e) (w 0xd2253fc4650da2 0x16c25681fb0842 0x10e43908a818756 0xd2421087209507)) (q (w 0x16c256895d03f6 0x2a0c26083a3150b 0x15dc2e48a7f0e3e 0x16c42d985b50f1a) (w 0x62453d87d7063e 0x1c540c48a450e2a 0x1f0c37447d794ea 0x1a6c25a87ad0546)))) (q (q (q (w 0x15f441b89511302 0x12bc31586210b32 0x296c53ac6d10366 0x1e5e3cb84ed08a6) (w 0x105252dca4109d5 0x69413e4a3b9476 0x77c06682a303ea 0x10e454187210d36)) (q (w 0x15dc2e4854b1476 0x60c18f85b30b6a 0x296c1e686b705b6 0x1c543eb86ff1482) (w 0x58c1f04a3b8f2e 0x12c06c81130a16 0x7ec144872705c2 0x77c44788ad075a))) (q (q (w 0x2c405d87210d36 0x15dc134826b14da 0x16cc3d087a70f1a 0x60c18f85af0b62) (w 0xb6437486b704a6 0x1f5c37f8a3b05aa 0x1ef251dc7970e2a 0x119453a4a4184a6)) (q (w 0x60c2954a5b8da2 0x1adc53aca4114db 0x296c16a82d90dd2 0x1f5c37f8a3b0e3e) (w 0x129a3cbc7970e2a 0xf4c28347d788ca 0xfb4403831c9477 0x14241e982e1100f))))) (q (q (q (q (w 0x18242564a5b8a0e 0x29ee0b783e08c13 0xe6a53fc5070a12 0x2262543c5ef03a6) (w 0x2ec4594a89836e 0x2a361c484129517 0x2a3e07183a70739 0x1642548c3a50e39)) (q (w 0x1ba435b81b70306 0x2a4e05880cd018e 0x245444d83390fb5 0x223a3edc7270e3a) (w 0x195432885a30a92 0xbbc258895b111f 0x22b4259895a952b 0x184c30685a30c9e))) (q (q (w 0x124c54a81df084a 0x1c541778721152b 0x2a5e3cb850f0e4e 0xbbc54cc9150a05) (w 0x20fc3744a9b8e4e 0x45435b80b1018a 0xc7434d81710306 0x2a762dc85990f76)) (q (w 0x5e40c584630b35 0x17ec31583ed095e 0x135414380d9153a 0x1c5c38c84b309ea) (w 0x124424b82ef0cd6 0x17040208348953b 0xbe454fc5d500b2 0x173c31584af08c6)))) (q (q (q (w 0x2a86062827a85f3 0xbe4551c5b91139 0x140443783df07ae 0x19ac38b8719153a) (w 0x166a17cc49105de 0x5e40c58955139a 0x16bc257831d08c6 0xbe42d087a10a96)) (q (w 0x1c6454d84970922 0x1c9c177866b0e2e 0x2a8c32a42f98e3e 0x107421c82f9139b) (w 0x131c5488727152e 0xbe63cb850f0e2a 0x195454bc5b9062d 0x2a6654c87269537))) (q (q (w 0x25542a383290689 0x31c08d454787b6 0x100a54ec3490096 0x13542cd4aa58652) (w 0x104231886f154f 0x17242a58a9d095e 0x170418b85b30b6a 0x62c34d86b70a4a)) (q (w 0x5c40bc81890306 0x125c33587170e32 0x2a6c54c84930922 0x143c38a87271522) (w 0x2a7c2a34aa98f2e 0x118c1d883db07be 0x17dc25783ef07da 0x16d42db85c90a96)))))) (q (q (q (q (q (w 0x1244554831d0b66 0x2a6c54c8493092e 0x1c9c33587170e32 0x1c543cb850f1522) (w 0x10e43ed87209533 0x131c5488a990e3e 0x194254cc7970a1e 0x62c4bb4a9f94e2)) (q (w 0x12c452f860892ef 0x24542498a9f09fa 0x297e3cb850f0e4e 0x115422481ab0409) (w 0x151c2bf83f308ba 0x62c18f42058a7e 0x20dc2e482050893 0x18ac31086230b72))) (q (q (w 0x13e427d84ad0c3e 0xbcc33587170e32 0x118c552420585e2 0x12c426984d50b36) (w 0x1adc54e8041141a 0x5c40c481830d36 0x17242fb85c107da 0x188c314898b106e)) (q (w 0x12b454f89770c42 0xbcc33587170e32 0x2b4074445585e2 0x462056c62f073a) (w 0x78c06c81fb0096 0x10405683f5073a 0x60c34d86b7153a 0x17dc1f681710312)))) (q (q (q (w 0x18a40e9857d0b92 0xbcc30f862b0c46 0x81422a84f705e2 0x1c8421c871f05f2) (w 0x170454884c714be 0x1c644c585710aaa 0x143c393866b1532 0x462056c7150f2e)) (q (w 0x5c41ce869b01b2 0xfb4020804b00b6 0x15342fb83450696 0x7d42b9857b03a6) (w 0xfd41fe83ff03c6 0x19621ffc5710b82 0x6dc20382690656 0x1adc16c89cf0dd2))) (q (q (w 0x1bfc33587170306 0x1c8421c871f05f2 0x115638a84c714be 0xfb427bc8110bf5) (w 0x1b441ff845509f3 0x20dc05684af08ca 0xbe410282f10f1a 0x297c39084390e3e)) (q (w 0x1c644c58a91098e 0x143c393866b1532 0x13c2056c7150f2e 0x1adc36882f985b2) (w 0x60c1db845308ca 0x18841f683e7095e 0x1c7c10280ad0be2 0x2a6452f87210872))))) (q (q (q (q (w 0x1c9c38a8a91098e 0x12ba056c7970a1e 0x152c0fe834b0802 0x17cc2fa857d0b92) (w 0x62c02c83ed0bf6 0x10e438f8205015a 0x2a443938a5f0e42 0x1e5c2878715098e)) (q (w 0x291425640ad9532 0x108c3d385c4840b 0x143c48a43ff868a 0x6dc38f44558f2e) (w 0x134c55344fb8dd2 0x13e40c48a6e8a8f 0x2b4548871508aa 0xc7451784aa815b))) (q (q (w 0x155616b827a88ab 0x14f629e853700d1 0xf9a2bdc1af03f9 0x13542cd84af06c2) (w 0x5e40c584970922 0x193c18e850310de 0x17062d985f30c46 0x17c64ad84b10845)) (q (w 0x1234317ca9f0a05 0x1ba431a81d50866 0x1c84547869b0546 0x17043ed859f0bc6) (w 0x19ac38b871905de 0x24541d2866d067a 0x13e22f1c7270e3a 0xa8434d87db8312)))) (q (q (q (w 0x24541d285e30dfe 0x143c05684bb0e3a 0xa6a056c7150f2e 0x72441545e383ce) (w 0x1f9c32847978382 0x20ae0b888608fcf 0x286a430c3270805 0x29844f949158786)) (q (w 0x25de0d281b70dd2 0x2a0a52fc9710e3d 0x152c2d985c90aee 0x54417f4a618b6a) (w 0x29be18f83170316 0x364541c1710231 0xa6254cc3a107da 0x25e40804a9d8542))) (q (q (w 0x16c19c83a50312 0x2a7e25984dc92f3 0x158a552c3b709c1 0x26c4854aa78996) (w 0x36442e8297022a 0x14442e281d3073e 0x1c6c3368339068a 0xe5c19382a11522)) (q (w 0x1c941e186b7018e 0x2a0a42ec3b7015a 0xd241f780d90096 0x74c2e485f7073e) (w 0x2a0e31d86410c8a 0x1c9442e8aa989c2 0xce41508a91015a 0x29bc460834490bb))))))) (q (q (q (q (q (q (w 0x182420c8495064e 0x11a438f86d10f2e 0x19ac38c845308c2 0x2a4414080ad0e4a) (w 0x13923cbc3390e2a 0x23c4854a6f9506 0x123424a850d0a52 0x23f41ff83d307ba)) (q (w 0x1adc0638397064e 0xedc1df83c30bb6 0x1c5c38c879714de 0x1c9438d866d0cd6) (w 0x1c9c1508a91015a 0xb4c4e743ff8672 0xf0c37486b70f2f 0x27fc27281b70da2))) (q (q (w 0x188441b87b1080a 0x133426783fe939f 0x1c9442e84b10996 0x12ba1ffc71d015a) (w 0x1c9423084b1139e 0x237c392485d815a 0x118442e89cf815a 0xffc39084390e3e)) (q (w 0xa8426380ad0e4a 0x217619c834887ff 0x29be19c84950c11 0x12b21ffc3ad07fd) (w 0x16442e8a8392b2 0x205640a88949557 0x16c4259878d04d1 0x6dc18f85a9155b)))) (q (q (q (w 0x1c94230896f0dd2 0x2a12557c189015a 0x118446f4a858a96 0x141412783109563) (w 0x2ad60be87c49567 0x2ade18c852d0201 0xb8406c87150312 0x16c54882950532)) (q (w 0x240a55cc3ff0d36 0x20042704abb8fda 0x2af62298a1a9003 0x16d42bb85c91509) (w 0x2abc38f831f0b66 0x62425d84bd1522 0xffc34d8ab90e2a 0x2ae62fb83ec955f))) (q (q (w 0x24d6138893504d5 0x2afe24b84910b35 0xc7a560c1a514bd 0x2a4438a8189144e) (w 0x137a561c3ff0d36 0x1c92562c457099a 0x1c52563c0ad09ca 0x19142fb83ef0312)) (q (w 0x1c941df8467158e 0xffc34d8a91015a 0x20260c48808958f 0x1a6c0c48a9107dd) (w 0x1a6c0c484f707fe 0xffc53c4ac987fe 0x62454883ec94f3 0x16dc2fb83ff0d36))))) (q (q (q (q (w 0x12542564acb94f2 0x25dc2298a5e959b 0x79c0fa84af034a 0x25de0ea8acd0e42) (w 0x6c37481af00d9 0x1544db81f3140a 0x2b2c1ee89770b36 0x152c56285190a6e)) (q (w 0x16dc3d8855d0aee 0x29e42d885b30b6a 0x2a4433587170e32 0x62455781d50e3a) (w 0x2b0c1e183ff0d36 0x1c945648ac70772 0x7d21ffc715015a 0x22245074537836e))) (q (q (w 0xc42444c1b70812 0x17524bbc24b02c2 0x237427249b788b6 0x297e1f88a1091bb) (w 0x1c7c53cc461095d 0xc7c2da8a610a96 0x29860c480ad0e4a 0xffc26187ad0d36)) (q (w 0x2a1438f4a918e2a 0x16c1d588eb14c2 0x16cc2e485770b6a 0xa8434d8189063e) (w 0x9a2542c7151522 0x2abe41b8a919262 0x6dc47585750f1a 0x2d41354ac388c2)))) (q (q (q (w 0x149428d8ac78cb2 0x2f432c4ac98a7e 0x9c2565c27104d2 0x2ec0bd88d591aa) (w 0xffc14f87ac959f 0x289a568ca850dd2 0x27cc3f1817b0162 0x1c543cb81c70d6e)) (q (w 0x11a423086d10e3e 0x13141d180ad0e4a 0x2a1437483ff053e 0x23721ffcad10d36) (w 0x12c420147978786 0x2b4453e869a8807 0x166a1ffc71507fe 0xf9a513c3dd07aa))) (q (q (w 0x1645138a85950e 0x2a1e19c8349092a 0x2a52568c7b10bc1 0x20442e74a9585de) (w 0xc9c47e834507c6 0xf0c35b80c7072e 0x2b439283ad074a 0x2b4e1db87150672)) (q (w 0x1824308854d150d 0xe9419c84b1084e 0x237423384571552 0xe9433587170e32) (w 0x1bfc0ef833915a6 0xeb4056872507fe 0x2aa621c84c6950f 0x20dc4304ad3875a)))))) (q (q (q (q (q (w 0x12c41db8621072e 0x273c54988dd095e 0x2b439284610e2a 0x1c8456983ad0e3e) (w 0x62c2cd4861950e 0xc5c18f8a3905d6 0x1a6c430871c939f 0x2a1e230840890c3)) (q (w 0x137a549c0ad0e4a 0x2b439284b107fa 0x101426d87ca87fb 0x2a4c056872507fa) (w 0xff423084e287fb 0x16543c8879d0c82 0x1c940db8a410b1e 0xffc37f8253015a))) (q (q (w 0x9a4464859487fb 0xffc37f84e384a6 0x2092464c2a30dd2 0x16e44e74a93875a) (w 0x18ac1dc83bf099a 0x2b4e25788dd11be 0x3640b880b11235 0xa2418f826b03f6)) (q (w 0x1e842dc85990afa 0x246e129863b0c8e 0x154429f817f0181 0x1c6405385210a36) (w 0x6a40da866b0e2e 0xbac54987211192 0xffc37f831705da 0x1ba41fe871f063e)))) (q (q (q (w 0x1a6c43087150546 0x1474072871c8183 0x14bc0fd80590a4a 0x1c64060826b0b2a) (w 0x6d40ef866b0e2e 0x1c8412988c90352 0xc5c17682eb1526 0xa8c37483fd0e3e)) (q (w 0x1bfc34d88610e2a 0x267425640c187fe 0x30414485a10a96 0x1c9c0ef831705c2) (w 0x2a4c390825314c6 0xa8c37483fd0e3e 0x1bfc430869b0e2a 0x29c4a340c187fe))) (q (q (w 0x9ac0fd82eb05da 0x1e342bb88ad0512 0x16bc2d885b30f42 0x23240da81a90182) (w 0x1c7c549872103be 0x19ac38b871907fa 0xa8c37482530e2a 0xffc37f869b10c2)) (q (w 0xff602c81fa8183 0x18d417582ed0a7e 0xffc37f866b0e32 0x16cc2bb85af0f42) (w 0x25c44b184308aa3 0x7540ef87211193 0x251e0d283ff0dfe 0xa242a880a70a35))))) (q (q (q (q (w 0x1bfc129866b0e2e 0x251c2d787a107fe 0x9ac38f81b50352 0x1e342a58a4104d2) (w 0x1bfc12985b10b6a 0x251c48d455187fe 0x190c2cc854b04d2 0xee426784e10c8e)) (q (w 0x119c22b871f0bb6 0x62c569852908c2 0xc5c18f82eb05da 0x19ac38b87190aa2) (w 0x1bfc12980ad0e4a 0x30425e84bb07fe 0x218415187150dd2 0xee42ea40c18d36))) (q (q (w 0x154627084df06c2 0xefc335c46709c9 0x1c6626784e08e2f 0xedc1cb48618772) (w 0x2b44270491b864e 0x13924a3c4cf120a 0x1ec42ba49638772 0x298e0638396933b)) (q (w 0x256c24984610fed 0x1f9e3f3895a8fef 0x1f22549c4b309bd 0x28c418b4ad185a6) (w 0x15f4141810095ab 0x12bc31582838a66 0x2b5e02d83ab0312 0x256625789590695)))) (q (q (q (w 0xa2a530ca610181 0x28f440cc1fb1032 0x19b438e833d01c6 0x30437f8a6100b6) (w 0x2b04390466d87fe 0x25e422984611172 0x1c740c48ad701c6 0x1bfc05687250cda)) (q (w 0x2954060805b07fe 0x207c1f440ad8182 0x14cc32a40c18a02 0xffe0c4886f0202) (w 0x109a336c4611435 0x168c2a48289096a 0xce41cf85e90bca 0x1c7607183a90b47))) (q (q (w 0x1c524bcc1a5082d 0x74c1d040ad815a 0x76c0eb81368743 0x12bc2a5855e826f) (w 0x16ea51ec1870202 0x225252ac3b9077e 0x117c26f46038c06 0x12442554a61899a)) (q (w 0x2b5e05687229583 0xcb2201c40309bd 0x12d42034ad98032 0x2dc135440784d2) (w 0x15c62b8852495b7 0x2b7608d815f022d 0x22c256fc17f063d 0xf144db4ae187aa))))))))) (q (q (q (q (q (q (q (q (w 0x220428e84df077a 0x2dc05f84b304ae 0x1c624dbc27104d2 0x1c662ea83bd877a) (w 0x137a1f9c3f31369 0x9b222dc4cd08b6 0x26d60db8259016a 0x1aa238ec1df0e39)) (q (w 0x9e2571c8ad11b6 0x92c0d14ae58386 0xeac0814ae7848e 0x57444f4ae980b6) (w 0x1f663ab87d882bb 0xf6c50e84b112cd 0x2ac244fc339074a 0xd400749678996))) (q (q (w 0x112c4b88413143b 0x10d4251842f03ce 0x1afc1ab4aeb8872 0x1ec454f82688d7f) (w 0x132c4784a9f8f1a 0x20061e1880091e3 0x46219fc42d067d 0x462013c115004e)) (q (w 0x79c14c411980be 0x22b42e884e0885b 0x14408145d184b6 0x5940774051817a) (w 0x2bb60c48ae882cb 0xb2c39182e90e69 0xe041bf85068e47 0x2bc6169827695df)))) (q (q (q (w 0x22621efc3df0a01 0x143c2614af388c2 0x11843018af295eb 0x1b8c28786e48c07) (w 0x243e0e9890e95ef 0x2b44c282e91045 0xb2413d4af98596 0x2bf623087f895f7)) (q (w 0x1a4a3fbc4cb0fed 0x7544464aff8306 0xb8430f82950f4e 0x124c23087f7094e) (w 0x2c0623488948fef 0x283e2308a0f15e5 0x2c0e2e4804b10b9 0x1842582c4530829))) (q (q (w 0x184625884271276 0x24ee1f787ff09c9 0x2c1e1d5817d0786 0xa62584c0d5001d) (w 0x1a92585c045008e 0x60c49d4b0d874a 0x3542fc493b8786 0x6ec4688898961f)) (q (w 0x123451d48d188ca 0x28ce0c48a329477 0x1422588c2d509d9 0x132c27e4b13860a) (w 0xa640b58294962b 0xca41958792962f 0xcae0c583ee8653 0x227a58cc7b109c9))))) (q (q (q (q (w 0x263c50c489f8926 0x6ec23288989433 0x2c7644f86f29637 0xcf258fc3db07d9) (w 0x11a43b7433d8092 0x2c8e23b84ec9643 0x20d2592c3c91305 0x227c3b24b2781a2)) (q (w 0x222623088889653 0x174258cc4691631 0x18d22e8c4d105c6 0xe9c52947a38f46) (w 0x25342774a5381c6 0x2cb600a854e9657 0x3c2597c09b00bd 0x12c51a40f195ba))) (q (q (w 0x16bc0f98a35863e 0x252c1a44b318ae6 0x6840f645df8bbe 0xb940c585249667) (w 0x173259ac317063e 0x2cde166814d00e6 0xd5a19fc047067d 0x1c6c1ab4b398eae)) (q (w 0x2cf636c83569677 0x26c230ac07d0c29 0x2c2c4204b3f85aa 0x25561bb89549083) (w 0x4da511c03d1445 0xddc5134137807e 0x2afe1bc8abe944f 0x1702194c3210651)))) (q (q (q (w 0xd4c24545c187b6 0x6cc4b24485890a 0x259602a8a3c8917 0x22b24d9c1d51365) (w 0xb842854a3d9116 0x16cc2bb89509683 0x240439b86ad0f76 0x6d40d4851c9687)) (q (w 0x2d1e0628afa968b 0xa540d182470621 0xe940604b49962e 0x3061e1818307b6) (w 0x166a5a5c05b0201 0x2254270846d0772 0x13925a6c4cb08b6 0x2aec2d74b4f877e))) (q (q (w 0x155c0754abb8f76 0x113415e40eb8a86 0x2d4610682328a87 0x9fa2f6c19f0bd9) (w 0x1540804b538396 0x70c13f4b55830e 0x11bc0d9883c96af 0x224e02d889296b3)) (q (w 0x2b425adc6590aa1 0x124c41c4b5d838e 0x2d7e2b781e29073 0x2684278847d12f5) (w 0x2d8e05f865896c3 0x9aa5b2c35307a1 0x2d9e3c687b11102 0x13ba5b4c0590691)))))) (q (q (q (q (q (w 0x143c5b5c4ed06de 0xc5c4178a4096db 0x2ec0bd859096df 0x2dce170892496e3) (w 0x1abc35389e51699 0x190434f86570d42 0x5e40c581890b66 0x2d3613885910f22)) (q (w 0x1a5a313c6270d59 0x189c5a686fd14ae 0x2d3624083568c4f 0x1a5a5bac1bf15a1) (w 0x1c740ef869d0f46 0x1c04519869896ef 0x28cc3994b7796ee 0x1d8a5bbcb770d52))) (q (q (w 0x2ddc38487610c7e 0xe2c038814d02e2 0x7042298435070e 0x197411b81a5033a) (w 0x34288887100e2 0xb845ba820f059a 0x2dde261833d098e 0x2dda43bc2cd10ed)) (q (w 0x2dde43b8b75054a 0x2de639c889f0e65 0x20dc44d8af30ee1 0xc742d785b10fda) (w 0x2bce1ed8aba9137 0x1dac354805b1585 0x226e5bc889b0dee 0x1d843b186030ed1)))) (q (q (q (w 0x4ec5a1889b0c07 0xb0c0528171027a 0x1c45ba82cd0706 0x83c32e81c1034a) (w 0xe0e3018766827b 0x226c3be889f0ee9 0xd9c05281710706 0x70419e8435027a)) (q (w 0x197411b81a5033a 0xb04180808d00e2 0xb340308b770c96 0x2dd4107800d0016) (w 0x114209ec2e110ee 0xc4c573824f0462 0x21c416181670c4a 0xb3403a807106ae))) (q (q (w 0x10da038c20f001a 0x93e2258231867a 0x21c4160c8910461 0x1c040718b4a8707) (w 0x18ac29984550d3a 0x180e1d18171094a 0x123430184550e5d 0xc141cb833d086e)) (q (w 0x5c416182c10276 0xdac1c18367014a 0x10ec12783570796 0x8cc229840d033a) (w 0xb3409e8061046e 0xb84107800d0016 0x94c46d406180e2 0xc5c34e86eb0e02))))) (q (q (q (q (w 0x187c31587a10b72 0x11e45a640a5895e 0x2b54052872e8277 0x29622982e116ea) (w 0xb0209ec4cb10dd 0xa340d1436783ce 0x14441b3843b0986 0x8b409d80a50c96)) (q (w 0x1841078877059a 0xd5c48f8450814b 0x2c42a5814d0796 0xb8418b86270b6a) (w 0x94c4a88698845b 0x15dc2d8878d04d2 0x254434b43678b66 0xc5c2d9857706ce))) (q (q (w 0x21dc5ba822d060a 0x18400680a105c2 0x29411c81c1034a 0x1861668071041e) (w 0x1184116c93912a1 0x18434e87370e62 0x29411c81a50382 0x21dc10782cd00e2)) (q (w 0x70424085d680c3 0xb34030892e814b 0x46c147867c80c3 0x90c046809d0226) (w 0x1442121c1670142 0x1302147c7af0c96 0xeb4160843b0a22 0x1dbc31f877486cf)))) (q (q (q (w 0x2a7c2d843838e22 0x18fc37b4455862e 0xe0c22a86f50dce 0xe9419c85de8707) (w 0xe0c39787010e66 0x44c1ab804b049e 0x24040c783b70796 0xa3c33e836710e2)) (q (w 0x114c09d81a5033a 0x1c412182370466 0xeb415e82c305c2 0x341668061018e) (w 0x18643b8b75041e 0x44e0e0813b0471 0x1dcc3bc84cb0fcd 0x18fc38742338ef6))) (q (q (w 0x8cc182876d0ee6 0x8ce166880d05c2 0x8de3b684610ef1 0x8da121c3cb06e1) (w 0xb3410780710226 0x44c030823300c2 0x1c4166880d041e 0x83c0898061110a)) (q (w 0x8ce5ba8071059a 0x8cc43b80610a29 0x93e2498afc8467 0x8ce1668233125d) (w 0x1c61668071125d 0x1cd2147c2cd125d 0x1be43b6870f16de 0xb34107811303ce))))))) (q (q (q (q (q (q (w 0x8cc038806116ea 0x1de2119c28f05c2 0x16c21b3c87700c2 0x1cd411b83170bfe) (w 0xb3408983670eda 0xb84038887700c2 0x8cc0d181a5051e 0x188c2564061841e)) (q (w 0x12d4300840480e3 0x1f4407e41138c82 0xa3e26588288467 0x1e443ce8641114d) (w 0x6dc37b43678b2a 0x20e444c43838ed6 0x55e0ab80fc88ab 0x34c1cb84bd04f5))) (q (q (w 0xc5c3d9884c8baf 0x17fe44f86da8bbf 0x180e0db88871511 0x1d7a313c79f0f35) (w 0xdf4217465d95de 0x1ecc44a47d18702 0x88241cc89d0fcf 0x60c48a4871835e)) (q (w 0xdfc1c0850c90ef 0x221e44384049123 0x143244dc17b0629 0xbbc142491585c2) (w 0xe143af4a9f84a6 0xe0426884cb1676 0x2b0e1aa837f06a2 0x1eae33c87ab12d5)))) (q (q (q (w 0x1f2a573c1b703f1 0xa6a577c4d704aa 0xb440944b3b83da 0x2d0e04482bd058a) (w 0xc8a5a5c1d5086d 0x14a25a6c1bf038a 0x34c3e34b778316 0xdfc1c089148f8f)) (q (w 0x2dee0d287c6922b 0x9ea5bec1c711dd 0xa7413d4b7f8596 0x2e0e0d782709703) (w 0xc8a5c2c29d04f9 0x28fa5c3cae50396 0x1ebc3514a3f83aa 0x10e45b7874e9713))) (q (q (w 0xbbc54a87530fa2 0x176a5c6c65d1717 0x10141eb852708c6 0x222c12b8259002a) (w 0x269c1348271096a 0x19d41b981b711d6 0x1e342d787ed0e76 0x16cc2bb85b1106e)) (q (w 0xf5e18b85b50a96 0x2d7a4d3c4390fa1 0x228c00a851b092e 0x23ac29b825704b2) (w 0x1e342bb826904e2 0x19d418b85b10b66 0x1d3c5c681b70e76 0x2e225afc753134e))))) (q (q (q (q (w 0x2b5c43686bf16e2 0xd443ad8b5f05d2 0x6dc5c6870706aa 0x259c3a989a70e9e) (w 0x2d7e3a989a70e9e 0x8125c4ca2f0959 0xec427040938126 0x18843f687b109fa)) (q (w 0x12b4102c4cb0c3e 0x19d41b980930b36 0x119c17982f10e76 0x24e24987f908ae) (w 0x7ec35181d51169 0x8142dc857d13ce 0x115c04984ad0c56 0x19d41b987f908ce))) (q (q (w 0xb845af84930e76 0x20c2049cb8d0e0e 0x6bc36c8205859e 0x13f647581fd0e9e) (w 0x1d3a4f3c46b10e1 0x13b4229847f1512 0x2dc429e4b8f859e 0x1b640d7821f13ce)) (q (w 0x13f402c804f171e 0x18842c6857d106e 0xbc433a83730c56 0xa8435181ff05e6) (w 0x1d6c5a18b33052a 0x22c5af841d0126 0x1c1c17082e915ae 0x6bc5b8404f971a)))) (q (q (q (w 0xb4436c86bf09fb 0x129c22984ed059e 0xa5415086a3009e 0x24c3ad8b431666) (w 0xd4417082e915ae 0x2e34383808b06aa 0x13e5af8493083a 0x228c049c945062d)) (q (w 0x16c441b8b8e9147 0x1d6c4b0831715ae 0x124c45186d9051e 0x13e32e8b5f009e) (w 0x1cb24a2c1a103d5 0xb5c550404f809e 0x2a860d288c693cf 0x1bc402d80d313e6))) (q (q (w 0x1cb43518189009e 0x74c5474b438f5e 0x1a8c547c7bb0b5e 0x19741ed82ef075a) (w 0x1d2c3968b430e0e 0x2d7e15184c49687 0xf6c1778a8f0d46 0x13c37887070cba)) (q (w 0x209c5a1874b0e5a 0x2d0e02786f11686 0x15742bb805b12fd 0x13141d1831f0b66) (w 0x1ebc351817b053e 0x2d0c35f804f0de2 0x2d0e396835106aa 0xf6c54787bf0d45)))))) (q (q (q (q (q (w 0xbbc02786f10e96 0x1cb45a187070cba 0x197623487f8809f 0x6744cb47f98926) (w 0xe043a781cf141e 0xc8a4cbc1a506fa 0xc8e019899715ca 0xf0c19385d70d7d)) (q (w 0x1ec42728403076e 0x245418b85b1106e 0xd541a888390ebe 0x1c1c201c74f08c2) (w 0x175e396804f0f56 0x97c0cc80070ad9 0x22b40fa89c904ba 0x16bc2d987a10aee))) (q (q (w 0x2a543af8915062e 0xfec4d3875303be 0x19d43d587070bae 0x1e10e872d0e76) (w 0x12ec3fe81eb086d 0xdf404583810fa2 0x66602780070eb6 0x7ae59f813f16f9)) (q (w 0x1d3c446860d00e1 0x124c56b887b03d6 0x6643a981df13e2 0x22c04487070626) (w 0x1c3ad850f0ebe 0x13c2003c7ab009e 0xa5418882c3027e 0xcc0e7819f033a)))) (q (q (q (w 0x22414f896b04f6 0xd541a884870116 0x12bc551862a80e3 0x1d3c23280710e0e) (w 0x1d7c00386d90e5a 0x1c1a038c04f0a1e 0x143c3af872d152a 0x1c44d38753009e)) (q (w 0xa7c5c3896a8117 0x9ea038c0710116 0xa7c4b58ac30646 0x1d7c48a8ad48117) (w 0x1d6c36c84690ff2 0x4fe396800700e2 0x4fc3a989a70805 0x1c43ad808b0e0e))) (q (q (w 0x1e396804f000e 0x1cec33a837315a5 0x2b0c4fa40718e5a 0x1d3c23280710e0e) (w 0x2be43a5408b934e 0x143c35f875f0306 0xd44045875b05ae 0x1c396804f06aa)) (q (w 0x3345a689f28117 0x191c2dc87e30d46 0x1c426884df0e0e 0x1afc3ad871b08c2) (w 0x1b6416982d5058e 0xd444d3874f0116 0x1c6003872d06aa 0xb1c3838a210db1))))) (q (q (q (q (w 0x22e1bf8381070a 0x22c38d84d111bd 0x1c230824f0ebe 0x1a8a045c0710ea6) (w 0x16e44f987e3019a 0x23cc2e886470e0e 0xb4c0e386bf0786 0x1c396835506a2)) (q (w 0x22c3a780710ea6 0x4fc4fa86d8827f 0x1fc209fc71b09a2 0xf0c27241998546) (w 0x6620f5c5b10f62 0x1f8c3518199819a 0x1afc36c846903d6 0x1d3c09f82c9058e))) (q (q (w 0x19e41aa83510116 0x25b2045c0070e5a 0x60c09fc2e91046 0xb2c35f875f0e36) (w 0x22c3ad82d70a1e 0x1cb400380710ea6 0x1e027835506a2 0x1d7c038c4930959)) (q (w 0xc7c2da854b0a1e 0xd441aa86bf0306 0x1a8a045c04f0e5a 0x1c1c0ea82e1116a) (w 0x290429b83d716e2 0x1d4c4d3874f036e 0x16cc3c685770116 0x1d7c0c1831f0b62)))) (q (q (q (w 0x1bc4027850f0e5a 0xd441aa86bf000e 0x26dc08982688117 0xdcc0db846106ce) (w 0x22c3ad873b0cea 0x1bc41a883550d7e 0xb841474113800e 0xa843af82950926)) (q (w 0x75456b8707070a 0x1e440fa879b11c2 0x1d4c1bf83810aee 0x1a8c089874f134e) (w 0x1afc045875b16e2 0x1c378835106aa 0x7ae0c1831e8227 0xd5435f81130b66))) (q (q (w 0x2d142ea411386a2 0x1ec45b383bd016e 0x286c2d8845708ce 0x44c1e18183063e) (w 0x1d6c39d867506e6 0xd441aa86bf0116 0x22e39680070de2 0x74c089c3a50739)) (q (w 0x269c44f8752849f 0x13cc288804e84bb 0x93c598425f89b2 0x18cc0ea80d90186) (w 0xaf414a8297144a 0xb841748ad705a2 0xf6c3a781b707ae 0x97c3ad872d04ba)))))))) (q (q (q (q (q (q (q (w 0x19e4044808106aa 0xa8404580070de2 0x55405489f68103 0xacc48287b71532) (w 0x16940e9878d0bee 0xc5c2d785b10b6e 0x22c096873b06e6 0x119c00386f104aa)) (q (w 0x22458185b28113 0x237c44882e1062e 0x269c3a983a50672 0x2b0c12a8a090e9e) (w 0xe143ad872d0e36 0xe04040875f0a1e 0x1c378804f06fe 0x212a040c3ad0542))) (q (q (w 0x1c6c044ca770f66 0x143c1c2875b0e5a 0x22e027837f0702 0x1cb40c484f707d1) (w 0x22c3af83db074e 0x1cb2045c0810d46 0x20435183a70fb6 0x2b2a127c74b07b6)) (q (w 0x2d42ea878d168a 0x29dc4c984570b62 0xee41df81890b52 0x1d6c396871b1586) (w 0x93c3af850f070a 0x1d2c04086a30116 0x19d41b9837f0702 0x1c378804f0e76)))) (q (q (q (w 0x22e29a89168103 0x1bc40278511122a 0x13640408707000e 0x2b4c396424f8e5a) (w 0x1d4c4d3874f08c2 0x1cec33a8373049e 0x1d7a127c0810e0e 0x1d6c287872d1716)) (q (w 0x1bc40408707049e 0x2032003c04f000e 0x3145c0404f85ae 0x78e2b881e28103) (w 0x4a2127cb6304e1 0x1664520425d825a 0xa3e5a5853684bf 0x1392191c46909bd))) (q (q (w 0xc8a1a8c467078a 0x81c15b435589a2 0x1e003875686e7 0xd121bec5270b85) (w 0xb5c040437f8672 0xe0616784f08103 0x1afa1ebcb890639 0x274a201c3cd0792)) (q (w 0x100c2b6c6c90796 0x1b1c1e687788807 0x17464cf831e8ae3 0x175e38883cd0d69) (w 0x2092306c4771679 0x11c21a46338a22 0x19e61e48b388ceb 0xe5a1abc00706ad))))) (q (q (q (q (w 0x1afe06886a38662 0x2321bec37d0081 0x1c312408d800e 0x1b6600388408c4b) (w 0x282378c0071215 0x1c0ae40a1800e 0x186003806082bb 0x21d209dc0070275)) (q (w 0xcbc1ab4007800e 0x1c6e1db83ea8e0f 0x2032396c3d307d9 0xf241ab473b85b2) (w 0xe4e1c984128e97 0x7ea11ac2110469 0xf244cc474f926e 0x1d5e23e89988ea7))) (q (q (w 0xd2a3adc19d101d 0x28a40f6475f864e 0x1f460d284188f57 0x1ff629980d90201) (w 0x20e624084791671 0x1d92420c1e712f9 0xd9c13448758752 0x1afe1e586be90f7)) (q (w 0x1844938b39106a 0xf2423e84ea9123 0x242e2418356916b 0x105a48ac49d06ad) (w 0x11f41ab49978e0e 0x1c278499f88ee 0x26de182829a934f 0x13c24e9c49d086d)))) (q (q (q (w 0x24941ab8483079e 0xb444e38ad693e3 0x2a3e1748ad69453 0x46a097c12f0565) (w 0x3b40464a99831e 0x1bc414a829703d2 0x1fc0c84aa39616 0x2b963d7869c9587)) (q (w 0x298a581c1e70869 0x10e421a4a63879a 0x7d44d984ac9663 0x13b24d9c52f0a96) (w 0x84c1154b3f859e 0x2d2e054854e9687 0xc5a5a6c18f0119 0x72420c4b6385d6))) (q (q (w 0x238c26f4b878666 0x78e01f81e29713 0x27e217cc3cd05f1 0x7142e6415382a6) (w 0x63c36c49f9837e 0xc0414d410f821e 0x21fc0464b8b83d2 0x20bc4e34b8b9716)) (q (w 0x2e3e0d78b8d8f36 0x10b6061842d1069 0x284423784b510f5 0xa5408585e29423) (w 0x1b8424688a305c2 0x228e0f38061086e 0x1bc5c8c3870299 0x1be344810f1716)))))) (q (q (q (q (q (w 0xdc22980631079 0x28425c5c3330832 0xbc5c84a11835e 0x6bc508876d1716) (w 0x1b840398b909423 0x1bc08381091422 0x1be26588a3106a 0xba4508ca9b1309)) (q (w 0xcf40378ad71717 0x144c406406f8eca 0x1dec03787791723 0x10b2037c6f90e6a) (w 0x1be037810d020a 0xf6c082c18309f1 0x13e63ea8984885b 0x4143634b938fde))) (q (q (w 0xf6c39a83a300de 0x2c02037c77b0eca 0x196413487910c82 0xc7c179818b0a4a) (w 0x2e560d789e5062e 0x1f0c5adca6116b5 0x2e542d8878d0f62 0x1b8441a84cb0022)) (q (w 0xb4416688a30ef2 0x4634387430eaa 0x2a41dc83bf13ed 0x1de43db884b112a) (w 0x1ec4514814f0566 0x19342dc85990b4e 0x95417489850caa 0xcf40088ad709ae)))) (q (q (q (w 0x1be43a18755025a 0x10b436340118eca 0x1dec3b2806f0022 0x532008c3a30e6a) (w 0x19340b887b1154a 0x1be265813d0632 0x101a061c0c30c1d 0xeb4008442d906e)) (q (w 0x70c0e588348023 0x2136426876d1147 0x1b844c2864d0f62 0x9f43b282d315ae) (w 0x1dec14e88cf168e 0x2043bc80c50e6a 0x20d2552c011075a 0xa402f4b978192))) (q (q (w 0x2e6603e81610222 0xb2c56b88231309 0x243c14b47238e46 0x3043e282e10bde) (w 0xf6c39187790996 0xe8c066827b0eca 0x1b1c0c1877b053a 0x441d68735154a)) (q (w 0x30628984ee8023 0x26c2127c24f04d1 0x2d141274513859e 0x5cc0bf85248f8b) (w 0x41e083810e9047 0xfb2087c0a71689 0x29c2a741818302 0x26c65cc827c921f))))) (q (q (q (q (w 0x132c1ed81831001 0xaf412281ec9003 0x68415e4aa58536 0x91415e4b998536) (w 0x302180c3010526 0x3025cdc3cd05a2 0x2a925cec3cd05b2 0x84c2284aa59732)) (q (w 0x2cce1228b329733 0x1f0a5cfc2bd052a 0x16c43f6878d1116 0x1d925d0c3170b5e) (w 0xeb43634ba3875a 0x2e9e1d6877a974b 0x2e9c1d68b290ee5 0x13d421240118022))) (q (q (w 0x6345a644f58962 0x2e9e064827c969b 0x2b0e0b08ac30621 0xe7a5d4c197084d) (w 0xec5964bab814e 0x7f4138825704b2 0x218a5d6c1af0f86 0x1742f34baf8036)) (q (w 0x2325d8c62500c2 0x45c08a83010136 0x9e616582788603 0x27fa5d9c4531155) (w 0x11a427249ff87e2 0x1c8c0c186c6976b 0xf0c5b34bb78102 0x2794411831e9773)))) (q (q (q (w 0x1f1412c8ada9047 0x2a624f2c8230f8b 0x279254cc6251762 0x16e434187410ea2) (w 0x1cf44f24adb8b32 0x16642dc87490cf6 0x2eee32388f09763 0x2ef637489850de5)) (q (w 0xccc5dfc1c3001d 0x10dc24685029783 0x2ec43604bc385c2 0x1dd456d8bba9763) (w 0x2f161ed87629777 0x6bc18b882f04e1 0x1ec45ad8268978f 0x132c5ca85b10f1a))) (q (q (w 0x2ebc1384b5b835e 0x2ebe00085990b1a 0x15fc5d786471601 0x6bc18f818b0a7e) (w 0x1e342bb8bac9603 0x2d6c58085b10b66 0x1d545d082f305e2 0x2ce25adc6870e86)) (q (w 0x1ba5d6c2cd124a 0x2244170813d0faa 0x184166883500e6 0x1d941ed8b5b0dc2) (w 0x3cc1558b9b0ef2 0x1be063812d0022 0xacc0d481b51695 0x16642d382690f6e))))))) (q (q (q (q (q (q (w 0x9543b289750caa 0x1bc56b84d705d2 0x1a1c3a180f3025a 0x19c431406f8df2) (w 0x1f0c178898b04ae 0x1e342c381af1742 0xe941f640678b02 0x16dc2fb858187b6)) (q (w 0x1f563b28183063e 0x22462dc859913c9 0x1b1a5a5c8f10c8e 0x16c2037c06f0faa) (w 0x86445047d59632 0x20d401a839716ca 0xa5c14a81e903ce 0xf0c3ea831b05c2))) (q (q (w 0xb1c36386e10306 0x2edc3bc827d168e 0x1d9414e80cd04f6 0xb4c47886c69633) (w 0x19343d8884d0dc2 0x2c6456b82e912ea 0x9f413d8bb70ef2 0x1bc14e8765019a)) (q (w 0x1cd459480110ee6 0x21362fd83ec80df 0x60c5cf82d10d81 0x16e418b831f05c2) (w 0x124c05684ad0c56 0x2c66150876312c2 0xf34531840b09e1 0x2d1e44f86c49653)))) (q (q (q (w 0x2132594c2d11651 0x227c362818315b6 0x213659483db074a 0x2c644268b8b0159) (w 0x213615088030876 0x1fb43c6888b04d1 0x2b6e18c85af0b62 0x1aca58cc2cf0d99)) (q (w 0x2c7437b4b5b8fde 0x1b6a426c84d163b 0x298c1938a990916 0x262c56d4a99818e) (w 0x118c3c68955049e 0x12bc2d88059092e 0xc7c46389a9095a 0x2ec40c186070c56))) (q (q (w 0x1d840db8a990d82 0x2c2c3a4867b0e7a 0x150c1ab424f8542 0xc041b582c10522) (w 0xf34531887f09e2 0xc061508b0b018e 0x17042468577051d 0xa3e1d283db0c5e)) (q (w 0x412180c2d10601 0x15ca24bc6c3074a 0x75406c85370fd2 0xa3c1708295052e) (w 0x196c35e86bb074a 0x75429b428f87b6 0x16cc1708577052a 0xa3c0c1831f15b6))))) (q (q (q (q (w 0xf6c19e8497036e 0xc041508aa9049e 0x44426801100de 0x6dc5c6424f80de) (w 0xba45088761051f 0x2134554824f015a 0x93e008806f0542 0x13c41e48b991305)) (q (w 0x114c23286cd059e 0x152c25684af091a 0x1acc0c183ed0bea 0xe9455486f50602) (w 0x1b3224bc2a10de6 0x114c23286b305f2 0x152c1f684af0306 0x2ef432986510bee))) (q (q (w 0x1bd41ed83a5092e 0x2134554824f0de6 0x93e008806f0542 0x19fc39f8b4b0d85) (w 0x144224bc76f0e9a 0x93e03787af049e 0x26aa2e0cb790e5d 0x93c2e047e9935e)) (q (w 0xb0c1818128909b 0xf244cc8631124a 0x4ce09983ec8607 0x16342fb822507ce) (w 0x1194257862b0c52 0xc0c27849558da6 0x1ae40db8955059e 0x120c23d89988607)))) (q (q (q (w 0x1ae418189551307 0x1cc40db83db0602 0x1cbc15083a51552 0x1b4c4c182f88607) (w 0x1cc453183270916 0x74c2f783ec92ab 0x17408d839d02e2 0x79c416808d0196)) (q (w 0xa5406c80ed03d2 0xa841d28671052e 0x1761ed897505c2 0x9bc1f3813107d9) (w 0x195432985990bee 0x9544aa86b900ba 0x6dc1d283030e2a 0xf6c4268aa90e62))) (q (q (w 0x1bc15080110e5e 0x1eba02ec24f0dd6 0x176037805d0a22 0x2b0c03f805f0235) (w 0x67458b82950622 0x9f41cb8035001e 0x2c2c0668a4d16fe 0x174127c0810542)) (q (w 0xe6a02ec06f0022 0x1442181c339074a 0xa8400884c500ba 0x12c4443405d80de) (w 0x17fc36f406f8966 0x21364de89e28bff 0x1dea210c4210959 0x23e41a2488780ba)))))) (q (q (q (q (q (w 0x298c19388f9873e 0x4524aac339074a 0xa5c14c8b2912ee 0x200c4aa843b01b2) (w 0x144406387770542 0x221c00887690f5e 0x110c513495580ba 0x12bc56683ed0f06)) (q (w 0x152c2fb8b69095a 0x16cc2da85b70b92 0xce41d28183063e 0x26ae4f48a2692ef) (w 0x1a3c4bbc9770ed1 0x1ce436587770e8e 0x2eca4aac95500ba 0x1b942ca82f90f3a))) (q (q (w 0xc9c393848b0f36 0x6dc4768a630602 0xc061508aa90ee2 0x26a43c087830ba9) (w 0x1e3441b85f70f8a 0x60c18f85b10b6e 0x6dc1d283010d96 0x255455487710ed2)) (q (w 0x4437e88870542 0x1ce43ae87470d1e 0x295429f430180ba 0x1dec12788ec8f07) (w 0x1740088301053a 0xbbc17486fe8023 0x1e843f68a3c80bb 0x10bc0ce89fa849f)))) (q (q (q (w 0x5841894301886a 0x1bfe3e186d282c3 0x2e42018c0310669 0x13e4514488785ae) (w 0x3045d182d115ae 0x233a27cc3ad079a 0xeb4387495585ae 0x278e0e285e6935f)) (q (w 0x1de44e6c9cd0279 0xeb44d782ef1746 0xeb439a801109f2 0xf401f828a89f3) (w 0x1ed63da891c8517 0x2dfa4d7c17916ed 0xf6c40349e98546 0xe8c0c182ef13f7))) (q (q (w 0x13e45d2870f0eca 0x151a27cc011075a 0x39c142823f0782 0x21bc445850307ce) (w 0x1fb40e987a1073a 0x1cd20c0c3db0302 0x20d227cc3ad09f2 0x1f403b4547838a)) (q (w 0x136026809480ef 0x2bea508c1df1119 0x140a514c0c50546 0x245c249859f0c9e) (w 0x124c4478502947b 0xb64366488f85de 0x2ac4a04a4d85ae 0xa2c24d82b30562))))) (q (q (q (w 0x6d43d085a51372 0x252424885af0352 0x94c04989c7171a 0x256a055c4d705de) (w 0x16842a481df09ea 0x1552248c59f0c9e 0x240a24dc0c50546 0x13d61778a970caa)) (q (w 0x1bec2aac2a311d9 0x12443f587888b3f 0x22b22d0c49312b6 0x124624885a10966) (w 0x2afa094c1670251 0x1406281850109aa 0x25c2248c4911479 0xc042d0c4a308ee))) (w 0x2e74370464f8872 0x94c17780930d8e 0x3c4c0110e1e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,16980484269),(8,17047150745),(19,7969822190145161576581),(24,125358017388685),(32,179227241136199),(38,1914047434959454213),(39,140754468380829),(40,10330573027183763333125),(46,837769594772398143),(47,9664798852),(48,102815948365981),(51,567656787386015486360217199431424816685062),(53,25942680000359466078481550488527759928556655788036),(55,554002134572900388),(56,24697102439),(59,918828892655034500),(60,14942214005766452543494),(64,1139511323186667673),(68,563000535318749209),(69,463906499908263989),(70,95668115996806),(73,292768064196722733),(74,1914047434959454216),(80,105015240040582),(82,125907840114851),(85,4685972930018952011829),(86,16711630906),(87,15975105562108967944211),(92,10330573015638689914885),(96,1144053410217820348),(97,9297888682611179692156),(109,193138595433860466504603140100),(111,10330573028283207852040),(116,10256632915856673923090),(117,1744480360882367976155257424183302),(119,10604445847),(120,65288783480748355504734344),(130,51682952618013),(131,977381735259152537),(135,119988322805680798009827334),(137,188022797295638),(140,65288783381669163635441796),(148,12819071131),(151,777463220340090712152300855325),(153,12986931217389693673485),(155,193138595433860469253046665220),(157,15906676909),(158,1720444885033214014),(159,572013781887442976),(167,96725650673923516201844767),(169,3501383072076922303766703468608220092350824471),(171,84628054283725385901482004),(174,797232802361991302),(176,1144019320927797409),(178,10403119255),(192,562204958761288801347593555722963777724422),(204,1121522213444591750),(213,195720318328867),(216,162730741014533),(220,162734499110917),(222,2028404384168011847711556643110916),(230,125356406571173),(233,3383639),(241,252563344060155608334577418256),(245,21475368989),(246,126455515504802),(247,126456052433063),(258,1153060608197222573),(276,71636086715060426458071173),(277,1148547663124029610),(278,7248052249),(280,15973802150),(281,11400484171913575448596),(282,71335294119706417977122956),(283,138555109965933),(285,71334187369106840803901597),(289,8707800064226497896588),(295,15237582618667923259447),(302,10604470301),(303,238051045859381),(316,1139513522411446436),(321,130869466883997596284821512),(325,170428463505415),(327,572012682375815221),(349,584365431650461100515561529484),(352,9372013469562350035110),(379,210015244214319),(380,139104060022941),(381,140754603065407),(383,2555776747748960717202868393869318),(384,1044962120432009381),(385,188023401332823),(394,3210026235240525332505),(401,208915598884909),(404,262473817026211139639362863110),(405,1585317652275404817),(406,1459221259950268420),(413,13503584176538450182190),(414,199),(415,15637995687),(423,14942340130748496445506),(424,208915598516253),(426,208915598368813),(427,1917132),(434,15680218901995577704460),(435,1391681011582804004),(436,140754468577477),(441,52178243294709244506054344116218904602),(445,1712272),(446,252565762539074205341745987588),(447,1477237308532645956),(448,1139540462862295213),(449,1035953270701211685),(450,1148548761762881719),(454,129757741818020),(457,1062977070777999577),(464,15237433991633413128214),(478,208915598630941),(491,60477502111776),(495,1720444884831682591),(496,1826974),(505,2048768509300306193827614299308036),(510,19864535057),(511,2576168103632925834387105922596872),(513,128657692524572),(515,13135468944696331903012),(528,202317052305447),(534,15385971721688897200164),(548,21475368977),(554,572016533216993316),(557,208915598762085),(558,195720251220013),(578,138554371768492),(581,6778552365),(584,572013781686083637),(587,76170739053650617131606069),(589,1139547607070384281),(593,1144042963783704774),(603,231455385731122),(625,56628540252196),(634,572025878461554743),(635,23689961504),(636,139652540604543),(637,1026922981701926949),(638,292763115857354777),(640,7748194933777477551852326106562566),(649,1139536614571597997),(651,14351864145614343290884),(652,14352044320389790793794),(653,14499438098204019703812),(654,14647012050793696116740),(655,2629929),(656,14794586003383372529668),(657,14794766178158820032578),(658,14610172612439680614406),(659,15089733908562725355524),(660,15089787958356128956422),(661,20737171488),(662,2629913),(663,3481897),(664,3514653),(665,3547417),(666,20871389246),(667,162734499340326),(668,3219725),(670,1582216129874555527191914881269764),(671,14462598659850004201478),(672,1932061833468936200),(673,1067482317055295675),(674,3481929),(675,1116992225001382050),(676,3481959),(677,3481969),(678,3514697),(679,163418362088262686699541282820),(680,119697676230361338299924546),(681,1744450650320982405170890815881220),(682,9372081033454244241561),(686,3449113),(688,3514649),(689,208915598884965),(690,3350811),(691,140754468700269),(692,3547421),(693,6287740115727710018378522503020548),(694,1135035763789889564),(696,136354273919004),(699,3449129),(700,2531625),(701,162731278049288),(702,3547433),(703,3219755),(704,193522570027040),(706,3350827),(707,3416365),(708,4612140919376167862284),(709,3481901),(710,3547437),(712,292763115253399572),(713,12483518615),(716,3547445),(717,2150158270771006118235229424582662),(719,76776087826057166947582004),(720,628950013702587315773924491428),(721,3800425643783823343638),(722,3383611),(723,3547451),(724,563017030878896153),(725,3350847),(726,10872717391),(732,3547457),(733,14499618272979467206722),(735,3252549),(736,17047535680),(740,3449161),(741,3514711),(742,139648849444990),(744,292763116192956448),(745,125355198283876),(746,14610298737421724516418),(747,995395581528948764),(748,89070911914012),(749,15053020595190753755202),(750,126454709911654),(751,4686036000205347209261),(753,1040435979809480854),(755,10872717398),(758,819749151499649078),(760,115465624213971494951764030),(763,3514721),(764,89070643478552),(767,126455380959276),(768,3449189),(769,486445391383273522),(772,60480052543558),(774,9335119980316492922924),(775,138549337817212),(776,37178269378793631952191510),(778,103366643687583),(780,14462814868371346866222),(781,4612172439626294001684),(786,6899906537417474179206),(787,196266785415204),(790,563017030208028722),(791,69826371108926),(792,918837139932012608),(793,9372081033455251267800),(794,1396149973036736550),(795,1396149973036736534),(796,1026906480504512540),(798,25569009726),(799,486445391383289892),(804,3137845),(805,1148521271623344298),(807,76776124719553565804773558),(812,14647012061241271173124),(814,69827377872941),(816,125906229436460),(821,208915598639181),(822,563005484933062688),(826,127558852591751),(828,139104865829085),(830,12215083159),(849,990910679035838597),(863,118761014403205),(876,828762947555868816),(888,1148522920622030982),(895,1387203247525503026),(899,15705350341),(907,25502392397),(908,980563363679048010365646946333),(909,193528878317600),(910,56630687752217),(913,626472620252903007327380578336),(918,193529012486176),(925,140754468315293),(933,16980459741),(935,24763482120),(937,139103926198336),(939,1139541013557977152),(941,1044961022195327139),(943,180333128122376),(959,175926223003703),(960,12986917703841965408285),(961,2535563671855190598990178214346758),(962,1612345298024587311),(963,1396170314471628838),(964,628950013665337986070331432988),(965,94019318235268),(966,3416373),(967,208915598770235),(968,3449141),(969,2150158270771006118228631549427716),(970,77076068507949713904205980),(971,8389492765),(972,169328482099220),(973,169328750534692),(974,3481957),(975,2924853),(976,3383607),(977,2398355982999265525792),(978,3800322047248498573344),(979,3383655),(980,1153058409375260853),(981,1153061707775795362),(982,140754199969945),(983,140754199961753),(984,3416445),(985,3121473),(986,4686035995257544884256),(987,169328750534676),(988,3121461),(989,175926223028249),(990,169331569106994),(991,140754199945369),(992,1387164214124494893),(993,169328347856941),(994,14648101939498054819846),(995,102816485245085),(996,103366241058973),(997,227057339220018),(998,101167217803417),(999,3121467),(1000,129757741613093),(1001,125906229436550),(1002,176480005619757),(1003,202317522313261),(1004,139104865853669),(1005,51682952618009),(1006,572004985391734809),(1007,139104060145821),(1008,1139536612423999645),(1009,175926222757913),(1010,12987079835627641561120),(1011,176480140107884),(1012,4686022490508191580210),(1014,3383679),(1015,175926223028253),(1016,1031425481885515910),(1017,1445725307562475582),(1018,1031427681110368429),(1019,6789226047684301611109),(1020,69827377815597),(1021,129757741351061),(1022,15975560459756863954952),(1023,3121505),(1024,4686035993059998048285),(1025,136904768422041),(1026,136904768397465),(1027,423386747847032864),(1028,25569009689),(1029,1153058409308528824),(1030,140754468438173),(1031,127558718529700),(1032,29058670624),(1033,27649384510),(1034,210565000568940),(1035,14966554779),(1036,279253416017051656),(1037,1337599329254555670),(1038,1031427680908771462),(1039,3137889),(1040,463906499706937376),(1041,119695462630055500400795654),(1042,1153058409308528856),(1043,1153058408301519029),(1044,572024230267854910),(1045,175934679556161),(1046,10872717376),(1047,2629941),(1048,1153060608197230765),(1049,98966919217204),(1050,16644325508),(1051,3416421),(1052,136355348521133),(1053,59380406452260),(1054,4612235516958575198220),(1055,1387164214258737172),(1056,1040432681274597528),(1057,1914089222038913060),(1058,1387138925356941332),(1059,1585317652275109913),(1060,91820294979716),(1061,208915598639163),(1062,435574390970560120042609017885030149652486),(1063,1148519072331456662),(1064,140754467790941),(1065,9335174024613210726564),(1066,846776247359135892),(1067,1139510223138218132),(1068,1148547113166889158),(1069,1139515171880018074),(1070,1477237308532645896),(1071,1148557009912398040),(1072,25502392411),(1073,742854090684818957687584997388),(1074,7969714102104837243016),(1075,1148521271623278762),(1076,1148520721666203798),(1077,1153060607593242781),(1078,140754468429981),(1079,1720444884831887422),(1080,1351139265396187178),(1081,1148557009912299708),(1082,16643727385),(1083,68726725025821),(1084,1396149973036711983),(1085,4612172462716038299684),(1086,11585104753182225391642),(1087,846779546565075101),(1088,208915598639155),(1089,9335110950025413558412),(1090,136354744139813),(1091,1144053410217500829),(1092,68726255288373),(1093,1720444882952634419),(1094,1612349146651205670),(1095,572013783833649207),(1096,1072094460293901431350719913990),(1097,162734499274777),(1098,208915733127276),(1099,131403183644834),(1100,1603340847884836900),(1101,3210026235240525307929),(1102,175930383802423),(1103,8523669591),(1104,855786744947376279),(1105,136354811256997),(1106,162734633574436),(1107,14021128846213328445476),(1108,563009331411771447),(1109,1603340847750348853),(1110,1396172513494884402),(1111,169328750534701),(1112,193520355475543),(1113,153933574250516),(1114,140754468774093),(1115,3246919708542524112904),(1116,3246789104153330368520),(1117,30528623810934733656981512),(1118,396336560565592084),(1119,3246919720087865991173),(1120,2695489),(1121,37387757928473),(1122,292768063055724552),(1123,35736544083976),(1124,111230362928056713941926052),(1125,71334187369105191335133341),(1126,1445712109395959858),(1127,103366442524829),(1128,3800484171886946000916),(1129,103366442524825),(1130,26598323548540835505274888),(1131,193520220766233),(1132,1603350193599430724),(1133,11437373172956055093273),(1134,8389492828),(1135,8389607532),(1136,169328482099236),(1137,1715930838434856996),(1138,1396146124611698710),(1139,26598323611591230288461832),(1140,1121500773102297238),(1141,162734499340296),(1142,1144052860529082552),(1143,842272647731773588),(1144,208915733127197),(1145,208915598368797),(1146,1117013667021521044),(1147,17046683737),(1148,396364600662589462),(1149,423386749323493444),(1150,463922444571959364),(1151,1540314091594899526),(1152,66497856833785376866992273),(1153,1720444885033271358),(1154,1540281106246066246),(1155,1396172513025081366),(1156,837765198806908986),(1157,139104127631533),(1158,169328482099245),(1159,163418362088262687799254237188),(1160,103366643761215),(1161,238718270591762452),(1162,140203773452492),(1163,1396172513494884405),(1164,125355868725285),(1165,118757188673605),(1166,208915733127260),(1167,3014895),(1168,1153061708111863998),(1169,1026904281481256984),(1170,1058450378654703789),(1171,1058450378587480221),(1172,12752183431),(1173,209460522156052),(1174,1058441031329284259),(1175,855787295844180131),(1176,1603340847750209572),(1177,140203706007647),(1178,14648101939498054746118),(1179,3023145),(1180,2433132),(1181,563009332955324445),(1182,140754601893951),(1183,22012280857),(1185,176477522395144),(1186,100067236470951),(1187,4612100399626791346246),(1189,2695465),(1190,1157564209166270528),(1191,11068532857726914764817),(1192,19864518681),(1193,1261056275853246481),(1194,139100570427549),(1195,162738928386056),(1196,59379534037000),(1198,1914157400485306456),(1199,572024229798092862),(1200,69825901109307),(1201,208915598770267),(1202,486437139945537553),(1203,8523849829),(1204,14094132197273455018038),(1205,1121499673590669476),(1206,1720444883556614203),(1207,1121523865061089461),(1208,1121526065091354788),(1209,125355868995621),(1210,1720444882482872379),(1211,76771438588942577266040838),(1212,127558718357541),(1213,128656552149046),(1214,101167352037528),(1215,732945134853544224151142866952),(1216,1603340847750594605),(1217,139104127131712),(1218,1720444882482896955),(1219,1139541013222031412),(1220,130873009199360976793837576),(1221,119688341966159519812812806),(1222,292763115857379348),(1223,127558852591727),(1224,4685765761137155244052),(1225,292766414929133588),(1226,162731278049305),(1227,128658431582372),(1228,15705145408),(1229,3345258796717500485362797743508487703615373316),(1230,3121449),(1231,16980484325),(1232,1139539913710731452),(1233,1333196347156520996),(1234,10847185470978571690018),(1235,139102986404013),(1236,195720251220004),(1237,49183687453979896159650163780221009926),(1238,1135006623510863996),(1239,15089787968802563301382),(1240,57732997103656622204567700),(1241,233661792051236),(1242,1387164214124290067),(1243,1148520721598955670),(1244,227057338966066),(1245,210015244730447),(1246,175926223003695),(1247,193519952715808),(1248,1139514621720625180),(1249,3014735),(1250,1261056276323049479),(1251,175930383802427),(1252,19864535045),(1253,1333196347156521125),(1254,4686035992508765814839),(1255,6490633543660572011995914073202694),(1256,9335119966570986971188),(1257,1148547113099509926),(1258,19864510472),(1259,162731412267043),(1260,1860035030454681622),(1261,1711436586065559629),(1262,175926222725137),(1263,1396172513494917175),(1264,1148547113099706558),(1265,815246651384152150),(1266,6491133682619007092025746350383110),(1267,1139511872942481561),(1268,9335174000420733526164),(1269,1878068121601269795),(1270,11437553318590417379350),(1271,563005483121074201),(1272,9334908288592877297821),(1273,1121496924677243028),(1274,8389607469),(1275,28683330126454147512456834814838538996538088325138),(1276,1144013822765604990),(1277,4685869359322553106464),(1278,1044962120432009378),(1279,1603350193733673005),(1280,169882935853115),(1281,732935765678442210779200651272),(1282,6004286564365278852983886924947464),(1283,4612235516959112183844),(1284,563017030409035826),(1285,68727664918636),(1286,1720444884832075863),(1287,563017030543646756),(1288,1612349146651205687),(1289,3481708),(1290,2892057),(1291,423386749323493384),(1292,70126220825193099341693022),(1293,563009333223759904),(1294,108312969625734),(1295,14499438109751106387972),(1296,56631627276333),(1297,1764762774112797123438590556241924),(1298,128654404575399),(1299,262472003526792244405626601478),(1300,1121499123700441241),(1301,176480005865580),(1302,4612235516959917588512),(1303,3023169),(1304,2629740),(1305,59377990483993),(1306,96722035391356630511132681),(1307,175926223028255),(1308,175926222970911),(1309,140754602025055),(1311,21543313416),(1312,169331569123381),(1313,125905692565638),(1314,24763703328),(1315,2892105),(1316,1148557009912266936),(1317,1139547609755001016),(1318,1139514620110077996),(1319,396336560565592086),(1320,1148557009912447166),(1321,10330568524683446263828),(1323,69823350644756),(1324,238046213775380),(1325,9445881514492059721760),(1326,140754468831381),(1327,563017030543646765),(1328,208915598762029),(1329,1139529466135158937),(1330,29058433049),(1331,23958159385),(1332,1860043276859138070),(1333,20736933913),(1334,20737171485),(1335,56631426211887),(1336,3481710),(1337,15638233191),(1338,454899300183744541),(1339,21475368985),(1340,24697086053),(1341,1827007),(1342,7248289817),(1343,17181958382),(1344,1657505002644365337),(1345,2695278),(1346,423388948413997126),(1347,1603350193599184932),(1348,1603340847884836917),(1349,153935184896025),(1350,129757943210201),(1351,102263104741439),(1352,13135468948546837192740),(1353,208915598770227),(1354,69825901109303),(1355,29058670654),(1357,25703227454),(1358,1121496923670519958),(1359,11437553318590417379366),(1360,90714071629832),(1361,9408879910273145839760),(1362,8486358061202238005398),(1363,208915733127269),(1364,1121523316177961144),(1365,495452589765877777),(1366,176479871082532),(1367,15385971725539402489892),(1368,8389607525),(1369,1157556508693053598),(1370,12987070829527897972761),(1371,26598766387492194846162952),(1372,235851553112096),(1373,4686035996357056512025),(1374,1067421837338091552),(1375,314470320990737138909272211462),(1376,202318663221355),(1378,25502392427),(1379,983017480915911186971438923780),(1380,419240837358325359305714266051415610802180),(1381,119997251088368065554096134),(1382,24696905775),(1383,26598766346961997491544072),(1384,99517413490845),(1385,37782916710994142153859078),(1386,7248289854),(1387,1523770),(1388,1459221259950268425),(1389,38386863053418397889232928),(1390,7969822189595405746312),(1391,175926222757905),(1392,193520221249623),(1393,93700237207002643710795826),(1394,1153058406085951512),(1395,1333121018595950600),(1396,153933775577108),(1397,76775977064535081243566214),(1398,153935990169620),(1399,1860056471669530677),(1400,6789217065776431997076),(1401,4686035992508765814809),(1402,1148557009912398008),(1403,9482747944760381505580),(1404,626472922484357910984674254880),(1406,69827377872997),(1407,702645109115854872),(1408,3568292115978065162423286149385276378704822277),(1409,1044962120432017571),(1410,127558718095469),(1411,68726724730905),(1412,99516675170438),(1413,12349530247),(1414,10201276440),(1415,815240603197677592),(1416,1153060608666935469),(1417,1153061708312830135),(1418,1720444885033402462),(1419,101167352037535),(1420,9334903784443023360044),(1421,1603338098971156525),(1422,126455917830196),(1423,1585336893729071136),(1424,1135032457738616877),(1425,1153060608600219836),(1426,1139539363417718836),(1427,136350314766485),(1429,9335174018563144925248),(1430,163418362088262686699541307398),(1431,10805649540),(1432,1121523316177813670),(1433,15436439719),(1434,119695462409371971431415814),(1435,5152276789468475225108085965226110),(1436,16644915404),(1437,8486358058452586348694),(1438,128656552067116),(1439,1153060608666984621),(1440,140754602934335),(1441,9408902456312050704557),(1442,14647012061240331747334),(1443,1035913684725719068),(1444,76773652563087320438571171),(1445,314474551788338895797868535814),(1446,783714856385847430),(1447,208915598770253),(1448,56826413396900891879309452),(1449,1031427680908771461),(1450,1261056275853262865),(1451,1031427680908894356),(1452,563017030408970252),(1453,11806726940873309274164),(1454,125906229502109),(1455,1153058408301502617),(1456,9335083946570597974070),(1457,175926222970927),(1459,1878069770264682516),(1460,180325813108753),(1461,140754468577468),(1462,1148557009912176828),(1463,454899300653522997),(1464,292763115253375001),(1465,1058449279075852351),(1466,99517413482653),(1468,139653412479040),(1469,102816485187621),(1470,1031427131153162388),(1471,1139513522411446420),(1472,846777347407552660),(1473,169328347815956),(1474,824258248618221716),(1475,129757741424773),(1476,4612235516962333802532),(1477,69824827367483),(1478,571992890763812900),(1479,571992890763812909),(1481,4685864843628096479261),(1482,53171696006924884988386658551332913156),(1483,1116992224263086229),(1487,8486358061202238013623),(1488,4685896368825488023597),(1490,119307481849884),(1491,828761848245592197),(1492,13208332681418425802787),(1493,12617969311017995509779),(1494,9150503899350076596381),(1496,15975582999199101755445),(1498,208915598639149),(1500,1878069767647240212),(1501,76170812710008776531812381),(1502,14094150240809358204980),(1503,1031423831544217732),(1504,1031432628711235718),(1505,115460939060776880718209118),(1506,126452360855647),(1507,292768064196681748)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2468369,get4 s2468369 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2468369 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a5c2fd85810ec9 0x1c3c17787890306 0xf6c27a45818022 0x13d638787790eca) (w 0x1ed22c0c0110b02 0x1c3a3c4c1830786 0x1c6c06047b58022 0xbbc18b85b70bee)) (q (w 0x1b1c0c1872307b6 0x16043b286f9110e 0x2dd42a340c18f6a 0x30427a454795a2) (w 0x214c38540c18022 0x2b6c36781a5036e 0x1fb44b444f59742 0x1c17c45818b5e))) (q (q (w 0xf6c0c184f4800f 0x1c35a42f98e12 0x1b3c44f870d05f2 0xbe638483db1742) (w 0x2d842a1836b090d 0xf3400382d109e2 0x114c56044f594c6 0xeec1e084f10baa)) (q (w 0x1b3c1f582cf076e 0x1c0c33387c500ce 0x60c02e82e90e0a 0x16dc2a585f70f1a) (w 0x60c18f85b10b6a 0xb8402e84f50d6a 0x4438483db05f2 0x1b72033c0c109f2)))) (q (q (q (w 0x2cf44d089191076 0x114c1b580070126 0xf34168832709e2 0xbe612982ef14c6) (w 0x246427ac33d0c9d 0xf6c1278adb0dbe 0xc5c36d81830b5e 0x94c17780930d62)) (q (w 0xaf409482c28e47 0x1d2c48584f08253 0x1c8c16781290426 0x2ac27f42f985f2) (w 0x135c1778a970caa 0x4403382f9015a 0x27a2033c0c109f2 0x92c16040ab819a))) (q (q (w 0x113416181670626 0x223c24386f70a86 0x1c278898706d6 0x1b9c53183cd05a2) (w 0x19402641678156 0xf0455f85d50a3a 0x75c07280e707d6 0xa1414384d309aa)) (q (w 0x17dc445886f0a06 0x16dc0c187a10fda 0x2d6c35985af0b6a 0x1bbc1ed82ef02ce) (w 0x1bcc37386630dda 0x279c35a404d8156 0x1c243738b930546 0x1e842d789c680cb))))) (q (q (q (q (w 0x271a0b3c25b115a 0x126c5de86550b72 0x1194257424b815a 0x16d43b0854b05f3) (w 0x1d8c15183171552 0x59c5c586f30db6 0x215c4f1827682cf 0x1bcc06682a305aa)) (q (w 0x9dc0e285d88627 0x33415182d510ae 0x59c1898b930d66 0x2b402e80650496) (w 0x13e40088067009a 0x2a6c09e404d8182 0x19e388870900cb 0x59e3a284cb1371))) (q (q (w 0x9a43cc81b5121d 0x75c0b3824b84a6 0x1e3414589ed153e 0xc5c2d785b10f42) (w 0x44079806704a6 0x2e52033c12d009a 0x1c0c33386cf1602 0x84c1ab42778e0a)) (q (w 0xb3400782bd0d7e 0x134e334831380c2 0x9dc2d887b10645 0x1c4426584d30d9e) (w 0xba417982f100ba 0x4403382e105de 0x1ad2033c04d09f2 0x1c0c38287111696)))) (q (q (q (w 0x18cc5dd42778cce 0x245c24b81670496 0x27b454f8a4103ae 0x16c43d0878d0516) (w 0x13e407983170b5e 0x19c13b82530182 0x9dc1778011009a 0x19e026801100ce)) (q (w 0x28a402e8a9b12d1 0x59e38886e70996 0x1340338011113a 0x1554379424b8182) (w 0x92c2d787ed027a 0x440b382ef0b3e 0x19c02680c109f2 0x132c2c0831882cf))) (q (q (w 0x1f5418f424b8306 0x17413d82c70d9e 0xa8c0c183c30496 0x1c4437386b5019a) (w 0x4f43c486c08497 0x22742d787ed0b3e 0x19c0b3824b05de 0x13406084f90022)) (q (w 0x19e1078128809b 0x1cd2060c2cf0dfd 0x1234118413d809a 0x1fb431a850303aa) (w 0x18c409441678f42 0xf243e1824b8da6 0x102213bc0c1079a 0xe5c278832708a6)))))) (q (q (q (q (q (w 0x163c2fe80c104ee 0x6dc248873302ce 0x13d4399428b84a6 0x1952191c7010922) (w 0xa2c38a897504be 0x1c0427c83230e62 0x13439783db027a 0x11dc3ab425f8022)) (q (w 0xc8e21c84130517 0x1cca248c4910e66 0x20fc2c78167049e 0x2c41c884910e62) (w 0xf6c09e870104be 0x59e008804d0e5e 0x1cbc19e864f16f1 0x97e1ed88b0849f))) (q (q (w 0xedc13b85970bee 0x266213bc70104a6 0x1246278836b0a86 0x1b4c2ca84651085) (w 0xc9c24882cf0182 0x1cc40db8277072e 0xb84129872f049e 0x30638082f50e2a)) (q (w 0x9de16782f90da5 0xaf427881a10581 0x20fc2ca854b04ee 0x20b42e083230e62) (w 0x2c4065838f0722 0xb8417a87150182 0x4438084f902ce 0x1022060c04d027a)))) (q (q (q (w 0x19342328327106e 0xbd44ba86d3072e 0x1cc416a8a4b034a 0x93c13d827d0e2a) (w 0x1bac06682a30156 0x4438084f90182 0x306026872f027a 0xc0a0b3c04d0b81)) (q (w 0x2902127c6530b96 0x282439842778b1e 0x1cdc12984cb0c66 0x1c0447682a30dd6) (w 0x4f406081670022 0x9a2026c4f9009a 0x140a060c659035a 0x261209ec37906ee))) (q (q (w 0x1c220b3c79b0c92 0x1b020d6c70d113e 0x1fb42f842c1968e 0x1dea191c4930f4e) (w 0x16409b4391809a 0x21c42c182088923 0x75c03c82e308ba 0xc5c2328a3916c6)) (q (w 0x1d7434785370892 0x16543ce858b0a5e 0x94c3e187910b66 0x18d4210834480f3) (w 0x16d43d085c90a96 0x108618b85af0b66 0x1b2c22ec0070dc9 0x1c9c1718420892f))))) (q (q (q (q (w 0xe9432782d10eee 0x1c4c383833d1342 0x298c3b48327079a 0x10e44d94421875a) (w 0x15dc269c8a50eee 0x60c18f85b30b6a 0x1e43b884210d96 0x2dba03cc713035e)) (q (w 0x25dc3bb442185c6 0x1a3c26981a512e2 0x16cc2bb85b50e8e 0x1dc423f8183063e) (w 0xc7c2d8878d1482 0x1b9422e86cb0306 0x1e6389873900f2 0x39c1ee83a10b5d))) (q (q (w 0x1e41c843a19472 0x102203cc011009a 0x9f441b84d3834a 0x119418d83270b62) (w 0xb5427486e5072e 0xb8c3b8818311a6 0x126c39381990d96 0xeb406680ab0f5a)) (q (w 0x1e437e83910546 0x13438987390d22 0x31457840798022 0x29c48340ab93f2) (w 0xfba062c253168a 0x20943bb8785135e 0x16dc3d385f70a22 0x119c4e785db0b5e)))) (q (q (q (w 0x1d743a3868f0ee2 0x1c4c39c83ad0efa 0x1e442d989ce8723 0xe442368a410937) (w 0x139425884cd099e 0x1d743a3868f09c2 0xe463be87130e72 0x184189882b166d)) (q (w 0x1dfc393446d8d22 0x11b606383ad08da 0x584050807316a1 0xb341898b370b9a) (w 0x137a050c69100c2 0xb8c268863702a6 0x23840d280a10e4e 0x16c43d085a50f1a))) (q (q (w 0xefc1dc846d0b5e 0x4b40638391076e 0x1dec1d6875d0e8e 0x44389873904a6) (w 0x13437280790efa 0x58624d87c28143 0x138427284cf08e6 0x94c3ae87470d1e)) (q (w 0xee40b0439194c2 0x1a3c5308391077e 0x586129875d0e8e 0x1d743a3868f139d) (w 0x1dc44b887768723 0x238452081a5018a 0x16c43d0878d16ce 0x1a3c2ea83910b5e))))))) (q (q (q (q (q (q (w 0x114c233875d0e8e 0x138427284cd099e 0x282062c7390e26 0x3141e186cb11ee) (w 0x44389873902c2 0x1e4026877b0efa 0xeb434883128143 0x5860c18810818b)) (q (w 0x1b9439380c50d96 0x2a5c3e182e105c6 0x94c05086470b32 0x13438987390ef6) (w 0x155437e40118022 0x1e43bd83ad0022 0x120c2784079809a 0x15445638b448143))) (q (q (w 0x16c422b878d0f62 0x3160da8a770b52 0xefc530806d0129 0x16d43d8891d0aa2) (w 0x2f44ee80550b62 0x2b2c138853b1316 0x2a92036c4cb0312 0x11f42784095808a)) (q (w 0x11b62338abe8723 0x14f224dc29f04f5 0x287c2b544d58026 0x2c2c019878a89f3) (w 0x140e24d829f12d6 0xaf21c8c3cf0721 0xf3e05682cb0a06 0x1fd2075c03d01d5)))) (q (q (q (w 0x17dc4df4503858e 0x15560c2853e8a77 0x11560d9846508a9 0x15ae0e281bf1069) (w 0x1a9a2c0c43b098d 0x167e35686a90fee 0x6160c28057116d 0x286a128c20d04a1)) (q (w 0x28a436145cb88ce 0x272c4b845f18dea 0x118435386318872 0x13fc44a848d08a6) (w 0x16cc3f687b10aee 0x132c18b85af0b62 0x199e0e285f88c93 0x25ac0e281bf0ba5))) (q (q (w 0x1bfe36e86c305a6 0x1c8e2ae857712fd 0x16ca3c4c1d70a39 0x714477478b8e46) (w 0xd1c1cc89028f6b 0x13123f5c5cf0caa 0x2a5435447f58542 0x16447547f78d32)) (q (w 0x1e2e3c583169023 0x13b45b5844d12f5 0x20ae170805d057a 0x1c220bac1750aa9) (w 0xfc0fd4555952a 0x964135403f8076 0x214e1658b189087 0xc2122c2451289))))) (q (q (q (q (w 0xb444f8403186da 0xc9619283f286db 0x251a1f9c09109a9 0x5ac4d844d58772) (w 0xffe1d383fe82d7 0x1f6a1f9c03b07e5 0xe940c047db8756 0xb4416786b08303)) (q (w 0x1b1c04086f890e3 0x221e25982868103 0x2dfc15e80330bd9 0xbbc02e82cb04f2) (w 0xba41e7405d85c2 0x72c13e427985c2 0x4bc27043cf8192 0x15240ea8425096a))) (q (q (w 0x19445a485a70f62 0x4fc2fc86550c9a 0x1a6c06a82e912da 0x1a540e3850313e6) (w 0x13cc2cf84930ff2 0x4be20e84cb09b2 0x233c16987f90d29 0x4be355812f0d26)) (q (w 0x1db436e82c70935 0x2b5a09fc49315fa 0x3343fc813f12c2 0x2c2c06687f1025e) (w 0x2ac4353412f825e 0x136427985111016 0xd844fb413f8996 0x1aac09f86a8838f)))) (q (q (q (w 0x1214228412f825e 0x167e451827c827f 0x4bc2d3c4f30099 0x17b644f86a4825f) (w 0x9ec16b8aff15f1 0x1aa43528841161e 0x4bc35586ad0bda 0x1a92097c4f300f2)) (q (w 0x193634c82ef139a 0x16dc2fb81810d49 0x1a4c0c1831d0b5e 0x195c32686ad12aa) (w 0x1a6417786a10d3e 0x1194518412f825e 0x4ba326c3170303 0x19243fb412f8b4e))) (q (q (w 0xa7c151869905de 0x1a541c789a68ca3 0x1a64177831d0302 0x34c13a86930306) (w 0xa8c32886ad053e 0xf6c4c7862e84eb 0xbbc25f86a5067a 0xa8c14f87f70d32)) (q (w 0x215c333827e8fe3 0xc740c0869505aa 0xa7c34c82ef0306 0xa8c32886ad04ea) (w 0xdac01a83348ccf 0xb5c1cb84f10f92 0x1fc43338693079a 0x1a9c13a86510d5a)))))) (q (q (q (q (q (w 0x13d43fb42758546 0x1944356829f09e6 0x7ba13ac2750546 0x1aaa27ac451049a) (w 0x4be09782750b4e 0x1a4c3c685b313c9 0x14dc42d85750aee 0xa5414b81d502ca)) (q (w 0x195c17082ef0d32 0x269a13ac6a10d3e 0x1a544388693079a 0x9d44038ba10306) (w 0xf6c1d189670d5a 0x1a9435381670d36 0x57c07741679246 0xb145758b3284eb))) (q (q (w 0x2c2c14a829702ca 0xba4177869b0d32 0x10ba328c4f305c2 0x18bc354848d0872) (w 0x1a941ed833d0bda 0x1a5c0b3833d0ca2 0x18be06885f882cf 0x1a9a328c92706ad)) (q (w 0x19d4575466792ce 0x13cc2f686a90ceb 0x1a4a2f6c667067a 0xe8c34d886d020a) (w 0x17b43568b8b07b6 0x59c15284bd097e 0x267444a41058d4a 0x41427988ec82cf)))) (q (q (q (w 0x238c44a45ed89b2 0x132c5048461096a 0xb3404a83128ccf 0x1a9c4918666812b) (w 0x224431584ac8fe3 0x1fdc04a86928fef 0xb8432e869b0d2a 0x195c4af849312c2)) (q (w 0x1aa426586a10d3e 0x1645508970812b 0x2254236845302fe 0x22443fb8647077a) (w 0x132c4fa417f85e6 0x249c19e84a288db 0x5fc349846d0d2a 0x1a8434f865709e6))) (q (q (w 0xba434d82e10872 0xa943f880950c92 0x25608286970bda 0xe02082c99f09d5) (w 0x604257869508a6 0x60c448831f0c56 0x5fe350869f0cae 0x18ac3108599155d)) (q (w 0xb442788453095e 0x2e3434d817f0d26 0x2dca0bfc6a71246 0xf6c34a8adb059e) (w 0x60c18f86a50302 0xf241e683570d26 0x248c5c6869b02fe 0xe441ab417f8d4e))))) (q (q (q (q (w 0x192616885ed9342 0x16e418f81830d26 0x258434d84ad0c56 0x267c318465d8926) (w 0x16cc2bb84ad091a 0xc7c3f8c5b50a96 0x271c324869a8fef 0x1fdc0c186930fe2)) (q (w 0x19260bf865d0d52 0x123424986310d51 0x16d42bb854b095a 0x11dc0c1831f0b66) (w 0xf241e683570d26 0x254356817f0c92 0x199a04ac12f0d2e 0x169c04a417f836e))) (q (q (w 0x18c62798010812b 0x25c2248c0530921 0x128c21783010896 0x32c1cb46498872) (w 0x1fc641a865d8666 0x1aac09786310df1 0x11bc2d4412f812a 0xbbc07183fe8c63)) (q (w 0x1fde1d8839a87ff 0x1f9e23087e70fc5 0x75418c851f03f1 0xa7c474829905c2) (w 0x11840b389508a3f 0x1cf41ff870282cf 0x222e16488ce8ff3 0x223e1f68a470691)))) (q (q (q (w 0x224649f88c10f75 0x126c3c582c9151d 0x1e2e069812f053e 0xb8447480d9116d) (w 0xf6c1ff8abb0e16 0x1d841d484cb0312 0x259c37a812f00b6 0x1f8c3c586c887ff)) (q (w 0xa7c02d87230b66 0x4bc3b383a90df6 0x6e427c478b87fe 0x16cc0ba87a10aee) (w 0xc5c55b81850b5e 0x1dbc02d881903b6 0xea434587450eb2 0x1c443b380e305de))) (q (q (w 0x5fc1ff812f0f16 0x19642d9882282eb 0xf6c3ed417f8aba 0x4bc0ba8761030b) (w 0x194c0c4853a82eb 0x163a1ffc4cb1376 0x2d407544f99372 0x16cc576810113ba)) (q (w 0x16c2cb87910ac2 0x532075c3ab0312 0x6143b3453b81a2 0x5fa0bac175025e) (w 0x2b3c4738103036a 0x24d20bfc17b0176 0x1e2e5658b45016a 0x16e42cc89dd1316)))))))) (q (q (q (q (q (q (q (w 0x6940ea88c89033 0x10e402d895103f6 0x16d42bb854b1047 0x10e433a489d8b66) (w 0xed405a81c68ceb 0x1edc44a884b02aa 0x1e343d882b31206 0x16bc2d885a50fda)) (q (w 0x55612a82e90996 0x71e0bd80bb1321 0x6241dac05b116d 0x22c647480d9115b) (w 0x191c02d87fd11d1 0x1ff640088f10de6 0x1bcc37b83db0605 0x3642d788e903a6))) (q (q (w 0x22b60c488ad063e 0x1ff60c482e10ff9 0x22b617083a31159 0x223a460c29f1115) (w 0x16c464c3db0672 0xf0c1f748e38dee 0x239e18c85b70bee 0x239c476caf30d81)) (q (w 0x241e45683a30312 0x243e4608af30de5 0x2ad2456c8ad120e 0x132c1ed8a0d103e) (w 0x207c45886f2903f 0xe8c45886b2903f 0x283455c86529163 0x22c446086f307b6)))) (q (q (q (w 0x132c170881f0312 0x1fcc18c46538746 0x23b23f9c4cb02f6 0x123432987f3121e) (w 0xcf44568439085e 0x23c45d886468ca7 0x108a3f9c12d1002 0x314036442387ee)) (q (w 0x132c39e867b01d6 0x61417882f30502 0xe8c036c7f307fe 0x1e2c24c855081d7) (w 0x1fb43c687b109fe 0x1cf433d85af0b62 0x132c57987bb0ec6 0x16e43dd42f387fe))) (q (q (w 0x10bc24684ff0caa 0x194c07582f30872 0x3ae19e83a30996 0xffe21c8301101d) (w 0x16c0c488c90e1a 0xe8c19e82ef0e12 0x15562aa87628933 0x3ac24c8af301d6)) (q (w 0x3ae19e80eb07fe 0x27cc06c81a50a3d 0x2bb402d80b1156e 0x16cc1ed855d0de6) (w 0xbcc0c487bb1576 0xba441443ff85d2 0xffc21c842f091a 0x1d8a1ffc33d0996))))) (q (q (q (q (w 0xf6c3d0870913be 0xba43dd8abb0b5e 0x13fc22988148933 0x10bc180848d12e2) (w 0xba41ff84990872 0xe8c19e80eb15ae 0x3ae2658175025e 0x13fe37988c10d81)) (q (w 0x238c28fc8c10581 0x194e0c487fd09fe 0xf6c437824f0ded 0x194c47384ff0a3e) (w 0x93e26581890756 0xeac127806d05e5 0x2322036c4f30c66 0x1c24386805b0312))) (q (q (w 0x1552127c3ab05de 0x13cc319824f15e6 0xeac1ff406d80da 0x16bc4dc8154849f) (w 0x5560e382550996 0x93c27986330931 0x4bc075806d15ae 0x16cc3f1406d82ea)) (q (w 0x230439186c901d7 0x188c03841c7853e 0x156407f40718aee 0x2d1451180b514d2) (w 0x1c44a889d5036a 0x1dd42498aab1316 0x1d6427982f10cea 0xea402d868b0e8a)))) (q (q (q (w 0xce4191881280e3 0x93c33a8774849f 0x13cc0e386fb00e2 0x1dd2038c3a900b6) (w 0xba44b08317113a 0xcf40388766838f 0x5d409781c715ae 0x19243ba407180da)) (q (w 0x1c4419e87670e3a 0x5d409784f300e2 0x151c363406d80da 0xca43f5407182f6) (w 0xc6455b85b901ba 0x1b1a0bac3a900b6 0x4bc3f3816716f6 0x1be4442866682cf))) (q (q (w 0x1b43bc876d02ce 0x71e0d988c682cf 0x24741d889eb02e9 0x1fb43d8890308b6) (w 0x132c18c85af0b62 0x1a1c097876505d2 0xc5a038c0710eaa 0xba43aa86f902aa)) (q (w 0x1c43704155825e 0x4bc3b682e90bbe 0x1de40b38ad702aa 0x25c0a3407180da) (w 0x7cc0cd821e82ab 0x4d42ed8527034e 0x247453083bd08e6 0x15dc08180b9112a)))))) (q (q (q (q (q (w 0x16cc2c387b10aba 0x22dc18f80dd0b62 0x1d54343874302f6 0x1d941d4805b0ef2) (w 0x1f220b3c06d025e 0x20d20bac2c91146 0x2df416380d5125e 0x5d40b386c68337)) (q (w 0x1c4170819b0dc2 0x11b43bc416780da 0xcbc47a417580da 0x1b840308bad164e) (w 0xea40bf86c702ea 0x1c4170805b0eca 0x191c48e83b701e6 0x1a1c3aa87431032))) (q (q (w 0x1de40b386f9025e 0x117c2ed407180da 0x1943b2416788e6 0x196036877900e2) (w 0x19456b8b8b0ec9 0xee40b3406580da 0x1c60c2870880db 0xa6a0bac2ef04f2)) (q (w 0xaf40b28543144a 0xf34168885b09e2 0x1bd402d81c68337 0x7ce02d88c6834f) (w 0x5d40c481a7035e 0x16c0c481c6843f 0x1f8c51f829a838f 0xdb415f86b302ca)))) (q (q (q (w 0x1b9c366885300b6 0x1d340bf424f81e6 0x2b3c0db867f0e7e 0xdb40cd417f80b6) (w 0x6140bf86c08337 0x66c038417f8756 0x87c079824f02fe 0x5d617782e102ea)) (q (w 0x12ec12284350359 0x9e4415805d057a 0x17619e82ef05c2 0x18e42ae80bb15d9) (w 0x62418f88c70b66 0xb2c02e417f80b6 0x13cc33a8b1c80bb 0x295a0c2c6e7067a))) (q (q (w 0x13cc33a82c10176 0x614079819b067a 0xb84177817500ba 0xba456b82ef00e2) (w 0x2c2202ec12f00ca 0x126c585897d033a 0x27ea038c29f12d6 0x2f1440341758312)) (q (w 0x6161d58a950312 0x2c40d288ef12e5 0x201c52b88c507b6 0x66e1d5818900b6) (w 0x6240bf81a710a5 0x2c7c37941a785a2 0xc742db85f702fe 0x5d4379417f8312))))) (q (q (q (q (w 0x87e2298a3282eb 0x69c0bf83cd09e2 0x23520bfc19b0756 0x1c74362419b8176) (w 0xfba0d3c6c10d6a 0x38c2a086c1026a 0x843fc896901b6 0x4f40818a0503f6)) (q (w 0x1fb42ae85770bee 0x2adc2d785b30b6e 0x135c0c488c5063a 0xb5c13f402180b6) (w 0x62446240db81a6 0x16c01080db034a 0xa3c37940db8756 0x36e06d8b8b0ec2))) (q (q (w 0x2b5a09ac1b70f35 0x194097817f01b6 0x6140d640db80ba 0x13cc038813d8c9e) (w 0x1c6165833d01e6 0x2d40d4849306f9 0x295c46283d7004a 0x19ec0c488911186)) (q (w 0x144a0bfc05b0e7a 0x208c2ff847f071a 0x16cc2da85770a96 0x231418e81a5035e) (w 0xeac0ba818900b6 0x126c09e407180e2 0x13cc01082d701a6 0x21ba010c3ab067a)))) (q (q (q (w 0x271c0bf85af0fda 0x4f61d584d702ea 0x4f20bac39309d5 0x36c0388ad70042) (w 0x8602e8065025e 0x1d941ed87db025d 0xb1c35840218042 0xb34366405d8592)) (q (w 0x1af202ec05d0d66 0x1772032c6d7059a 0x36e36f807180c2 0x4be0db80bb0b21) (w 0x1d9209ec5e90735 0xe9c3f2417f81c6 0x6b600485f8830b 0x1a2060c0c10a39))) (q (q (w 0x761118221003a 0xe12034c0cf16a5 0x6cc2c440cf902e 0x93e41c86e08447) (w 0x16c20abc15102ad 0x6cc0fa427996ce 0xba62258356851f 0x1424177cb6b09da)) (q (w 0xbce171871085e3 0x24ca191c50f05e1 0xdb625683ed091a 0xbc21bec3050529) (w 0x288a178c2d1060a 0xe164ea81fb03ba 0x2660a580990291 0x106209fc505027d))))))) (q (q (q (q (q (q (w 0x2c8425343938276 0x1f5453b43ff8fae 0x9ac05a80c088b7 0x139425983bf0baa) (w 0x2382060ca6109be 0x2f4060445f8376 0x133c3c687b104d6 0x29dc2d485b10966)) (q (w 0x133c2a840c188d2 0x189c58d446d8baa 0x221c26f44738376 0x16bc2d887a10f62) (w 0x247c52d44998632 0xbbc28344ff8756 0xb2c191830907c2 0x1ee43db43238a1e))) (q (q (w 0x118458345139096 0xa7c3d5897c8a3b 0x6741c589f28a3f 0x1fba2a0c29f12fa) (w 0x151e17188f30f66 0x13aa2aac7070831 0x8cc3cc4559871a 0x161e23c84148467)) (q (w 0x1fea033c0671611 0xf8428645898276 0x17fe0ac86368bbf 0xc143be80210e6d) (w 0x18ce0ce82948c4f 0x9cc14c819d039d 0x51c0a6859305a6 0x2c2c42482988c93)))) (q (q (q (w 0xc340af8b3a8ca7 0x1afc48a4667810e 0x58c333800f0a1a 0xd5a333c083061a) (w 0x85c24283710456 0x19d603f80a303da 0x19d40c9815f0db1 0x50c0a0800f006a)) (q (w 0x2c2c4be82d705a6 0x230414f849b13e6 0x27840f6414181a6 0x1344318428d851a) (w 0x2b5c37087790c63 0x19d639a86ab0eda 0x1afe28583cd0a29 0x164c0b4828d0535))) (q (q (w 0xc3443f8667028a 0xc1433a428d810e 0xe1c14683e10d7e 0xf340e28357005e) (w 0x1f245c0849b0796 0x126c41a88cf01a6 0x2dd433a428d81a6 0xc145c083cd051a)) (q (w 0x34c24d83e10d7e 0x34c24d87c91146 0xa6c0178848851b 0x58c0b4816d028a) (w 0xa34041830d0d7e 0x5163e480d30936 0x20d4007829f1615 0x8ac0f4821682c7))))) (q (q (q (q (w 0x46c242897d0876 0x27cc4b780290396 0x46c33a416d853e 0xa3613e80290396) (w 0x116e14e845b0d55 0x1cd43708779051a 0x1dca0b1c16302da 0x1db452f833d13a6)) (q (w 0x116c13e819d0386 0x1cd4370877909a2 0xe1c1ab816315ae 0x51416482d30286) (w 0x34c1db83cd0796 0x67c0e1813e82db 0xa7c4f988270c66 0xedc069816302da))) (q (q (w 0x50c16982c9079a 0xf2c1ab8387028a 0x50e2c98146827f 0x1f1c0348929177d) (w 0x23d2034c2c9060a 0x4fc069800f0666 0x86a0a2c29d053e 0x68c4e984370492)) (q (w 0x17b20b1c1e7067a 0xdac47a416d85ae 0x13c414e829f01a6 0x1da124c13f05ae) (w 0x5240a6812b005e 0xa7414f88f480ef 0x2620a4c0d3027e 0xa6c18686f10256)))) (q (q (q (w 0xd40e7800d033a 0x192c03b82750292 0x9241ab847b089a 0xb5c3e484f102da) (w 0x1de14e813f01a6 0x28740ce89b70ce9 0x1b8204cc6890ad6 0x1f1c5688ad70c62)) (q (w 0x1de439a82750132 0xa7c3b6829d0d56 0xab456b409980ee 0xb2418b82210ac6) (w 0x5342dc858d0c82 0x2a1c03186070c02 0x2b42111c1b30446 0x88c3708b75143a))) (q (q (w 0x34c1938099046e 0x1cd43bc8689027e 0x1de03b829f0eda 0x34c03b829d11e9) (w 0xa6a03bc29f027e 0xe140ea808f0de2 0xe7c0d881fb01b2 0x17142e781d30afa)) (q (w 0x16c1d48339068e 0x58c3b98149064e 0x51437081c30eca 0x1a2403b8b5d00d2) (w 0xa7435587430eaa 0xc2c5a64069853e 0x18cc0af80ef00ef 0xc432481cf0ca6)))))) (q (q (q (q (q (w 0xb4c1648b0b027e 0x1a413e803504f6 0x34c13e8bc101a6 0x4aa04cc0691616) (w 0x5040a38165109e 0xbc1cb82c9075a 0x1f4c13d82d3039e 0x9f4585813f0132)) (q (w 0x442077c0d300d2 0xeba083c1070286 0xa4017810701de 0x2c2c3e982d3039e) (w 0xb2404c839704fa 0x34c09f806904f6 0x1db42688b5881df 0x18c3bc8ad70dc2))) (q (q (w 0x25f408483ad020e 0x1f4c077819d0532 0xb5c1698099072e 0x9ec13e8b0b0592) (w 0x1a6069813f00d2 0x1b4a04cc2e313bd 0x45a077c7310366 0x11bc45340f181e2)) (q (w 0x42601086d2820f 0x17ec1db81850e5d 0x13cc03c869d02fa 0x79c5e185e28223) (w 0x20b406c80e30e02 0x17a41cb80d1073a 0xd6c1a5413f8caa 0x50632a85cf0a02)))) (q (q (q (w 0x112c58a84eb0e6d 0x12fc21784a3091a 0x5041708297097a 0x36407180f90e02) (w 0x13cc3378729073a 0x97c1db86550bd2 0xe9c1f6818702ee 0x227c39983db0bf6)) (q (w 0xd2c193813e8283 0x1ae41ce80f90282 0xfb41db873302fa 0x173c19e825f113e) (w 0xe9c1ed85fb0bd2 0x4fe532862a81f3 0x1ccc118848d094e 0x119434e8a671132))) (q (q (w 0x6fc0ce86d30e62 0x334019882d0386 0x118443d4141834a 0x118430d41438e6e) (w 0x4a44d387150e6e 0x51637580b1071e 0x269c39b84d11411 0x18438a8255071e)) (q (w 0x7340e8819f028a 0x1bac01981a50e62 0x70441641458282 0x2aa40638ae28293) (w 0xe2c09482e10e5e 0x192c15e87a10e02 0x9bc39c87150b1e 0x2c425984cb09a2))))) (q (q (q (q (w 0x2c449584de82c7 0x1b4c234873502c6 0x1cdc41681c1033e 0x5043758033034a) (w 0x10342644163828a 0x59627784ed072a 0x4461e681110d71 0x6c64d0875709e1)) (q (w 0x1bac13885990222 0x25340d280b10282 0x58c0a2873502ca 0x1cdc1c784ee828b) (w 0x59644f872e82c7 0x50c111c85f00f1 0x434150870104a6 0xd9a086c6eb01ae))) (q (q (w 0x29ac136414388c2 0x18434e871504aa 0x2c40868231818e 0x2c4118410d8dd6) (w 0x50c0b142318dd6 0x35c1508701107e 0x74408684bb0462 0x2c40d28731039a)) (q (w 0x5140a086eb0066 0x103425d84ec821b 0x11dc4cc4143828a 0x7462768b6b02c7) (w 0xf340888a590d71 0x2534111869d0362 0x51405881d1097a 0x1b4a088c10d0286)))) (q (q (q (w 0xf0c27284690292 0x9c43c886410066 0x2c40a086eb034a 0x5164a8869c8287) (w 0x1ae20a4c1a5018e 0x165429781490286 0x434088873704e2 0x50437580b1034a)) (q (w 0x294c397410d8e6a 0x26dc18288a08223 0x6c61d68a488287 0x1e4439b8641154d) (w 0x2c406b827105b2 0x143c52e41d18dd6 0x190403784de8447 0x1cdc138879108c2))) (q (q (w 0x88c37580b1034a 0xfec0e6822f0e72 0x742117c10d0282 0x73411784f300f2) (w 0x50401981a507f6 0x52406b41d1821a 0x52613885950a5e 0x1bac01980b1034a)) (q (w 0x1344a6422f8282 0x20b40e082df0a1e 0x504019822f018e 0x1360e88731021a) (w 0x2c40d285a70291 0x8be0a086eb0066 0x704206822305bd 0x31c1d6882d0982))))))))) (q (q (q (q (q (q (q (q (w 0x1cc408681410066 0x8bc39c804d03a2 0xcc05881a50292 0x13639a81410dd6) (w 0x1c043d788b30d39 0x2ec572410d9422 0x1234508810d0e02 0x1e9c2b0873508a2)) (q (w 0x694134858f0b2e 0x1c5412a83cd0d72 0x1ccc16a86eb059e 0x266427682270456) (w 0x43639c84eb0792 0x1cc20a4c71d0e5d 0x436338810d1486 0x50c2848215112d))) (q (q (w 0x1c043e982db0f2a 0x50e33881d503be 0x67c15c8247042d 0x292a0e8c22b1242) (w 0x2434380421584e6 0x9c405d869d0f5e 0x50c0fa85750f1a 0x1cd410a86eb039a)) (q (w 0x43436981d10e66 0xf341e486b91332 0x1ce40d284ed09d6 0x2ec1e686b8821b) (w 0x7364ca86d28287 0x1f020e8c05b11a9 0x123c211421584aa 0x89e0d784e28447)))) (q (q (q (w 0x13fa117c0610d29 0x28a435c42318312 0x139426883c30e2a 0x6c403c424989be) (w 0x1b4a13ac2a304df 0x20b425881bf13ea 0x3c40d28029080a 0x190430083ad04fa)) (q (w 0x66439884610492 0x1cdc06686710546 0x1e5c35c424984ea 0x1cc4230824900d2) (w 0x1cdc33880790332 0x1f74380424984ea 0xb2435c42758e5e 0x7460d781d0851b))) (q (q (w 0x7d2156c3891049 0xb7e36982b9835e 0xd9e24084791331 0x3e421a857d12ad) (w 0x1ce42e0872f067a 0xe1603c869d00b6 0xe1419e81a50b41 0x17021c2c85f0b82)) (q (w 0x15621c2c3850872 0x143c45a8163021a 0x10a2086c38509e6 0xa620b1c49503ba) (w 0x12d45c4438591fe 0xfb21c5c87b00de 0x74c2fb839d01ea 0x9b420285fd0c0a))))) (q (q (q (q (w 0xf6c50c84b30962 0x1ae207ac89f0e66 0x95405d871505a2 0x13c21cac26904e2) (w 0xe5407a8453070e 0x3e42cc83a3036e 0x12e439785110d3a 0x2a3207ac4f3067a)) (q (w 0x3d439884a308ee 0x1ccc19e84b90a22 0x3d6279872f113e 0x11c4112835f0811) (w 0xe764c186d286bf 0xef41a88adf0b35 0x6dc1c543af958a 0x9c08c442388c2))) (q (q (w 0x4661e18bb4804f 0x122a226c0b51085 0x1ce407a8397064e 0x2c40a1887309de) (w 0x1a740d7826d072a 0x1a740d78a6b096a 0x11be43d873688b7 0x6bc25a873508b6)) (q (w 0x6bc0a2445b88ca 0x116c4c086070afa 0xa8439a445b88ca 0xdf4129870108b6) (w 0x1c0412a87150e72 0x15f414781d504a6 0x119425a89810c0e 0x13cc008845a88e3)))) (q (q (q (w 0x10ac21d447188e2 0xa845898af506fa 0x289c1cd44858a1e 0x10241af81db0682) (w 0xa3c0fe894f1352 0x74c297858b0f3a 0x1ae4520858f0b2a 0x1ca439783a510da)) (q (w 0x1214380850f0cde 0x1194238846f00f2 0x11be1fd845b035e 0x282c16f84931349) (w 0x96400d851b0ade 0x9a413888e104ae 0x20f410e866f0e52 0x191c2be8599035e))) (q (q (w 0x11a439c84cb09be 0x6cc083401b8e6e 0x137a083c7b1106e 0x1942036c4e100da) (w 0x21cc03c42df860a 0x1216039853a88e3 0x122e0e281bf0bb9 0x1b7c47985030e41)) (q (w 0x118423487b10ed6 0x60c18f8a1b0b62 0x1b1414f849b8786 0x1dd4010877700d2) (w 0x8439944c98e66 0x150428f44cb8eee 0x1ddc28781b11492 0xa7c26487330042)))))) (q (q (q (q (q (w 0x10ec26141b18ee6 0x130e23484ae8877 0x1c340c483150ec5 0x1efc35487210362) (w 0x843bb87730a1e 0x14d446d44c98e66 0xb8c12d86a90ec6 0x1c8439981b10e1a)) (q (w 0x6c43bf870c89ff 0x1dac2b186470b72 0x13fc34287330332 0x13243ba84d10ee6) (w 0xe9c1da44c98e42 0x6c438680e3076b 0x1b1439981830ec6 0x132434287d30f8e))) (q (q (w 0x6c634281990d52 0xed607181890769 0x122c3e3806711dd 0x19e2648685058e) (w 0x1dac08385751125 0x6c403386df0eea 0x28a424d86c480cf 0x1dd403386a90546)) (q (w 0x132419187330992 0x1dcc39980210eee 0x1b7c03980da80cf 0xc8e224884c8363) (w 0x66e1d5805b0335 0x1c2245c255056d 0x16c43f1407181a2 0x19c37b873316ce)))) (q (q (q (w 0x220c485449b8786 0x1aa424d87750702 0x2c40658033005a 0x11c2016c0710d8a) (w 0xe0c1384033859e 0x118427286470b32 0x126e03386f707f6 0x126c3b581c10b11)) (q (w 0x1dd41e185dd0162 0x19c01680d70066 0xb63b980710d8a 0x1e442d981eb0e65) (w 0x19c37b81af04e2 0x1b7c06386c50162 0x6244c64071805a 0x2c403386f70e66))) (q (q (w 0x1c4354802d0dbe 0x1ccc0c18992805b 0x19c37b80c70d8a 0xb601687210162) (w 0x235a038c52d15d9 0x35e1e188f30ffe 0x1aa4399807114ed 0x1d8a016c0b1005a)) (q (w 0x143c03c4071874a 0x132623488dc8937 0xb9c17287831095 0x1bdc1c1838a89ff) (w 0xfba1c1c3fb00ce 0xfec2c0438b89ee 0x13de3b983ad0542 0x17dc362807706d9))))) (q (q (q (q (w 0x16d42db83c30a96 0x1a140b8831f0716 0x11a411a86de80ef 0x17c4ac8097013a) (w 0x177403b811b0096 0x102c32e8707081e 0x200c3ba84f70ed6 0x1c43d782a10936)) (q (w 0xb41d68397064e 0x1c603c87330ee6 0x70410884f51259 0x2b4c22984690dbe) (w 0x1dac32e87070bba 0x1d443a086831112 0xb41d68397064e 0x1ccc038870d0ee6))) (q (q (w 0x29fa038c0670dee 0x126c1b484eb05d2 0xe5c03c80710eea 0xb63b9802d075a) (w 0x8c2038c50f14fd 0x29dc3bb85b50a96 0x1aa403bc7330042 0x143c265409d805a)) (q (w 0x1b1204ec773013a 0x2ec386835905be 0x9ac1da87210baa 0x154425984d1099e) (w 0x1e343d8878b158a 0x29dc3b186df0b62 0x1a0c39985110182 0xb435487510e82)))) (q (q (q (w 0x2743ba80670dee 0x3062308382813b 0xb4354809d00ed 0xedc1d5838a805b) (w 0x1de3998189005a 0x5f446b8a151515 0x6ec2328930813b 0x123403842358f82)) (q (w 0xb7e24d87ae80e3 0xba63b980770d52 0x16d42a580710959 0x1c341718071862e) (w 0x1dc354807905d2 0xba639087330ee6 0x11244de81e303f5 0xf7408d87330096))) (q (q (w 0xe941f783e702e2 0x1c3415083ad0ec6 0x1dcc03b86a90ea2 0x15f42dc85130162) (w 0x9a40d486450bee 0xedc42586470b32 0x9541748775005a 0xda603386f70e42)) (q (w 0x16e41b4877f0e65 0xba43ba884b0c8e 0xba601683b70e42 0x17dc2568a3b07d5) (w 0x60c2da85b70a96 0x126c1e686c503d6 0x1e4399802d076e 0xda63b980770d52))))))) (q (q (q (q (q (q (w 0x1e343d887c50e31 0x115c23381eb0b62 0x84c0e482388707 0x1b7c0d880db059a) (w 0x36e1ab845308d2 0x1f0c17083130dbd 0x13943238599152e 0xedc34283cb01b6)) (q (w 0xeb412982e9005a 0x1bdc3b980770d52 0x1dd4060876b00ce 0x286a060c73306d2) (w 0x30436281830706 0x1d0434183690eea 0xedc03386f70ea2 0x2dba060c733005a))) (q (q (w 0xb3436240db85c2 0xc1446e8b9f0706 0x132436f873300f2 0x1c3415083690eea) (w 0x1aa43b982e90182 0x1d443a0868300ee 0xb41db80670dee 0x19e3e285d4805b)) (q (w 0x149203bc0cb0d45 0x191c2cc87c515be 0xd4403340c1875e 0x1e343d883bd158a) (w 0x24010882c80cf 0x11c4db8691001a 0x20c03d8909008a 0xa6a03dc669010a)))) (q (q (q (w 0x2a7434441b18622 0xa6e3348047008a 0x25f2174c4450aa1 0xc4614d8669008e) (w 0xac43c582e909bd 0x16c42d2878d0f62 0x19dc01c87bb0b5e 0xba612a84d10ce6)) (q (w 0x19a417482e11251 0xc4414f866500f6 0xa6c0d6868d0cd2 0xa6e3388689001a) (w 0xa4c170868900e2 0x20b43348045008e 0x29da038c009001a 0x8c61188293945e))) (q (q (w 0xa8400681ad0a1e 0x20b4334868900e2 0xa6c00680090b9a 0x1c427981b080e3) (w 0x2140418047008a 0x1c603d82ab0cd2 0xdb203dc3c909d5 0x1574170854b0be6)) (q (w 0x6240808ab70abe 0x8400680090b9a 0x20e1d4807101c6 0x1a2402480471661) (w 0x20b402d8082808f 0xb2024c00d0012 0x107421e40839016 0x6b6217802c810b))))) (q (q (q (q (w 0xb20d8c4350059 0x10cc016429b8862 0xc4621b802c85d3 0x7ba0f6c41d03d9) (w 0x10e401641ef883a 0xdb624e802c86d3 0xb21c1c4a10059 0x79c01643af8856)) (q (w 0x7a60f4802c83cf 0xb21dac8250059 0x2164016440b92ba 0x8ae115802c881f) (w 0xb2215c9a30059 0x27f4016442f92e2 0x10ce554802c8863 0xb221ac5e30059))) (q (q (w 0x107459944378946 0x10f6581802c8873 0xb2222c9210059 0x2a8c016449d9686) (w 0x128e420802c8943 0xb02180c3010059 0x193c01642c1883a 0x69e20e81a68997)) (q (w 0x1702156c2ad0059 0x107421d44f5883a 0x1a04023802c883b 0x17e41d68864805b) (w 0x5c40c181890bb2 0x243448043008a 0x289c2f34043801a 0xe41c583bf07da)))) (q (q (q (w 0x17dc00680090ce6 0xe6021831f0b6e 0xe4022c3a50bcd 0xb40ef8acd07fa) (w 0x12b4257844308c2 0x16cc2da85770a96 0x240388043063e 0x24022402d801a)) (q (w 0x12341884039801a 0x34016882c808b 0x1242fc402d8012 0x1a24016860f0936) (w 0xb600680090bce 0x18a45a085f70e59 0x296c24684ad07ae 0xe401080430b9a))) (q (q (w 0x20b40068009005a 0x3c004c00d0012 0x3e01e8552801b 0x105a016c3310485) (w 0x24046403986d2 0x10e0048624807b 0x290a023c0090de1 0x240ae40498012)) (q (w 0x236004819880e3 0x20720aec0091611 0x2418941998012 0xc4e0048a1c8487) (w 0x1f4a198c0091699 0xdbc03b40098012 0x10ee3cf840880ef 0x4a610780610251)))))) (q (q (q (q (q (w 0x6bc107ca6b1705 0x11dc275449b8176 0x91e123830e89ef 0xc62187c0d914d1) (w 0x1d2a0b9c2e702e6 0xa741e743198a86 0xc042078996879f 0x140619e840f86d2)) (q (w 0xda4281c009101d 0x45459781168a3f 0x14d62be88a48a5b 0x9a29dc2a311a5) (w 0x7540d8402781da 0x150e54987c28a83 0x154610984790471 0x3022a9c453085d))) (q (q (w 0x19c2d889bd02e6 0xeb4150811a80cf 0x5ce1d4885c8183 0xe22acc0d50f69) (w 0x55c1ef456f855a 0x434237873082af 0x1c1efc10901ea 0x1ce4008873510da)) (q (w 0x3e42cc8b8288df 0x160635c80bb073a 0xf7e1c083df09d5 0x6ec03188830da5) (w 0x15a41388139034a 0x4342fd87310b32 0xedc3a9838707d2 0x2ec0be858107be)))) (q (q (q (w 0xe9c1ed846f0d72 0x1cd4008869d0e5e 0xe9c58f40638e72 0x9ac2cb85f702fa) (w 0x1ce439780bb04aa 0x73209cc6b90d3a 0x3e4406857d05b2 0x3d6397869d01ea)) (q (w 0x1cc4003845b0da5 0x2b5c09c80f5021a 0x1ce439a801100c6 0x18c211873680c7) (w 0x11e4156841281eb 0x13d41b4833d086e 0x1cc4288801b0da6 0x6e031873501ea))) (q (q (w 0x2b5a031c4230ef9 0x1cec43686e508e6 0x2b3c36580630042 0x1abc1d581b700b6) (w 0x3d600d80210022 0xf34275845314f9 0x13ac1db838a81f3 0x1b2c27e86e508fe)) (q (w 0xeac010818901f2 0xeac0c4838a81f3 0x16d426d8a128273 0x16c4638a77018a) (w 0x1d1c347875d0272 0x1dc407c877d0312 0x8400886af01ea 0x6bc46340c58036))))) (q (q (q (q (w 0x31426c851081eb 0x264c05d83c681f3 0xe042918ad70bd6 0x114c1b0848f0762) (w 0x17dc25784ad07da 0xedc2da85b70a96 0x1d7457b838b063e 0x1abc1d581890e8e)) (q (w 0x736010877b0efa 0x16fc3b4832d06fd 0x11ac22c83b10baa 0x17dc58d84af07da) (w 0x16dc41b85c90a96 0x22fc2d885b30b6a 0x3e40e68a770716 0x6243a3875d0756))) (q (q (w 0x6c00880210d5e 0x10f426540c5818a 0x2bda07cc369067a 0x7363b881c7000e) (w 0x343be86af01f2 0x104a156c0210ef6 0xcf40d684370896 0x7341d8c3690666)) (q (w 0x31400886af055a 0x6c010877d0ef6 0x4be09786ca839b 0x1dec07c83b10019) (w 0x62409787710042 0x440e680210d5e 0x6c010877d018a 0x16c0db88c681f3)))) (q (q (q (w 0x7360c483b50ee2 0x4bc39d81c70dc9 0x11dc0ba412f8312 0x4bc3b88369086e) (w 0x1df407c833d039a 0x843bd80110d5e 0x18a07cc0c50036 0x4be1b4877109b2)) (q (w 0x6b424682930959 0x31407c812f067a 0x8400886af0ef6 0x11ec24e40118036) (w 0x1dbc09a87248037 0x71e1cd8748818b 0x1b5a008c50f0021 0x736008873b0f86))) (q (q (w 0x1af2098c13104d5 0x26fc3aa8131039a 0x71a098c37707ce 0x1d220e3c37706ea) (w 0xddc1ba8599027a 0x1af40c1872a827b 0x4c412a8ad710d6 0xf9c4df83b7027a)) (q (w 0x1d543ac801106ee 0x17bc0e981c68263 0x16c50b41318262 0x1d2209ec37706ea) (w 0x1d32098c131074a 0xea409e41c78846 0x270a09ec6a10e92 0x7c41a441cd948a)))))))) (q (q (q (q (q (q (w 0x1384214826907ca 0x1e9c2cc87b10b92 0x188431184b50962 0x270c304861f0c56) (w 0x1cac1bc8375039a 0x2bd407c41318262 0x1af44368ad681f3 0x16e42cc81eb026a)) (q (w 0xed43a684ad0c56 0x4c41bc850f075a 0x73639580210eba 0x104c36b80610625) (w 0x11a435e8ad7082a 0x12ac0f5877f08a6 0x16543c8854b0b66 0x7c6098836906f2))) (q (q (w 0x1840a680730b59 0x5c435e8065076e 0x1ec418f81eb09ca 0x2b5c31586210b72) (w 0x10bc22988a90956 0x9a405886d7034a 0x1d340f887990f86 0x94c0e687590846)) (q (w 0xde415087050e56 0x10cc0e340658262 0x4c60328131075a 0x1eb20e3c3691005) (w 0x19409887590022 0x136407c4011827a 0x3e61d58b5480cb 0x1072098c3cd02d9)))) (q (q (q (w 0x246c542416d8546 0xdd41d680cd11f6 0x1d5400886ef06ee 0x4609e8749074a) (w 0x44292413d85fe 0x7c600885d4839b 0x14a2149c0110a7d 0x442ed42ad8022)) (q (w 0xdd600885ba85ff 0xd3a1bbc0110a31 0x444cd434f8022 0xec6008859a86f3) (w 0x54a1e3c0111445 0x444e741538022 0xfa6008853c87bf 0x4da20ec0111591))) (q (q (w 0x4456941378022 0xca6008832888d7 0x26ba237c0111669 0x4419244738022) (w 0xfce00883f2864b 0x1e4a248c0110921 0x440b3449d8022 0x78e00881e282cf)) (q (w 0x13fa191c0110645 0x4403644ab8022 0x19e008806680db 0x5d2008c01108d9) (w 0xa2c08684bd097e 0xf4c2fb83ea82eb 0x11b62df81f08517 0x132e4a8894b127d))))) (q (q (q (q (w 0xe5c19384d304f9 0x14ec06683ad09d2 0x144417c8621106e 0x132a269c77108ca) (w 0x29dc4a644e9835e 0x12bc22983cd09d6 0x15dc3bd85b30c46 0x6bc24d89510d96)) (q (w 0x9e03e80268937 0xb9c1bc81230565 0x6410083f30122 0x88411288ab06be) (w 0x14bc2c5879d11d6 0x9542c785950b4a 0x2460db806f026a 0x48e129881b15cd))) (q (q (w 0xc5a1f9c5770855 0x96c171842b919a 0xb9e1738a3689eb 0x4f227fc33d0359) (w 0x5a41f045198482 0x148e08385b082d3 0x60c18d893d07d9 0x59e0b38b4e8a4b)) (q (w 0x28e42248b630399 0x9401182708a53 0x14f602a81fa804b 0x14fe389829f1405) (w 0x2bb4058876901c6 0x16cc06c855d0aee 0xeac02d81eb116e 0x14fa2c0c1890ad3)))) (q (q (q (w 0x16cc06c80e30aee 0x34c3b4831f116e 0xeac0c485810d96 0xda414d453f80b6) (w 0x1b2c15180aa8537 0x2ae0c481830d5e 0x16060da80bd1089 0x6dc5b8849b092d)) (q (w 0xd0c3c6842c8937 0x7ac463838b0b62 0xedc1e686cb0306 0x6dc24d86af08e2) (w 0x21c4393442d929a 0x20dc0f5879b046a 0x18ac31085b90b32 0x29b409a4235836e))) (q (q (w 0xb3c16c87270d96 0x10b411a82f90dca 0xa8c2694235929a 0xb54372853f0d5e) (w 0x8d437e894d07f6 0x15f44a886ae885b 0xbe40d9862b0a76 0x6944f987128937)) (q (w 0x2bb44a882830162 0x16e4299857d0f76 0x1da2141c3ab00b6 0xfb42008a4f0732) (w 0x173c2fd893f0696 0xeac52284af0506 0x2ac29d86af00b6 0x10b437e849b0dca)))))) (q (q (q (q (w 0x19211ac94d046a 0x1df2141c4b9097a 0xa3438a4235846a 0x1a4c117862e851b) (w 0x27c128422f8d36 0x120401688cb0476 0x1cc01b855106ae 0xb6a016c2cd0666)) (q (w 0xd741a2409f843a 0x5ec05d89928477 0xb0616086ca84a3 0x1bf216dc25511a1) (w 0x12cc15a44018042 0x4741d842af855e 0x5ac14b411d8242 0x48614e80ed019a))) (q (q (w 0x5ae0e281bf0019 0x1ebc4f984d30dca 0xa76046829d019a 0x1b2215ac33d0621) (w 0xb544d6442d9382 0xdb453d85068937 0x1ebc34a453f888a 0x246437082710176)) (q (w 0x154636e8a410d9e 0x298a2cdc9510d29 0x166c4558327075a 0x4d42ca852f0f3a) (w 0x114c43886b10da2 0x166e48c86dd0dc2 0x16542a58453095d 0x139e273859b0aa2)))) (q (q (q (w 0x1b4c1e1827903d5 0x1ac406686cd0162 0x42457b4279818e 0x17456b45518dc2) (w 0x2374268853b0786 0x108c2308ab10d9a 0x15441d684330dba 0x1722cdc6e10976)) (q (w 0x190456b84e50786 0x2264507860109a2 0x1b3429d827d034a 0x154413c842308c2) (w 0x16862cd86e10976 0x14b430f83a5061d 0x136c32e84af0db6 0xe2a187c3ad076e))) (q (q (w 0x1b6c53783a508e6 0xc3c46e846705fe 0x197c25884cf099a 0x166c25d82790daa) (w 0x168436e86d30aa2 0x107c25b430f8dc2 0x24d40fd81fd04ce 0x54408d81cd0096)) (w 0xc7c2568acd02e2 0x15f42a583170892 0x190432185b90b32 0x1fb8c8e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,16979959965),(4,15369412773),(6,1327236),(7,212945636025510547506212257796),(8,14611532742962956566594),(13,9408979017502763098214),(14,742845025585981363328953581584),(16,1040449),(18,169329421623301),(19,7969822202790015131801),(22,69217903034433993650110597),(24,15302434957),(25,9335174018563078201497),(28,1121522214451314790),(30,11678236816),(31,2424839),(32,179227241136199),(33,842273747243344016),(34,108862792130662),(35,140200551833744),(36,15369347237),(38,11074183232),(39,140754468380829),(40,10330573027183763333125),(46,851283137400242204),(47,9664798852),(48,102815948365981),(49,1144052852273750069),(50,1139547610493157429),(51,37781367125941306299490310),(52,140200014946461),(53,25942680000359466078481550488527759928556655788036),(54,15054254600733059465261),(55,554002134572900388),(56,97318457319579),(59,1067471872701177989),(60,2080921),(61,140754468831437),(64,9335169494620203024412),(65,1153058409173942374),(66,16644907111),(68,563000535318749209),(69,463906499908263989),(70,136904567070873),(72,267425576297850392909462216732),(73,292768064196722733),(74,136897721016344),(76,1396172513696243767),(78,50581091885081),(79,851282596235280429),(80,1139531665762648237),(82,125907840114851),(85,76775976839324308716658721),(86,16711630906),(87,15975105562108967944211),(92,10330573015638689914885),(96,9187302795410364596360),(97,9297888682611179692156),(98,11364329381867989991477),(103,9408911437119804899483),(107,562982391162052633),(109,860243058527494197),(111,10330573028283207852040),(116,10256632915856673923090),(117,230901804146713),(119,125355868815397),(120,7969822202239789465736),(122,292763115857379336),(124,153933305790481),(130,140754468774108),(131,229256563826733),(132,11543765036),(134,1139547610292092992),(135,119988322805680798009827334),(136,10330464941892016742420),(137,188022797295638),(140,208915598254109),(142,2150123604822501389363800002658310),(144,100617461948569),(145,3726490030008443256840),(148,103366643785891),(151,76775977073485650749866037),(152,139103590326429),(153,12986931217389693673485),(154,169331569156149),(155,19949305341146368783286276),(156,6174547993),(157,15906676909),(158,311979932621640291905047756806),(159,24763465753),(160,99516876496960),(161,9335047832002611060757),(162,162737921982500),(164,56629144248345),(167,96725650673923516201844767),(169,427414925790639929054189556803002207272983),(170,66496823744058005491163273),(171,945870819507426036322517852180),(174,12148031637),(176,29058670621),(177,196819494158383),(178,8523669568),(179,123324453689187631691743277),(180,1826971),(181,12148121765),(182,9445854487402979205223),(185,1477237308465029128),(186,1139547610291839040),(191,136343133036567),(192,21542772781),(194,12987079835627574001689),(204,125906699329684),(205,238710573607657497),(211,819740901000839193),(213,195720318328867),(214,130857454583910),(216,127556637737062),(220,162734499110917),(222,2028404384168011847711556643110916),(227,1121522213645918310),(230,1783450743219552262),(232,3246865672494291034132),(233,3383639),(241,30829600855720030204313616),(243,100616522457190),(244,100617059360870),(245,21475368989),(246,95668720124007),(247,100067236438119),(248,1783483732595408962),(249,35736544083993),(253,518626220075738632505436784089370152312838),(258,1153060608197222573),(263,238715521678385172),(266,1387164214527172653),(271,130296490475545),(273,196819762864198),(275,56628540252205),(276,71636086715060426458071173),(277,1148547663123529830),(278,7248052249),(279,5608481266640972120088),(280,140754601648153),(281,26598397412078324008796180),(282,9482770505089716027493),(283,138555109965933),(285,1477240607067447366),(289,972881985667440797),(290,12215214247),(291,860289795624362142),(292,136901345615936),(293,7527118361618249416748),(295,136355348521004),(296,292766414929109017),(302,10604470301),(303,193522570068055),(311,139104932528281),(314,819724955465244697),(315,226506173767733),(316,774703258547494956),(321,1157564209167015989),(325,235860210188320),(326,851279839670779932),(327,162734499274790),(329,1765436344710070278),(333,1121527164468248678),(334,9372067486369129373822),(342,1841997538375368710),(343,1414164371814563866),(346,15973269606),(348,162731278049318),(349,584365431650461100515561529484),(352,139648446554140),(365,3800484175185682210836),(367,139104932520089),(371,175926223003679),(372,1071984267951915110),(375,140754468855996),(376,9445881522745041674397),(377,9297978736455878959163),(379,210015244214319),(380,24696889389),(381,140754603065407),(383,1837526928123854914),(384,1044943977416269926),(385,188023401332823),(391,9482675887168155508780),(392,130855172620390),(393,13221798050),(394,3210026235240525332505),(396,9335119975917507018939),(401,6490534500900941729108952141152262),(402,30529029805961730265759748),(404,32040260867452464355491846),(405,1585317652275404817),(406,1459221259950268420),(408,95668317429913),(413,13503584176538450182190),(414,199),(415,15637995687),(423,1824016129241743426),(424,208915598516253),(426,208915598368813),(427,1917132),(431,13135432915899916853284),(434,15680218901995577704460),(435,130307497238592),(436,136904835899494),(438,140203773485158),(441,52178243294709244506054344116218904602),(442,1769972933713297474),(443,1751958535203815490),(444,408356786708674303684408388394328350916612),(445,1712272),(446,1148520721666203814),(447,1477237308532645956),(448,1139540462862295213),(449,140203772993638),(450,103369946803119916732571718),(453,50583440990240),(454,129757741818020),(456,1139536613564973213),(457,125907236135076),(458,93096623014043260987670553),(462,139104126238764),(464,3247018808627731816479),(471,131407277252710),(472,262470491963644309505084358662),(474,1153058409174204518),(478,208915598630941),(483,215421515808933400127878594564),(487,1031424932129742981),(491,60477502111776),(495,792313664997619406736214908934),(496,1826974),(500,188180789725234124029280960516),(505,1896146300576776228),(510,19864535057),(511,1657463216639164461),(512,139650056855604),(513,128657692524572),(515,13135468944696331903012),(517,1914157400350048344),(519,9408960999806457004134),(526,51176616607988650182734148460234194948),(528,454899300452196405),(529,8389435445),(533,463906499908263986),(534,6973684497164993396764),(535,1121526064956604518),(536,1044943977416245350),(537,1121522215793655910),(538,855784545454309478),(539,1144042963783434342),(540,11476983911),(541,1391671665263935524),(542,1044943977483362406),(546,1153061708111528038),(548,21475368977),(550,169328347652115),(554,69825901404205),(557,684602672992919597),(558,1144053404110143532),(559,1387164214258737197),(565,4612172443475390160902),(566,1463728159052103746),(567,14611262493996811010054),(568,1139547609687883929),(569,1842007984809713670),(578,8117414164280642871429),(581,11585104749883287748634),(584,2435217937151656345609),(587,1144053402029096988),(588,37782916652445147303510038),(589,851279846986522748),(590,262470491963644302907209203716),(592,9408668240538890272870),(593,828762947690102886),(597,7707625166436425588942697415180294),(609,24697085997),(612,8389361709),(613,4697915417),(617,5213208216942481087204217523781677),(618,562999987106668614),(625,56628540252196),(627,76473302874240864060088364),(628,38486464110617),(634,56629211390007),(635,1153060608600219868),(636,169882734321714),(637,1026922981701926949),(638,292763115857354777),(639,15973810278),(640,1148554809546555494),(641,127558718529717),(649,563000534916046868),(651,14351864145614343290884),(652,311994439915961126988795740166),(653,14499438098204019703812),(654,68726254968857),(655,1121522215860740198),(656,14794586003383372529668),(657,176480005693485),(658,106397279195356239732678685),(659,15089733908562725355524),(660,1783601378661687302),(661,20737171488),(662,7969822186296669536388),(663,3481897),(664,3514653),(665,3547417),(666,238051180077092),(667,162734499340326),(668,3219725),(669,136901815607449),(670,162730271252497),(671,140754603040870),(672,127556637212711),(673,14020912673431214268461),(674,3481929),(675,562985691509088285),(676,3481959),(677,3481969),(678,3514697),(679,163418362088262686699541282820),(680,141298787909676),(681,1121522212303380582),(682,129758077427876),(684,102816485318789),(686,3449113),(688,3514649),(689,208915598884965),(690,3350811),(691,140754468700269),(692,628948802267533034287062556697),(693,136351589965989),(694,1135035763789889564),(695,1153058409173778534),(696,136354273919004),(699,3449129),(700,2531625),(701,162731278049288),(702,3547433),(703,3219755),(704,1387138925356851205),(706,3350827),(707,1058473471150235812),(708,125905692557461),(709,3481901),(710,3547437),(712,292763115253399572),(713,12483518615),(716,3547445),(717,9482675887168155336748),(719,1117018614018777236),(720,9482675887168155328556),(721,3800425643783823343638),(722,3383611),(724,563017030878896153),(725,3350847),(732,3547457),(735,3252549),(740,3449161),(741,563000536124104736),(744,292763116192956448),(745,125355198283876),(747,995395581528948764),(751,140203706007710),(760,75264044828565527350116380),(763,3514721),(767,11437409201753074081823),(768,3449189),(769,486445391383273522),(774,9335119980316492922924),(776,37178269378793631952191510),(778,103366643687583),(780,14462814868371346866222),(787,1135012122008674428),(790,563017030208028722),(793,855785096552423587),(794,1396149973036736550),(795,1396149973036736534),(796,1026906480504512540),(798,25569009726),(799,486445391383289892),(806,55529699786797),(812,14647012061241271173124),(814,1031445275443667077),(816,125906229436460),(821,208915598639181),(822,563005484933062688),(828,139104865829085),(830,12215083159),(895,75264044810566522003357724),(899,15705350341),(907,25502392397),(909,193528878317600),(910,56630687752217),(913,127246231740517089269719048),(925,140754468315293),(933,16980459741),(935,24763482120),(937,139103926198336),(941,1044961022195327139),(943,180333128122376),(959,175926223003703),(960,12986917703841965408285),(962,1612345298024587311),(963,1396170314471628838),(964,119988322814689096440528900),(965,14648101939498054787078),(966,3416373),(967,208915598770235),(968,3449141),(972,169328482099220),(973,169328750534692),(974,3481957),(976,3383607),(977,2398355982999265525792),(978,3800322047248498573344),(979,3383655),(980,1153058409375260853),(982,140754199969945),(983,140754199961753),(984,3416445),(985,3121473),(988,3121461),(989,175926223028249),(990,169331569106994),(991,140754199945369),(992,1387164214124494893),(993,169328347856941),(994,14648101939498054819846),(995,102816485245085),(996,103366241058973),(997,227057339220018),(998,101167217803417),(999,3121467),(1000,129757741613093),(1003,202317522313261),(1004,139104865853669),(1005,6308765721),(1006,572004985391734809),(1007,139104060145821),(1008,1139536612423999645),(1009,175926222757913),(1012,4686022490508191580210),(1014,3383679),(1016,9150616505835381342361),(1018,1153058408301519001),(1019,12617991831216364118086),(1025,136904768422041),(1026,136904768397465),(1028,25569009689),(1030,140754468438173),(1032,162734499340305),(1033,27649384510),(1040,463906499706937376),(1043,1153058408301519029),(1046,10872717376),(1047,2629941),(1048,1153060608197230765),(1049,98966919217204),(1050,16644325508),(1051,3416421),(1053,59380406452260),(1055,1387164214258737172),(1059,1585317652275109913),(1061,208915598639163),(1064,140754467790941),(1066,846776247359135892),(1067,1139510223138218132),(1070,1477237308532645896),(1072,25502392411),(1073,742854090684818957687584997388),(1075,1148521271623278762),(1076,1148520721666203798),(1077,1153060607593242781),(1078,140754468429981),(1081,1148557009912299708),(1082,16643727385),(1083,68726725025821),(1084,1396149973036711983),(1086,11585104753182225391642),(1088,208915598639155),(1093,102816686710941),(1094,1612349146651205670),(1095,423386748182331400),(1099,131403183644834),(1101,3210026235240525307929),(1103,8523669591),(1104,855786744947376279),(1105,136354811256997),(1108,563009331411771447),(1109,1603340847750348853),(1111,169328750534701),(1113,153933574250516),(1114,140754468774093),(1115,3246919708542524112904),(1116,3246789104153330368520),(1117,30528623810934733656981512),(1118,396336560565592084),(1123,35736544083976),(1127,103366442524829),(1131,193520220766233),(1132,1603350193599430724),(1133,11437373172956055093273),(1134,8389492828),(1135,8389607532),(1136,169328482099236),(1138,1396146124611698710),(1140,1121500773102297238),(1141,162734499340296),(1143,842272647731773588),(1145,208915598368797),(1147,17046683737),(1148,396364600662589462),(1150,463922444571959364),(1151,1540314091594899526),(1152,66497856833785376866992273),(1154,1540281106246066246),(1158,169328482099245),(1160,103366643761215),(1161,238718270591762452),(1163,1396172513494884405),(1164,125355868725285),(1167,3014895),(1170,1058450378654703789),(1171,1058450378587480221),(1174,1058441031329284259),(1175,855787295844180131),(1178,14648101939498054746118),(1179,3023145),(1180,2433132),(1181,563009332955324445),(1183,22012280857),(1185,176477522395144),(1190,1157564209166270528),(1191,11068532857726914764817),(1192,19864518681),(1193,1261056275853246481),(1196,59379534037000),(1201,208915598770267),(1202,486437139945537553),(1205,1121499673590669476),(1210,1720444882482872379),(1212,127558718357541),(1213,128656552149046),(1214,101167352037528),(1220,130873009199360976793837576),(1222,292763115857379348),(1225,292766414929133588),(1226,162731278049305),(1228,15705145408),(1232,1139539913710731452),(1235,139102986404013),(1236,195720251220004),(1237,49183687453979896159650163780221009926),(1242,1387164214124290067),(1244,227057338966066),(1246,175926223003695),(1250,1261056276323049479),(1252,19864535045),(1256,9335119966570986971188),(1258,19864510472),(1259,162731412267043),(1260,1860035030454681622),(1261,1711436586065559629),(1271,563005483121074201),(1273,1121496924677243028),(1274,8389607469),(1279,1603350193733673005),(1280,169882935853115),(1283,4612235516959112183844),(1285,68727664918636),(1288,1612349146651205687),(1290,2892057),(1296,56631627276333),(1299,262472003526792244405626601478),(1301,176480005865580),(1302,4612235516959917588512),(1306,96722035391356630511132681),(1308,175926222970911),(1309,140754602025055),(1312,169331569123381),(1315,2892105),(1316,1148557009912266936),(1318,1139514620110077996),(1320,1148557009912447166),(1321,10330568524683446263828),(1328,208915598762029),(1329,1139529466135158937),(1336,3481710),(1337,15638233191),(1338,454899300183744541),(1339,21475368985),(1340,24697086053),(1341,1827007),(1342,7248289817),(1344,1657505002644365337),(1345,2695278),(1346,423388948413997126),(1348,1603340847884836917),(1349,153935184896025),(1352,13135468948546837192740),(1355,29058670654),(1366,176479871082532),(1368,8389607525),(1369,1157556508693053598),(1374,1067421837338091552),(1378,25502392427),(1382,24696905775),(1384,99517413490845),(1386,7248289854),(1387,1523770),(1388,1459221259950268425),(1390,7969822189595405746312),(1391,175926222757905),(1392,193520221249623),(1396,153933775577108),(1398,153935990169620),(1399,1860056471669530677),(1410,127558718095469),(1411,68726724730905),(1414,10201276440),(1416,1153060608666935469),(1419,101167352037535),(1421,1603338098971156525),(1425,1153060608600219836),(1426,1139539363417718836),(1429,9335174018563144925248),(1430,163418362088262686699541307398),(1436,16644915404),(1438,128656552067116),(1439,1153060608666984621),(1440,140754602934335),(1442,14647012061240331747334),(1451,1031427680908894356),(1455,1153058408301502617),(1457,175926222970927),(1459,1878069770264682516),(1460,180325813108753),(1462,1148557009912176828),(1464,292763115253375001),(1466,99517413482653),(1473,169328347815956),(1474,824258248618221716),(1475,129757741424773),(1479,571992890763812909),(1483,1116992224263086229),(1490,119307481849884),(1491,828761848245592197),(1492,13208332681418425802787),(1493,12617969311017995509779),(1498,208915598639149),(1500,1878069767647240212),(1507,292768064196681748)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2468369 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9419c80d911f1 0xe5c36d852d064e 0x7ec27083b70cba 0x1b7404686cd061e) (w 0x197c25d859b0b42 0x1b4c13c83ad0daa 0x7ee37086950aa2 0x138c0d28b0508d5)) (q (w 0xa8436786d50cbe 0x1b3421186dd1006 0x140437086d3100a 0x1b3415084230dba) (w 0x1b940fd88051006 0x1a5437085510212 0x14a408789348213 0x1e842dc859911ca))) (q (q (w 0x1234256861f0c56 0x22c27182e10a12 0x1b741da810f83be 0x1b945af86cd0846) (w 0xeb436a865f0042 0x42437087af0d9e 0x2d020fdc6d30d2a 0x7ac3d285b70516)) (q (w 0xedc1e686b10306 0x22d41da860d09d6 0x94c37080210dca 0x2cf4271853e84cf) (w 0x9e637284eb0792 0x2db424380db0889 0x9e422984e70c7e 0x1b3413386dd1232)))) (q (q (q (w 0x1b4c01086e516be 0x1b3c1d681fb0dc6 0x1a5408486e10f5e 0x426126829481b7) (w 0x7ee01082310dc9 0x1b4c06d84d90aa2 0x9e62dc8a7684cf 0x104a0fdc1fb01b5)) (q (w 0x7ec369428b86d2 0x26a44b1832883f7 0x1ec44da81ab1156 0x6ae230878d106e) (w 0xc3e369813901b5 0x1b343c58ac50021 0xf0c1df86b100d2 0x16c43c687b1061e))) (q (q (w 0x197c369851114ee 0x99c37180db0daa 0xda4205430f83f6 0xc04225842e8653) (w 0x172a209c1ad086e 0x1e2c5628011077e 0x29dc2d8878d0f62 0x197c369841f8312)) (q (w 0x36c13386e30daa 0x14440fd44378d9a 0x17dc46b448784ce 0xf0c25bc7e30b6e) (w 0x1b4c0c482670dc6 0x87c21744cd81b6 0x1f1c36884f505c6 0x1b4c18786cf0012))))) (q (q (q (q (w 0x1b8421b84cd0d62 0x225c2ef421f81b6 0xafc15e8127033e 0xc741f985b2824f) (w 0x18fc09382e10a0a 0x1f1c02e84bb034a 0x11844f78ad71116 0x1334358821f0dba)) (q (w 0x99424386d30312 0x7ec18786cf086e 0x1b8406d82670dc6 0x36e2d2848a80bb) (w 0xef43e28ac503e1 0x57c01e412786a2 0x67e227831082bf 0x1e1a0fdc2ed050d))) (q (q (w 0x1e843c281e105d6 0xf0c42341e18f4e 0xdac2088334843f 0xd63e480350fbe) (w 0x233c40684bd0e69 0xf340698035072e 0xe444d08998806b 0x2034141873484cf)) (q (w 0x20ea15fc3cd072e 0x99c22987310376 0xc9c1e6805d0fbe 0xc760dd8408861f) (w 0xd4375830f057d 0x99e1e68266857f 0x31c133845b0e61 0x17401a86eb057e)))) (q (q (q (w 0x8b6232822c806b 0x6ec232843b0429 0x298c08683270e62 0x13a20ddc735075a) (w 0xa0c041872f0672 0x116c3988175021a 0x6ec39a869d0dd6 0xb5c37582d10e2a)) (q (w 0x99e232831c8377 0xd602e81bb0069 0x1cba022c33d0089 0x67c0d141bb92ea) (w 0x3419e808503ce 0x105420c87070666 0x62c149419f8012 0xbb40e6418b82f2))) (q (q (w 0xc84236832c857f 0xc7631e84e4861f 0x16ba023c0470529 0x1720f0cb6303c2) (w 0x114c232832d967e 0xd462918a76866b 0x11aa1b5c2e115a9 0xe4637386ed0cc6)) (q (w 0x1bac37a846106d5 0x1bac010823486d7 0x1baa1dec6fb0a1e 0x120c03d43f38042) (w 0xfac51d83d680f7 0x1acc2db81830bee 0x13b21ebca4d062e 0x1ec1db83d713a2)))))) (q (q (q (q (q (w 0x114c56a407b80ba 0xb8403d83d789d6 0x1bf4375864d0dd6 0xdac37d83bd07e6) (w 0x1aca03dc6f505c2 0xc7c56b818310d6 0x16e459283d705c6 0x294424684ad0c56)) (q (w 0xdae37e84450dd6 0x1bec1c8c4610721 0x13043758a7306d6 0xfcc37a807b0dce) (w 0xdae20086ea80f7 0xef437583910de9 0x237203dc07b0dea 0x2ac21c8c397076e))) (q (q (w 0xe4419388d90962 0x20dc49d86b3018e 0x12bc3798621074a 0x1fd41de84610dd6) (w 0x29f203dc6f500f6 0x1a5c37583bd08c2 0x1a5a1c8c6f500f6 0xce437943bd875a)) (q (w 0xfce182824287af 0x173a200c2310dd5 0x16c13cc85d04f2 0x10de37984118756) (w 0xda420585b514ed 0x10041c883ab086e 0x1d3c25643918dd6 0x6b40d8848d03aa)))) (q (q (q (w 0x1bcc25c84110803 0x1bac1c8805b067a 0x10061b484008723 0x8c637583910461) (w 0xdd40b18b690525 0x123417d87868723 0x1e843d38429084e 0xf9c51d84ac85f7)) (q (w 0xc3a205c5ef0c3e 0x12bc1df83b908ae 0x187c20589c9068a 0xce417d85730b8a) (w 0xfec0ef86f3074a 0xeb43d7807b0dce 0x104637d82310d2e 0x187c2058851095d))) (q (q (w 0xef611883bc8817 0x77c20583d705f5 0x10441de87f50dce 0x1bca17dc2310d2e) (w 0xbee17d83bd874a 0xbec1d683b500f5 0xe4217dc2310d2e 0x188c3d385c90446)) (q (w 0x291c5b443918c3e 0x2b342478a270656 0xf7419c8391095a 0xa8428043d587aa) (w 0x1a5c1d6807b0866 0x19ac37d43d78462 0x1bcc1ea82fb0a1e 0x198c32185f507ce))))) (q (q (q (q (w 0x1bca1f3c6eb0dda 0x1bac376866307aa 0xe5c19388fc87ab 0xedc1e186b3018e) (w 0x119c1ea8a848817 0x1bec1f3854b095e 0xf5619c82fb0a1e 0xe4403084c300b9)) (q (w 0x1bb4331840b07ba 0x1acc1dc83bf0672 0xedc32e88330786 0xe7c06c852c8723) (w 0x1b9c0e982a107cf 0x1ba41a284f50b8a 0x31c1cb8391064e 0xedc1e1865d0d66))) (q (q (w 0xbec28786fb0dd6 0x1a5c19c83ad00f6 0xf541eb86f30462 0x1ee1de83d70de6) (w 0xdaa118c3690825 0xbee37c807b80f6 0xfb21b5c3bf13b5 0x1d9a1c8c3dd02a2)) (q (w 0x62418a86c10a8e 0xf56124869c877b 0x18b43c080b30649 0xd6405c825b14a6) (w 0xf441d3870102fa 0x2b4439789f30d72 0x191429985f7071e 0xedc23084dd0c8e)))) (q (q (q (w 0x92434e866f02d6 0xe32124c73709a2 0x5ac124873106ce 0x23bc094815c8493) (w 0x924056425b858e 0x27ca124c16b04b6 0xa8c3e64325871e 0xf760b58ad087af)) (q (w 0x118443b83d70d25 0x102c1eb86a68817 0x102c1eb86ac8817 0x13d42a9831c8817) (w 0xc9434c441185c6 0x102c04686ad0822 0x92412d80ad076e 0x222192c3dd02d6))) (q (q (w 0x12dc3644089876e 0xc940c483b70112 0x5ac12d80ad07ba 0x13d405640898492) (w 0x96e1f887e88493 0x12aa116c1b30459 0x162c320886314c2 0x4c13885950f22)) (q (w 0xec0018001002a 0x95427c84aa8003 0x218a001c79b09a2 0x15fc002834d07d2) (w 0x59c1ef40058526 0x14009c06d099e 0x7ac5308003027a 0xa4c2bf800108e6))))))) (q (q (q (q (q (q (w 0xc5c18f81790076 0x1e6c010813c8007 0x6bc18b859511c2 0x112418f81790076) (w 0x1904010800280db 0x1432c82690f22 0x7342c5857f0002 0x7ac0d7806d0526)) (q (w 0xc7c0bc8449062e 0x30434f40018076 0xefc24e87430e06 0x96412b88810772) (w 0x2e0c13480b1002a 0x29c4321859514c2 0xc5c0d78b630482 0xec18f817114ee))) (q (q (w 0x1ee400140058096 0x42c5879b171e 0x11240d7800500da 0xe53080128003) (w 0x172002c24300b9 0xe9c45b40138112 0x1e6a00ac18901c6 0x70402e406d9402)) (q (w 0x3062348a068113 0x1dc40b3c0210e61 0x90e146827a8383 0x9c61a48ad90689) (w 0xa360be85f707dd 0x1a741e181830715 0x1d2a1a6cb0d064b 0x13b21eec4ef1646)))) (q (q (q (w 0x106218cc4ef0632 0xfa622984690cc2 0x102e35780210d39 0x172034c0690d25) (w 0xb9c2374007800e 0xb5616a805c8823 0x102a209c00913e5 0x1194048440b8a1e)) (q (w 0x1cec34d805d0123 0x1abc34f869305e2 0xf4c38d42f18042 0x114c28384eb086f) (w 0x17dc25684af091a 0x7ac2da85b70a96 0x414353443b8306 0x10ec34982f1079a))) (q (q (w 0x1aac20580210d5e 0x16e42fb852485e3 0x114c257862b0c52 0x84357838709d6) (w 0xbc434b88270746 0x1a5c03486ab0816 0x1a7401086af05e2 0x49e3d8812680d3)) (q (w 0x172178c2cb0631 0x38c36043198726 0x185c23a43878d26 0x56c2ff437786ee) (w 0x836106805c82b7 0x1720cdc17d0335 0x17a41cf43939062 0x98c08f80b3015e))))) (q (q (q (q (w 0x2ce169805c815f 0x17208fc2cd00b9 0x71402e41c98392 0x6fe0df805c838b) (w 0x172131c2c700b9 0x11fc02e42c7859e 0xb3e10e82dc859b 0x17215dc2bb00b9)) (q (w 0x1d402e42d38902 0x8e611c805c80eb 0x85a10dc21d0435 0x87410c4217843a) (w 0x73e10e81ce8433 0x17216cc2d900b9 0x11e402e407380e6 0x102e23d805c85bb))) (q (q (w 0x172222c21d0911 0x84c02e42118422 0x82e105805c8427 0x172021c04300b9) (w 0x23bc02e444f90ae 0x11be480805c88db 0x17223ac92700b9 0x8a402e4479924a)) (q (w 0x126024805c8453 0x172052c0a500b9 0x2dd402e447b925e 0x4ee09d805c88ff) (w 0x172030c06100b9 0xe0402e44818e76 0x120e2b5805c8703 0x172102c20500b9)))) (q (q (q (w 0x87407744878b0e 0x122642a805c81df 0x17225bc92d00b9 0xd9c02e44b9934e) (w 0x1216242805c86cf 0x17225ec7e100b9 0x162402e40338066 0x4a6094805c899b)) (q (w 0x17226dc55900b9 0xb402e401b8036 0x13765c3805c805b 0x172050c0a100b9) (w 0x2c4402e40ab8156 0xd610e803489cf 0x17210ec49b00b9 0x5ac02e43f387e6))) (q (q (w 0x5ae0df831280bb 0x126e26d81290019 0x3227cc71d0ed1 0x122413f8505838a) (w 0x158c3d987e28913 0x148e34c86b50e16 0x22a2292c71d0ecd 0x1ad421686c308c2)) (q (w 0xc543b3442d8166 0x14a638886ad0312 0x102c3a5453f8a1e 0xb5427784ed0aa3) (w 0x9f2294c53f0a52 0x33429d82a3043a 0x1544439421d8a52 0x139e16a850f09ce)))))) (q (q (q (q (q (w 0x2b5c24dc2630935 0x10b210ec21d0a53 0x10c413f8ad706d2 0x57419e81c509b6) (w 0x98c094442d801a 0x2b5c18a86c08a7f 0xf5c34981890a7e 0x10b40df847f0d6a)) (q (w 0x4b426c83bc885b 0x13440968522877b 0xda424387068a47 0xef429144878072) (w 0xef42a38698877b 0x6fc1eb83bd890e 0xef2291c42d043a 0x148c10e842d0a0a))) (q (q (w 0x87428283d6843b 0x3210ec5290a46 0xf5c4f980d50946 0x87610e805d053e) (w 0x1ab21dec1a70d25 0x1552216c7110a4a 0x34c24444a38cc2 0x4e41a645058166)) (q (w 0x87421683bd0786 0x27bc37f442d89ce 0xa342db45238786 0x6243368a770dfe) (w 0x12541e3428d8a46 0x223407e89530172 0x16bc2d987a70aba 0x1dbc3a2876714ee)))) (q (q (q (w 0x3f614681890d92 0x3f435683250d25 0x75424d8ad709ce 0x5740ca84cd0162) (w 0xa7c02e89f312fa 0x21da07ec21d085a 0x1ab434986a708c2 0x1d84291866c843b)) (q (w 0x8740c483a70ece 0x1744f984cd01fa 0x126c56b84e7085a 0x5ac1cb40fd8a0a) (w 0x3f406683ad07ae 0x9fa009c4e70026 0x3207ec0d5038a 0x5ae16a80fd089e))) (q (q (w 0xb540b5838f0971 0x25ac18a871282d7 0x126c02e876915ae 0x8429d86af0156) (w 0x4a456b40ab8026 0xa7409c86ae838b 0x1b2c1e185470e26 0x2ac13180b315ae)) (q (w 0x84009816b0efa 0xfa42e4875e8027 0x16c46b8b070be6 0xf0c1ea817d0756) (w 0x2ac28e81c08157 0x11fc39b86b907aa 0x27cc13a40ab8026 0xf5456b873902ba))))) (q (q (q (q (w 0x294a055c0ab0026 0x1cbc0be8185142a 0xf5439b87010786 0x25ac35c80b10e72) (w 0x2ac13187c708da 0x3f202ec05d0026 0x2ae006805d05aa 0x174055838f089d)) (q (w 0x17602e82d50972 0x2ae46b8a1515d1 0x156c3d888f30389 0x1ae44b587010222) (w 0x341ea87370282 0x4c05880d501a6 0x176244805d10e6 0x17602e838f0911))) (q (q (w 0x35a06ac4cd0e61 0x1cdc1ea86b902fa 0x98c16a80b315ae 0x1a4a009c01300ba) (w 0x120202ec6ad069a 0x84422840d7806a 0x1f2c223848a81fb 0x2a2a088c2550b4a)) (q (w 0x2ec5dc41418a66 0x16cc00081fc830b 0x9a42ca87910a5e 0xfdc3e54001835e) (w 0xab41df83b905fe 0xb9c4de84491096 0x163c3c885b30c82 0x1e6c0e2c4d104aa)))) (q (q (q (w 0xe2398002843b 0x1c4a073c0e703f5 0x158445941fb8e3a 0x9d605d883f0b2e) (w 0xc62146c47506ad 0xcf4118429d8112 0x1b2c01086b88633 0x172419b893e864b)) (q (w 0x1ae453b85b3081e 0xcde1de83250d26 0xda419e83010add 0xf1e29788ea871f) (w 0x1b0c52083e98b2a 0x16c1f443f780b6 0xf1e02d83c687d3 0x4dc02080e301f1))) (q (q (w 0xf1c2af80df0996 0x16c0eb85270b86 0xfa44da85810756 0x1041c381228083) (w 0x1ad41fb807a8083 0xbe206fc693066e 0x8b400941238c46 0x1b0c34980df070f)) (q (w 0x108c36440df866e 0x7ce0c481f2866f 0xe6400743c7836e 0x275402880b502b2) (w 0x1f6c5768349116e 0x62435d805b0756 0x16cc2e485770aba 0x1ae403d828114ee)))))))) (q (q (q (q (q (q (q (w 0x37c14f800f8d26 0x1b0c087838e81bf 0x1ad435d865b066e 0x1b2c151807b0542) (w 0x43e06f86b90042 0xe3c11382050491 0xa8c03d82a10d6a 0x56606f86b9021e)) (q (w 0x18e415084e30d69 0x37c151807b02b2 0x92621080ac840b 0x117c019801b0805) (w 0xcd4257862b0b32 0x56436182050492 0xa8435a810f09b2 0x8436582a300f6))) (q (q (w 0x11aa00dc0df0d72 0xa8435a86bb0cb6 0x1b2c00d850f0d92 0x43e06f86b90042) (w 0x114c217833d0601 0x1b0c25d82a1021e 0x1ec00d850f066e 0x1ae401086cb0546)) (q (w 0x2c14087415981be 0x1ad40ac84e3034a 0x143c19b86c30542 0x1ec35c80210d96) (w 0x6c25d80df0546 0x103a06fc1c70037 0x84365833d001e 0x37e13280df0d72)))) (q (q (q (w 0x6a40da853d0839 0x7843c6857705da 0x16cc0ef808b09c6 0x3c53b86b50b62) (w 0x1a4c13286bb0cb6 0x1272087c0df0d72 0x6d4072845708ce 0x138c2d1846b0352)) (q (w 0x2b2072c3a503be 0x21a40bc81599326 0x9c2074c0d901d2 0x18442e2863b06d6) (w 0x562102c3a513b2 0x7540ee837d0316 0x16f42ab80e9040a 0x153c28b85210a36))) (q (q (w 0x4f2074c1b50352 0x2b140b184ab0722 0x15242f783170892 0x17940e985b90f62) (w 0x2b20acc5e90bc2 0x3641358869038a 0xe9412c839f1756 0x7d44ec8572815b)) (q (w 0xdf443481d501b2 0x2b4074821d0d6e 0x135407286b502b2 0x1ae436083a50672) (w 0x6c35d865b09e6 0x43c07980df07f6 0xcdc36140ad864a 0x102056c4d9015a))))) (q (q (q (q (w 0x1aec32d805b034e 0x12ba020c6b50d26 0x37e23481070c42 0x396056807b0026) (w 0x1b0c056808d00f5 0x29f435c40e581ca 0x4c23480e50d26 0xc92056c0ad00f6)) (q (w 0x39605686c90a1e 0x6c041822d0d85 0x3943df86930026 0x18e4007804081d3) (w 0x39404186c30f5a 0x106074807b0036 0x5cc2e78989001d 0x1a4c36083bd00b6))) (q (q (w 0x29241d18041174a 0x3e05686c90036 0x3e00782c10081 0x3200dc0cd0911) (w 0x65c24e404189ba 0x39623d800c815b 0xf4414e82d30081 0x3e00786c681d3)) (q (w 0x7aa083c13515ad 0x15a43bd410f8302 0x29f209ac7390312 0x4c43be815988d2) (w 0x8d402741318026 0x4c43b883510efa 0x4c39c8135001e 0x7ec118404f8ef6)))) (q (q (q (w 0x1aba098c769067a 0x4d63bd804f011a 0x1abc15184d30f7d 0x1dec0098135009e) (w 0x34e069800e809f 0x4d635782350f5d 0x26320b1c2f90ee1 0x1e3409341818306)) (q (w 0x65e1d2837e824f 0x54409e82410959 0x188456f8317063e 0x1ce403381270b62) (w 0x13c37e87470d1e 0x13c54586fc80cf 0x110c012830e827b 0xce41d284af068a))) (q (q (w 0xa842198769095a 0x17242a5813d0d5e 0x16cc2da878d0aba 0x7ac1e083bb0b62) (w 0x1dec1fd804f0dfa 0x1abc27e82cc804b 0x94141807909d6 0xedc3bd804f0dfa)) (q (w 0x6dc5b88134804b 0x1bf43be80250ee2 0xe2a012c77b009e 0x1ce4012818311ee) (w 0x1dea012c71300ce 0x18c16c83cd08e2 0x19e007804f0dfa 0x12f209ac20b0345)))))) (q (q (q (q (q (w 0x107c3be413d85b2 0x3c3a3868f027a 0x18a0a8c04f0dfa 0x3c0a8877108ba) (w 0x3d2031c04f0dfa 0x13c37e805b0312 0x134406041518d5e 0x54403141a784aa)) (q (w 0x9439c80790d5e 0x18e0398036804b 0x3a03cc86d001d 0x77c15c415180c2) (w 0x77605d8496836b 0x7ee35784f90049 0x19a102c1270b61 0x29042ca854b02c6))) (q (q (w 0x13c37e8771004a 0x1bf43b8873914ea 0xa4a033c025009e 0x245c0f083fd05da) (w 0xb3428d842f03be 0x2fc05b81a50352 0x15dc3cc82690f86 0x16c42d987a10f1a)) (q (w 0x1a3c39c81eb0b5e 0x1bf401282530e8e 0x1ce20b1c77b009e 0x1df409385b103d6) (w 0x1bf43a3868f02c6 0xb840024127809e 0xed427a808b0e4e 0x1df439c85110002)))) (q (q (q (w 0x13c37e802504a6 0x19c3bd8127001e 0x4f41138318800b 0x1bf4093800f000a) (w 0x19c0128281009e 0x4c43b840058ef6 0x13c0ee86fc80cf 0xda411a87708117)) (q (w 0x6dc03341278ef6 0x77c113808b1226 0x131c28884d9024e 0x1435782a5098a) (w 0x1bf401282530502 0x7ea002c77b009e 0x19e002877b075a 0x2b1438b8b450021))) (q (q (w 0x1504472859d0f62 0x94c3a3868f04d2 0x13c37e812f004a 0xe441d8408b8ef6) (w 0x2b144308717047a 0x190447288db01f2 0x1e443d085610bee 0x38c129858f0b2e)) (q (w 0x3e4226808a81f3 0x13c37e87470d1e 0x1c9a045c02501c6 0x35c4368189062a) (w 0x2ec11940d7804a 0x1bf406b800f02fa 0xa0c01280e3009e 0xcf4033808b0efa))))) (q (q (q (q (w 0xe8c1d686af0ed2 0x1dec02786fd000a 0xfac0ad8490800b 0x1e842bb85f70572) (w 0x16cc2db88c7016e 0x7ac0c181810b5e 0x6bc1db83cd001e 0x13e063800e804b)) (q (w 0x19e1db83c3072e 0x1cc2045c0610019 0x22400640d78846 0x3e61b384dd071a) (w 0xf6c26b825504b5 0xf341e4824a824f 0x49c38a8033058e 0xb0a019c72f08aa))) (q (q (w 0x1fb40dd41278cfa 0x4be38a827705ea 0x4cc12f41318042 0x1cbc11283db074a) (w 0x18ac314858d0bee 0xd423282f9001e 0x13b201ac021036e 0x7940234133873a)) (q (w 0x8439a415b807a 0x6ee29587c282c7 0x7765208a710b29 0x1bea0efc4c30e6d) (w 0x12cc51541e58af6 0x4720fdc1bb063e 0x47615882b30402 0xa5414b81e902bd)))) (q (q (q (w 0x8061fc8ba882bf 0x119c13480ad084d 0x220425884cf017a 0x11342708b6709ca) (w 0x1142056c7b1158a 0x6bc060420b848a 0x8c616e84dc8183 0x2e12032c17500c9)) (q (w 0x53400742338906 0x8ce0668232829b 0x1f3211acb9704f9 0x6fe2418235037e) (w 0x8d63bc82371151 0x21411582110019 0x93c20a84dd0946 0x6fc1398163000a))) (q (q (w 0xb5456b82350036 0x1c3c39a801b04c6 0x21cc0e0401b8466 0x1c00741bf8eda) (w 0x134412a89b88383 0x8ae10984508423 0x72119c20d10cd 0x62c1d885390406)) (q (w 0xc7c0bc8449137a 0x80e10281ea803b 0x3a102c2c9001d 0x116400e4235823e) (w 0x7ac22482e70762 0xa1200ec31705ca 0xc8c27d423785c6 0x86610c82c4847b))))))) (q (q (q (q (q (q (w 0x21e1f08169010e 0x18da0b4c2eb10f1 0x5a407b8055057e 0x1e24144405584a6) (w 0x15612980f700aa 0x10a016c1c90059 0x184061856d08de 0xf240504043801e)) (q (w 0x143c09c86aa8143 0xcb41db8021000a 0x2841ab840b0702 0x143c21d40a1858e) (w 0x3de1d283ee8187 0x1412880c30d55 0x1c56b800f0042 0x1062003c0f30142))) (q (q (w 0x22418940a18712 0x16c13c84008187 0x1d9c1cb833d0746 0x22f409d87d082d3) (w 0x1d9c1d4818903a2 0x5a63bc81690162 0x4e60b483b70271 0x16c53b83ab1285)) (q (w 0x4e609c8169864e 0x4e609c83c70edd 0x61400780d10115 0x26344c985b115ae) (w 0x22e058818914ee 0x40c006804b00c5 0x3c1cb80610746 0x2d9c0c2855d076e)))) (q (q (q (w 0x16442d885b3034a 0x6244c6808b14ee 0x11a40fd406395ae 0xdc414641038312) (w 0x2ab451641858576 0x8a415e82e10f76 0xdc0d2818508a6 0x18540c9809b0146)) (q (w 0x1cc242814b00e2 0x1840c480f3001a 0x2ec007811f0466 0x40c010800515ae) (w 0x220201bc0630116 0x1744038c5b10f62 0x2af411c81a514ee 0x184109800d00e6))) (q (q (w 0xd5c1db8189023e 0x1c40dd409b8796 0xdc1db809b14ee 0x18c05d800f0312) (w 0x271420f403795ae 0x16bc2d982110aba 0xe5c1d18a770312 0x22c404884b076e)) (q (w 0xde09c8169006e 0xdc00384fd001d 0x18c1e6810480c7 0x25f43874071806e) (w 0xae407a81d500aa 0x143c3a186870552 0x2f4079826500e2 0x1e840d78591016a))))) (q (q (q (q (w 0xc7c2d985770b5e 0x840028037000e 0xf1c3b640558312 0x1e6c56b405580aa) (w 0xf3402a850f10d6 0x16c43c681af00c6 0x1401b8007063e 0x13da003c1890042)) (q (w 0x1a41ab8699004a 0x1428788b50d3e 0x13da01bc007012a 0x89c4bd843b0bae) (w 0xed43d788b509b2 0x1401b83ad0a1e 0x3a01bc007012a 0x143c01b813d0876))) (q (q (w 0xde0038095000a 0x8742ca83e50651 0x1a7c32b82690ba2 0x1ab426884e104aa) (w 0x16ba02ac007006e 0x62c103831f01b6 0xce44ec881280c7 0x18c35282e5074a)) (q (w 0x71413580a70152 0x6945a281a9085e 0xdd41a7858300aa 0x2b1443084530022) (w 0x1a7c32b87170f1e 0x1ab456b84d104aa 0x81a008c007006e 0x15fc05482b70222)))) (q (q (q (w 0x9a41498b450352 0x112420889bd04d6 0x16e42cc8055829e 0x4431d86470b4a) (w 0x195c56b825509a2 0x1c01b86ad0d3e 0xb6016800c8023 0x441558061045e)) (q (w 0xdc356834d00ba 0x12cc4fa4011800e 0x4401b86ad0002 0x13440604011800e) (w 0x18e56b825500bb 0x114c21780c30515 0x75414d848d094e 0x1e842a580990c6a))) (q (q (w 0xb8c18b85af0b6a 0x4ac0aa815a80e3 0xcc415080270236 0x12dc07e849f03de) (w 0x343838089090e 0x114c1db80670cba 0x2b5c26884df1096 0x152013c3ad018e)) (q (w 0x8442d284d104aa 0x16e42cc857d007e 0x14013863b0c8e 0x2b5c0088007012a) (w 0x14c1ae830e804f 0x21741bf8223095e 0xe942e786130c56 0x23fc08a403f8672)))))) (q (q (q (q (q (w 0xfc2dc831f02e2 0x14e19c83a5120a 0x12bc2df835d15b1 0x152c208885d06fe) (w 0x17a42f285b90a8a 0x10cc0298055874a 0x441fd83ad018e 0x1c44029c2a10ece)) (q (w 0xdc03880270d16 0x42013cad70022 0x14e01b868b00a6 0x75c0538b2d03c9) (w 0x1e842bb8237050e 0xc5c5e385af0b66 0x994029871105c6 0x2b5c12a812d000e))) (q (q (w 0xdc3a2868b004e 0x9c56b825500ba 0xdc4868710804f 0x14c234854280a7) (w 0x1c42029c78d0f62 0x15d431084c3036a 0x14280803700a6 0xb2029c007012a)) (q (w 0x44063805300c2 0xeb41f9402d804e 0x109425a87c280a7 0x187c31587a70b32) (w 0x10cc2ef848d095a 0x3b41be81d5060a 0xb402982a110d2 0x2540028011004e)))) (q (q (q (w 0x9e00883ad000e 0xdf403f81ed038d 0xb12005c00b0542 0xf421c824d019e) (w 0x3b41be83050942 0x2e150800b10d2 0x2c00681a11141 0xa84182837d10d2)) (q (w 0x12b40b0862a8017 0x3b42ef848d005b 0x9c002800f052e 0x1c04a80110542) (w 0x2c44c684cc80a7 0x14c14883ad0a5a 0x9c150800f0306 0x14e006819d0022))) (q (q (w 0x1d143b38a270225 0x74c3d881190d16 0xd5c2d785b106b2 0x114418d8495091e) (w 0x68c044840d005a 0x200c219800f0306 0x36458b8ab305c2 0xa54023808f0532)) (q (w 0xeb400687af00a6 0x4415080050016 0xdc0138007012a 0xce402a839e808f) (w 0xac202ac68b0ece 0x95426888f30f9e 0x1d9c1d2805480bb 0x36402381ff00ba))))) (q (q (q (q (w 0x14c14a829905c2 0xeb4219800f07f6 0x9c002800b15ae 0x1c04a82a1006e) (w 0x3dc3b3400b8022 0x16dc3d885f70232 0x177c170831b0b62 0xe34246802915ba)) (q (w 0xf440748077005a 0x197419980cb076e 0x1415083ad0016 0xdc0088007012a) (w 0x2e013800f0306 0x16e41dd803f081d 0x1d9c1d281eb0716 0x1c04a800507f6))) (q (q (w 0x9c0078183006e 0xe2a005c33d0016 0x461e18183074a 0x4439e867b0405) (w 0x2e013800f0016 0xa1c1d9846702a5 0x1344036887d0f1e 0x16943d0825305c6)) (q (w 0x23843c886410b1e 0x94c00185d08023 0x1e442d98b630c82 0x4c00d400391c2) (w 0x9e00381428037 0xe52016c0dd015d 0x143c0024037800e 0x11e1828004807f)))) (q (q (q (w 0x12029c3830009 0xc2c0024055861a 0x186184800480bb 0x12033c3070009) (w 0x1424002407186da 0x22e285800480ef 0x1204ac5070009 0xf2c00740058a1a)) (q (w 0x1d603a800e8133 0x3a04dc2d7001d 0xf3400740a785a2 0x2f60c7800e815f) (w 0x3a060c0d1001d 0x634007407380e6 0x31e16c800e8187 0x3a059c0b3001d))) (q (q (w 0x4b41e8400f828e 0x33e09681908197 0x27a068c12d059d 0xe74278409f825a) (w 0x29ec04a40db815e 0x24e40fb40e980ee 0x16c19e831103aa 0x24dc3eb41038d3a)) (q (w 0x6b40ea848d051e 0x1c415a41058362 0x26542bc80368223 0xb7c0a24037835e) (w 0x182c0db8a110e02 0x76403541138aea 0x7d40dc817d076e 0x14c4229846309d6))))))))) (q (q (q (q (q (q (q (q (w 0xb6c2cb808f0c06 0x41c01e80bb04aa 0x11c02e869d0e2a 0x5bc48b870105be) (w 0x253404a807705c2 0x19bc089848d0926 0x15d42ce81b70e52 0x23e06384f080d7)) (q (w 0x44e057845308ca 0x31c05382150e29 0x2bc22a8b2a823f 0x2a243038599023e) (w 0x47c278839d0226 0x2a243038599015e 0xcc4a641138226 0x10143c68107066a))) (q (q (w 0x6dc089806b106e 0x5f4055403387e2 0xcc04e869c8157 0xb1c22984f1076e) (w 0x20dc08384051636 0xfc4089806b0f1a 0x25340994033836e 0x9d422d80c700d7)) (q (w 0xc9c133409d81e6 0x2bc02780c7072e 0x15fc30c4107875a 0x76c10484a90227) (w 0x27c15c82210556 0x14bc132846513ae 0x1e744d4854b0b16 0x27e0db8a410b2a)))) (q (q (q (w 0x1dc228816f048d 0x13ac3a98071012a 0x41c04f82c7073a 0xa0452085950f3a) (w 0x2534019809d0d3a 0x76c0898208813b 0x253c11084a9023a 0xb844eb82b906be)) (q (w 0x14bc2c5879d0a96 0x163c2ca80770b4a 0x1f04220844b00de 0x1ac057875308a6) (w 0x6dc04e84ef09da 0x2534394866f0066 0x1c7434e403384a6 0x5d41d680830e5e))) (q (q (w 0x25340198731021a 0x1cbc38e851e8067 0xcc17d83d5021a 0x12a424680e880df) (w 0x25442bb8623129a 0x4c077846507aa 0x1bc398803305f6 0xb7c22d806a8067)) (q (w 0x31a035c0330e02 0x1ac01b806f8336 0xb7c34e8731036e 0x31a01bc0330e02) (w 0x13a42e783930282 0x20c397833902e6 0x2534375803702ea 0x1c0416f869d00b6))))) (q (q (q (q (w 0xa7c1c240378066 0x12341e9809480d7 0x1ac0ea84290606 0x5cc2e281d30f4e) (w 0x1a7402d80830672 0xa7c39788270746 0x25f41d7810280d7 0x1cc40778a7308ca)) (q (w 0x4c14f87a900d6 0xcc38082df006e 0xe1c1ea4033929a 0x147a035c731006f) (w 0x1ac086872f113e 0xda4032406b8066 0xe02032c06b0dd6 0x8b40578715073a))) (q (q (w 0x1ac37582750fba 0x4ba041c72f0066 0xd425d839d065a 0xcc041869d04de) (w 0x1ac37580650e62 0x9c05540838e02 0x2bba013c3b7015e 0x254c0fc81e307ea)) (q (w 0x1584297815705ee 0x163c2cb85950fda 0xeac02d81b704da 0x23a04ec4d704aa) (w 0xe0438a809d0176 0x1943988033004e 0x1a74140806b0dd6 0x8b41ce808305be)))) (q (q (q (w 0x1cc404182df0d3a 0x5f445d402780ca 0x36c1d5805b0176 0x1cc40db822d00de) (w 0x1be03586eb00ca 0xb1c094833d0861 0xb7c01a87010262 0x1ac375806f0d3a)) (q (w 0xcc01380650e62 0x1c02013c03302ca 0x1cbc1d6869d0e3a 0x27642e2893e8067) (w 0xce41d6869d0746 0x24fc34e40358e5e 0x1963978339075a 0x19603284951505))) (q (q (w 0x1c5a035c0470009 0x81a037c5c70f62 0xabc159826106aa 0xf4c035871509a2) (w 0x16ac447812505fa 0x15c0c385650b0a 0x19bc03783b105fe 0xcc140889f0e52)) (q (w 0x169403280dd01c2 0x74c48285c70f62 0xce42e287a70446 0x17242f9821f0e5e) (w 0x1a7401387370746 0x1724311891f075a 0xeb434e8035127e 0xe2019c72f0672)))))) (q (q (q (q (q (w 0x23ac0fe8731034a 0xeb434e805b0066 0x9c53c8736806b 0xcf448f81ac80af) (w 0xcc02b873106d2 0x77c49b899480af 0xe428f81c90dd6 0xeb434e80270666)) (q (w 0x1d6c0d840658066 0x1be19e803306d2 0x19603780651059 0x1c0417484bf12f9) (w 0x5dc0ea8137091a 0xd2c2528023016a 0x188407f810103f2 0x6ac2ad85750b8e))) (q (q (w 0x1ca433781b712ca 0x1184019833d0746 0x9c39b80650e62 0x8e1d6869d00b6) (w 0x4fa019c0d30485 0xbec00981df0366 0x1cc41d6869d0046 0xca011c02700ca)) (q (w 0xd2019c3550232 0x256431583270afa 0x1a7402d83a300ae 0x1943984035875a) (w 0x9c39b803508c2 0x77c3918622806b 0xd417d8013053e 0x8c071870100b6)))) (q (q (q (w 0xe8c1d6872f0d3a 0x25e44a84023804e 0x18ac4ac857d064e 0xf540ef805b0756) (w 0x4c013873708d2 0xd601b873106d2 0xf5201bc14907a9 0x9c39b8469160e)) (q (w 0xdc38040578026 0xd402b80d30826 0x15e5108700806f 0x190402b829f0065) (w 0xdc39889ff0c02 0x4c0138737006a 0xcc21186ea8067 0xe5a01ac0270e6e))) (q (q (w 0x134266403781f2 0x1cc401184c9006e 0xc9c0138737006a 0xd406a403786b6) (w 0x11c03b4057809a 0xb12032c48d0926 0x83c34e406f84ba 0xcc37580b1035e)) (q (w 0xf0c264408380ae 0x1cdc02b8083009e 0x132439b4057804e 0x9c39b83bf004e) (w 0x12342688a0a8107 0xd9c0a880fd0e2a 0xe5c199800d1332 0x1cc401183b7078a))))) (q (q (q (q (w 0x1cdc2338359006a 0x20e0418057004e 0x20c1b2864309c9 0xdc013873708ce) (w 0xdc1b188dc806f 0xde013873708ce 0x12dc07e824d03dd 0xd9c0248231001a)) (q (w 0x1c0411380350e62 0xf9a041c0330dd6 0x74c31181df0462 0x16fc13885c50b92) (w 0xce41d284d503e2 0x1ca404182a10e5e 0x1cc401387370046 0x110402b8037006a))) (q (q (w 0xce41d483468107 0x1064193872f011f 0x1cc402d899506ce 0xcc375869d006a) (w 0x1724323857d0106 0x2654024409d8c82 0x1bac34e80350e62 0x191c2be80830066)) (q (w 0x14424e4049813a 0x2b422683e30fee 0x1664299839b032a 0x171c00681d30f4e) (w 0xccc04785c50b9e 0xce402d8441064e 0x2ed407c40518752 0x9c39b8397076e)))) (q (q (q (w 0x15c01a87310046 0x23c028872e811f 0x19bc041869d0092 0x1bac01387370e52) (w 0xdc01a87310066 0xd43838730806f 0x132405280408093 0xe5c1db899906de)) (q (w 0x8c01387370092 0xdc02b80350e62 0xd601a8730806f 0x3419e843d0601) (w 0x10601b8369085e 0x104024c44b09fd 0xd4199803706d2 0x35a01ac0350e0e))) (q (q (w 0x35a020c04d0072 0x1cdc01986eb0462 0xe5c04c8999004e 0x77a026c0350046) (w 0x11a427286430a96 0xe5c0138737076e 0x13602680350046 0x146398846111b9)) (q (w 0x1cdc065836f0516 0xe5c1db8037004e 0x13602680350046 0x34264829d00a1) (w 0x8c1cb83b7009a 0x10401a80270e6e 0xcc3758037006a 0x1cd4011c0270e6e))))))) (q (q (q (q (q (q (w 0xce0f48216804f 0xd63c886011521 0x122201bc20504fd 0xaf2020c0d30166) (w 0x82c188404d841a 0xbcc392405180e2 0x53403985d280af 0x136033804c80e7)) (q (w 0x27d4033c0130ed9 0x9ec04d876f09a2 0x17c456b80d30546 0x1740af408384ca) (w 0x1db2047c0bd007a 0x16a435340838106 0x134403384690106 0x9fc0d281f2813b))) (q (q (w 0x34c04e8ad7040a 0x6fa041c0830d4e 0x20c3b7809b015e 0x27602382968107) (w 0x1db414f863307ad 0x1dc0b683ae813f 0xa7c14a803f0f52 0x8840ff806e8157)) (q (w 0x11a408c86470b1a 0x694055876f01a2 0x174c0648ba704f6 0xb8447480ed013e) (w 0x8404181830636 0x1be3b6829f00ce 0x1ec408c826f0edd 0x20c033806f0b62)))) (q (q (q (w 0xe2a037c76d053e 0x1dbc01f84af10a2 0x1db401083a70232 0x152c041817b00ce) (w 0xc7c2d885b50f62 0x20c03786a702f6 0x584323406f8ec2 0x9bc3b7809f8232)) (q (w 0x19c3b680830546 0x1dc17084988157 0x1dbc23483ff091a 0x5ec18f85b50a96) (w 0xbbc04a40ad81c6 0xb2c178806107c2 0x1c2c44d8ad7015a 0x19c05586a700de))) (q (q (w 0x1dba030c0210106 0x1d82037c03f0232 0x16c43d8806f00c2 0x2ac353817b063e) (w 0x19c3b680210106 0x1d40a640618e62 0x114c11540678132 0x13ac21b809480df)) (q (w 0x12bc2568453091a 0x16d42db854b0bee 0x1db401f818303d6 0x1d60e087310042) (w 0x1e6010803f00f1 0x152c0128567095d 0x1ebc385873f0b6a 0x1bd400386a700ea))))) (q (q (q (q (w 0x843b6803f00c2 0xb8c38f40258e62 0x940f5831700f2 0x1c35387af0e16) (w 0x8401f80610dea 0x1ca012c7310eda 0x3042e94073846a 0x1c4037407380e6)) (q (w 0x94c488842b063a 0x943b782a10e16 0x1a9c1ab8213046a 0x18437a8731000e) (w 0x11c23c406f876e 0x1bc08a812700eb 0x5441ab80730426 0xeb4027823500ce))) (q (q (w 0x1bd439880070d4e 0x54c31b406f80c2 0x1e842d2846710c2 0x2a5c2d788a90c8e) (w 0xa8438582e30efe 0x1cc400386a70e7e 0x134403086f504aa 0xdca039c0250ede)) (q (w 0x6a414980a90afe 0x53c224823d137a 0x191c22085a50b72 0x144c03683570c76) (w 0x19fc1db80991096 0x1bd412a87310e7e 0x1dbc38f84d100c2 0xc4007406d804a)))) (q (q (q (w 0x4542c9806d072e 0xeb4037871f00e6 0x1cc400386a7009e 0x132018c0610dea) (w 0x2f4061803d046a 0x1c3538031009b 0x1be03086f50e62 0x6942e981d50269)) (q (w 0xb8c008802b0f46 0x1dbc39f870b01e2 0x1a9c0278397004a 0x18437a8731000e) (w 0x17408480048023 0xeb403683e10022 0xf4037871f00e6 0xc40b880bd0186))) (q (q (w 0x1bd439880070d4e 0x1cc4010876d00c2 0xe0d78002800b 0x18437a873f0cfe) (w 0x1cc400280250ede 0xf8403540118e16 0x27450580ed091a 0x69c000871f0966)) (q (w 0x943b782a108d2 0x1a9c00281af0022 0x1db403086f5000e 0x80a002c1670e62) (w 0x1dbc00287310cfe 0x1cfc03086f5004a 0x46095800e800b 0xbea012c09b09dd)))))) (q (q (q (q (q (w 0x10437d402b8082 0xf621182fa8063 0x17613184db01c9 0x186009801b0d55) (w 0x2ce2035c07100ed 0x8d4026807500ce 0xf4002404d809e 0x1406f8060807b)) (q (w 0xcac1bc403d807a 0x772033cae1074a 0x2d8c156861d0676 0x28e422484e31352) (w 0x16543ce81b70d16 0x1c4452087910b66 0x11e4021406d8df6 0x7f2021c627046a))) (q (q (w 0x1e4429785b3146a 0x13c02180c50b2a 0x1415083ad036e 0xd041cf40438ef2) (w 0x101c06c87670686 0x74c3c68837022e 0x16bc2d880b10096 0x60c0f58591118e)) (q (w 0x1462025c1b70d5a 0xc5c18f87d702f2 0xd42d986230892 0x12c02184650122) (w 0x1a2c3bc83ad0542 0x1bec0db86ad0e8a 0x10e002806d0502 0x812025c0570c99)))) (q (q (q (w 0x1de429d804b021e 0x7c1db80668097 0x894204835f001e 0x17dc014805f012e) (w 0x18a408d858d106e 0xbe4047862b0c42 0x81456b812b14e6 0x14ec1d681b30e8a)) (q (w 0x1de423288050546 0x140258b850242 0x1fc10c400f819a 0x32c067825d06a6) (w 0xc4c01483970236 0x3443138633039e 0x4845c28767001e 0x14ec1d682a30096))) (q (q (w 0x33400280610ef2 0xf435680270086 0xd44003802a801f 0x7e0078027000a) (w 0xf0c0c4866d0009 0x7e0078027003e 0x8b439b80070061 0xa600f800f000a)) (q (w 0x1c37d80130ef1 0x43c00f800f0e6e 0x1400f87370052 0x8fc1ec81cc801f) (w 0x2044256834307da 0xc8412b8659093a 0x1ef44d4853708c6 0xd42a585f7080e))))) (q (q (q (q (w 0xec3c688370aee 0x16d42db80b7017e 0x164446385b10b66 0xbec0db818303d6) (w 0x3c01381c1000a 0xd4091401f80c2 0x7c17d81b308ca 0x14d40824029800a)) (q (w 0x10fc19e82f90c56 0x20438780050366 0x2bc012803f0d56 0x3c0148265003e) (w 0x940878004804b 0xbea00fc027003e 0x3c013800702d6 0x7c002822d003e))) (q (q (w 0x3e07b8764800b 0x9a00fc1730ecd 0x1600280218042 0x664002402587f6) (w 0x167a015c0d30053 0x3aa018c00501a6 0x9f405880fb0aba 0x1cd4018805b02f6)) (q (w 0x69443a88b8806b 0x5ec0bf805b006a 0x1cd438782a70062 0x442018c0f305f6) (w 0x10543838051067e 0x18201ac0050832 0xa201dc2fb0062 0x163400e8ad7040a)))) (q (q (q (w 0xf0c1df83b90b72 0x7626184c90c56 0x33401d86870e6a 0xc601882fb0d56) (w 0x1420c80510e0d 0xc601887788077 0x1201ec41b0009 0xccc0024043882a)) (q (w 0x15e19780048097 0x1202fc47d0009 0x72c00240678386 0x1be20b800480db) (w 0x12039c4770009 0x1f6400240759342 0x1e6052800480ef 0x1203fc7070009))) (q (q (w 0x1fc400240819146 0x2600480048107 0x1201cc0390009 0x10bc002408f86d2) (w 0x23604680048123 0x1204ac3cf0009 0x67c00240978a06 0x276012830e8133)) (q (w 0x6f2052c3dd0009 0x22400240a9804a 0x2ae01283768113 0x12056c13b0009) (w 0x9413840af89ba 0x2c61278004804b 0x12059cb570009 0x284002400b8016)))))))) (q (q (q (q (q (q (w 0x286033800c800b 0x1b6025806d00dd 0x1e4037c4b706ad 0x2540508b84816b) (w 0x1f40084095819a 0x7405680988023 0x760ae86870e6a 0xad402980710435)) (q (w 0x14e06980b3040a 0x16d42a58045094d 0x1aac23480530fc6 0x79c0d180b50e6a) (w 0x254010801d00ce 0x7601882fb0ef2 0x24402b80490889 0x28404780130072))) (q (q (w 0x1ec018c08f00da 0x12c006401d803a 0x116044800c8073 0x12635580070e69) (w 0x2c03d4053803a 0xd5a011c0230017 0x1d9202bc05f00e6 0x1c3c02d8735002a)) (q (w 0x22403740158d56 0x262033c07903ce 0x19c006405780ae 0x14a006c0ad015e) (w 0x15c17d40538e86 0xd5a033c01500a6 0x1c013406d80be 0x54029806900ce)))) (q (q (q (w 0x1c0188022800f 0xfc04b84c0802b 0x23c00a80210046 0x11401a4007800e) (w 0x560b180b1015e 0x1c3a00ec7430039 0x1a1c3a187790006 0xe00e8015004e)) (q (w 0x3b421a4031801a 0x1ac04583e1010e 0x58c00380470a2a 0x1de2001c0310006) (w 0xc400e800300c6 0x3600680148007 0x56278807500d9 0xea00ec07300a1))) (q (q (w 0x741ab800900be 0x1fc1cb4009867a 0xad414a80710216 0xc600381e7086a) (w 0x1c422880330621 0xd602b80028067 0x15dc07384910571 0x16cc05b80f50f42)) (q (w 0x7ac0c081830b5e 0xb8c049403b84a6 0x1cd401d80a715ae 0xcf400e867909e2) (w 0x94c0b180770eca 0x1d0c006800305f6 0x58c004401d8e1e 0x26aa004c01d0006))))) (q (q (q (q (w 0x12bc25683ed08b2 0x152c2fb83c100b2 0x16dc1c580f50aee 0x7ac0c185b30b6a) (w 0x2aca00ec3a5035e 0x79c018831100aa 0x29c2758007009e 0xcf40b18735003a)) (q (w 0x1d0c3b2803505f6 0x1dc278800d0d0e 0x42018c0090006 0x2ce2008c37b0146) (w 0xbc00883710066 0x20d4041804b000a 0x29c003804f0062 0xcf40b18735003a))) (q (q (w 0x1d0c3b2803505f6 0x1dc278800d0d0e 0x742b880030012 0x1d0c34384d90e6a) (w 0x3400182fb0eca 0x8a001c009006a 0x1c001808f100a 0x1619c80248007)) (q (w 0x2e12003c0890085 0x34c01b40098102 0x4604d802a801b 0xbea00ac0a70029) (w 0x2e013800b0092 0xae010804700ba 0x157410080b90151 0x16bc2d988c70f4e)))) (q (q (q (w 0xac56b802d0fc6 0xce41d4871d0e1e 0x1040bd805b0eca 0x4c03086870e86) (w 0xc0058265004e 0xae01381590027 0xc7c2d985c9003d 0xac001805b0312)) (q (w 0x7e013800b0022 0x15dc2e4854b1501 0x7c3f185b30b6a 0x27200fc003004e) (w 0x21740cb82230032 0x13941dc86a50672 0x1e9c3d885c90e2e 0x12bc30f86210c46))) (q (q (w 0xc00f801308d2 0xb2c27a869a8027 0xfc03480a50d32 0x1aac00580270042) (w 0x2c34009400b8006 0x2e00f800b0d5a 0x92002c0050005 0xf7c2df85b30b92)) (q (w 0x4e562871703e2 0x2eac00b82010a35 0x9ac470885d0526 0x16e42cc85c90892) (w 0x191c32081d30f4e 0x13541d080130c76 0xc19c81e104a6 0x1c01c4013874a)))))) (q (q (q (q (w 0x237c0d28453007a 0x13456b84d1043a 0x1d9404280130e1e 0xbec3a186870042) (w 0x1e00580030e6a 0x282c387806515ad 0x11a411381a70966 0x136428a81af0002)) (q (w 0x1a000c0030e6a 0x1cd417d80010406 0x32000c7430d0e 0x1cd427a8ad70102) (w 0x2400540078006 0x1c3c04f80068013 0x33439a801b0012 0x8a000c00b0002))) (q (q (w 0x2aa003c00b011a 0x3c24783610776 0x152c2fb84ad095e 0x60c0f585b50b6e) (w 0x1de43a187350382 0x3600180070002 0x152c002823b095d 0x165c2ca85bf0a9a)) (q (w 0xce41d288af0822 0x2b5c457882f0006 0x1a1c2b88765002a 0x3417d80010ef2) (w 0x1d92002c0070e6a 0x1d0c0068005003a 0x1c17d87350d0e 0x43bc8011000b)))) (q (w 0x43bc400d800e 0xb2c0144001800e 0x24387882115ae 0x3400087350306) (w 0xc0038005019a 0x16 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h24 h28 h30 h36 h48 h52 h56 h58 h59 h60 h64 h73 h96 h100 h105 h107 h109
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2468369 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1025,Z2560,Z3778⟩,⟨(R u71 Z322 71),Z1341,Z2798,Z3928⟩,⟨(R Z571 u28 28),Z1590,(R (R Z3234 u59 59) u64 64),(R Z4035 u96 96)⟩,⟨(R u48 Z773 48),(R u101 (R u71 Z2000 71) 101),Z3521,(R u48 Z773 48)⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1098 u24 24) u30 30),Z2613,Z3827⟩,⟨(R u71 Z368 71),Z1430,Z2850,Z3949⟩,⟨Z609,(R u37 (R u1 Z1666 1) 37),Z3323,Z4060⟩,⟨(R u65 Z849 65),(R Z2195 u59 59),Z3577,(R u65 Z849 65)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1149 7),Z2700,Z3876⟩,⟨(R Z462 u42 42),(R Z1497 u125 125),(R (R Z3099 u122 122) u123 123),(R Z3972 u107 107)⟩,⟨Z692,(R u36 Z1822 36),Z3385,Z4093⟩,⟨Z897,(R u48 Z2344 48),Z3645,Z897⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R u57 Z1253 57),(R u56 Z2764 56),Z3902⟩,⟨Z500,Z1553,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4014 u60 60)⟩,⟨(R u71 Z739 71),(R u37 Z1913 37),Z3437,(R Z4141 u107 107)⟩,⟨Z935,(R (R (R Z2430 u107 107) u109 109) u112 112),Z3718,Z935⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1049 u5 5),(R (R Z2567 u52 52) u58 58),Z3784⟩,⟨(R u71 Z331 71),(R (R Z1365 u28 28) u59 59),(R Z2803 u120 120),(R Z3934 u60 60)⟩,⟨Z581,Z1595,(R (R Z3259 u123 123) u125 125),(R Z4042 u107 107)⟩,⟨(R u48 Z777 48),(R u106 (R u105 Z2145 105) 106),Z3530,(R u48 Z777 48)⟩⟩,⟨⟨(R u65 Z64 65),Z1109,(R (R Z2619 u52 52) u59 59),Z3831⟩,⟨(R u1 Z392 1),(R (R Z1446 u84 84) u96 96),(R u56 (R (R (R Z2882 u24 24) u40 40) u52 52) 56),Z3955⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R u36 Z1724 36),Z3328,(R Z4065 u96 96)⟩,⟨(R u20 Z866 20),(R u36 Z2232 36),Z3610,(R u20 Z866 20)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1171 71),Z2722,Z3880⟩,⟨Z480,Z1532,(R Z3103 u123 123),Z3978⟩,⟨Z701,(R (R (R u36 Z1843 36) u40 40) u52 52),Z3395,(R Z4116 u107 107)⟩,⟨Z909,(R u106 Z2372 106),Z3654,Z909⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u56 Z2768 56),Z3906⟩,⟨Z514,Z1557,Z3200,Z4018⟩,⟨(R u71 Z746 71),(R u101 Z1936 101),Z3458,(R Z4146 u107 107)⟩,⟨Z961,(R (R u48 Z2458 48) u64 64),Z3724,Z961⟩⟩⟩,⟨⟨⟨Z35,Z1056,Z2586,Z3791⟩,⟨(R u7 Z335 7),Z1384,(R u56 Z2808 56),Z3938⟩,⟨Z593,(R Z1603 u96 96),(R (R (R Z3314 u96 96) u112 112) u120 120),Z4048⟩,⟨(R (R Z808 u96 96) u112 112),(R u106 (R u105 Z2152 105) 106),Z3564,(R (R Z808 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z68 65),Z1121,(R (R Z2642 u113 113) u123 123),Z3837⟩,⟨Z440,(R Z1469 u30 30),(R u57 Z2923 57),Z3961⟩,⟨Z665,(R u106 Z1756 106),Z3337,(R Z4073 u96 96)⟩,⟨(R u20 Z876 20),(R u37 Z2278 37),Z3615,(R u20 Z876 20)⟩⟩,⟨⟨(R u36 Z156 36),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z2748 u113 113) u125 125),Z3884⟩,⟨(R u106 Z484 106),Z1536,(R u57 Z3112 57),Z4001⟩,⟨(R u7 Z713 7),(R u101 Z1889 101),Z3417,Z4122⟩,⟨(R Z914 u84 84),(R (R Z2379 u109 109) u112 112),Z3661,(R Z914 u84 84)⟩⟩,⟨⟨Z287,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2772,(R Z3910 u96 96)⟩,⟨(R (R Z545 u73 73) u107 107),Z1562,(R (R Z3209 u122 122) u125 125),Z4024⟩,⟨Z758,Z1957,Z3501,Z4157⟩,⟨(R u20 Z973 20),(R u57 Z2490 57),Z3759,(R u20 Z973 20)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1072 u69 69),(R (R Z2592 u113 113) u122 122),Z3820⟩,⟨(R u71 Z362 71),(R (R Z1391 u89 89) u123 123),Z2817,Z3943⟩,⟨Z597,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3318,Z4054⟩,⟨(R u1 Z819 1),Z2188,Z3570,(R u1 Z819 1)⟩⟩,⟨⟨Z88,Z1127,Z2675,Z3868⟩,⟨Z451,Z1475,Z3095,(R Z3965 u96 96)⟩,⟨(R Z678 u30 30),(R u36 Z1773 36),Z3373,(R Z4078 u96 96)⟩,⟨(R u20 Z880 20),(R u48 Z2332 48),Z3619,(R u20 Z880 20)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u57 Z1245 57),(R u56 Z2757 56),Z3896⟩,⟨Z493,Z1546,Z3158,Z4007⟩,⟨(R u7 Z723 7),Z1905,Z3432,Z4128⟩,⟨(R u20 Z921 20),(R u48 Z2386 48),Z3668,(R u20 Z921 20)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1336 u89 89) u122 122),Z2786,Z3920⟩,⟨Z551,Z1571,Z3227,(R Z4031 u60 60)⟩,⟨(R u48 Z768 48),(R u37 (R u7 Z1974 7) 37),Z3512,(R Z4165 u60 60)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R u57 Z2503 57),Z3763,(R (R (R u20 Z994 20) u28 28) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1032,(R (R Z2562 u52 52) u58 58),Z3780⟩,⟨(R u71 Z327 71),Z1358,Z2799,Z3929⟩,⟨(R Z572 u28 28),Z1591,(R (R Z3236 u59 59) u64 64),Z4036⟩,⟨(R u48 Z774 48),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3524,(R u48 Z774 48)⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1100 u24 24) u30 30),(R (R Z2615 u52 52) u59 59),Z3828⟩,⟨(R u71 Z369 71),Z1436,(R Z2856 u120 120),Z3950⟩,⟨Z615,(R u37 (R u1 Z1672 1) 37),Z3324,(R Z4062 u60 60)⟩,⟨(R (R Z859 u89 89) u113 113),Z2223,Z3579,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1163 71),(R u37 Z2703 37),Z3877⟩,⟨Z477,(R (R Z1498 u89 89) u125 125),(R (R Z3100 u122 122) u123 123),Z3974⟩,⟨Z694,(R u36 Z1833 36),Z3386,(R Z4097 u60 60)⟩,⟨Z899,(R u48 Z2345 48),Z3651,Z899⟩⟩,⟨⟨Z247,(R u57 Z1254 57),(R u56 Z2765 56),Z3903⟩,⟨Z503,Z1554,(R (R Z3183 u30 30) u58 58),Z4015⟩,⟨(R u71 Z740 71),(R u37 Z1914 37),Z3439,(R Z4142 u107 107)⟩,⟨Z943,(R u48 Z2439 48),Z3719,Z943⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1050,Z2579,Z3786⟩,⟨(R u71 Z332 71),(R (R Z1366 u28 28) u59 59),(R Z2805 u120 120),Z3935⟩,⟨Z582,Z1597,(R (R Z3260 u123 123) u125 125),Z4044⟩,⟨(R u48 Z778 48),(R u106 (R u105 Z2147 105) 106),Z3531,(R u48 Z778 48)⟩⟩,⟨⟨(R u65 Z65 65),Z1112,Z2627,Z3832⟩,⟨(R u1 Z398 1),Z1447,(R (R u56 (R (R Z2883 u24 24) u40 40) 56) u64 64),(R Z3957 u60 60)⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R u36 Z1728 36),Z3331,(R Z4068 u96 96)⟩,⟨(R u20 Z868 20),(R u48 (R u36 Z2241 36) 48),Z3612,(R u20 Z868 20)⟩⟩,⟨⟨Z141,(R u71 Z1172 71),(R u101 Z2729 101),Z3881⟩,⟨(R u106 Z481 106),Z1533,(R u57 Z3106 57),Z3979⟩,⟨Z703,(R (R (R u36 Z1844 36) u40 40) u52 52),Z3397,(R Z4117 u107 107)⟩,⟨Z910,(R u106 Z2373 106),Z3656,Z910⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u56 Z2769 56),Z3907⟩,⟨Z519,Z1558,(R (R Z3205 u122 122) u125 125),(R Z4019 u96 96)⟩,⟨(R u71 Z748 71),(R u101 Z1937 101),Z3488,Z4153⟩,⟨(R Z964 u84 84),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3746,(R Z964 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1058,(R (R Z2588 u113 113) u122 122),Z3792⟩,⟨(R u7 Z339 7),(R Z1388 u89 89),(R u56 Z2811 56),Z3939⟩,⟨Z594,(R Z1604 u96 96),(R (R (R Z3315 u96 96) u112 112) u120 120),Z4049⟩,⟨(R (R Z809 u96 96) u112 112),(R u106 Z2154 106),Z3566,(R (R Z809 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z69 65),Z1123,(R Z2643 u113 113),Z3854⟩,⟨Z441,(R Z1470 u30 30),(R u57 Z2925 57),Z3962⟩,⟨Z667,(R u106 Z1758 106),Z3339,(R Z4074 u96 96)⟩,⟨(R u20 Z877 20),(R u37 Z2285 37),Z3616,(R u20 Z877 20)⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R u57 Z1239 57),Z2753,Z3885⟩,⟨(R u106 Z485 106),Z1543,(R u57 Z3116 57),(R Z4002 u96 96)⟩,⟨(R u7 Z716 7),(R u101 Z1892 101),Z3424,Z4123⟩,⟨(R Z916 u84 84),Z2382,Z3663,(R Z916 u84 84)⟩⟩,⟨⟨Z290,Z1325,Z2773,Z3913⟩,⟨Z546,Z1563,Z3211,(R Z4026 u107 107)⟩,⟨Z761,Z1958,Z3508,(R Z4159 u60 60)⟩,⟨(R (R (R u20 Z991 20) u24 24) u28 28),(R u57 Z2493 57),Z3760,(R (R (R u20 Z991 20) u24 24) u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1073 u69 69),(R Z2593 u122 122),Z3823⟩,⟨(R u71 Z365 71),(R (R Z1393 u89 89) u123 123),Z2832,Z3944⟩,⟨Z598,(R (R (R Z1630 u24 24) u30 30) u64 64),Z3319,Z4055⟩,⟨(R u1 Z823 1),(R (R Z2191 u41 41) u59 59),Z3572,(R u1 Z823 1)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1128,(R (R (R Z2696 u84 84) u100 100) u120 120),Z3873⟩,⟨Z452,Z1487,Z3096,Z3966⟩,⟨Z679,Z1791,Z3375,Z4082⟩,⟨Z882,(R u48 Z2333 48),Z3620,Z882⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u57 Z1248 57),Z2758,Z3897⟩,⟨Z496,(R Z1547 u96 96),Z3166,(R Z4009 u107 107)⟩,⟨(R u7 Z725 7),(R u37 Z1910 37),Z3433,Z4129⟩,⟨(R u20 Z922 20),(R u48 Z2388 48),Z3670,(R u20 Z922 20)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1337 u89 89) u122 122),Z2788,(R Z3923 u107 107)⟩,⟨(R Z567 u28 28),Z1572,Z3231,Z4032⟩,⟨Z770,(R u101 (R u71 Z1988 71) 101),Z3514,(R Z4166 u60 60)⟩,⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),Z2541,Z3764,(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z1044 u5 5),(R (R Z2563 u52 52) u58 58),Z3782⟩,⟨(R u71 Z328 71),(R (R Z1363 u28 28) u59 59),(R Z2801 u120 120),Z3930⟩,⟨Z576,Z1592,Z3246,Z4039⟩,⟨Z775,(R (R (R Z2062 u100 100) u112 112) u120 120),Z3525,Z775⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1102 u24 24) u30 30),(R (R Z2616 u52 52) u59 59),Z3829⟩,⟨Z386,(R (R Z1441 u84 84) u96 96),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),(R Z3952 u107 107)⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1678 1) 37),Z3325,Z4063⟩,⟨Z864,(R u48 (R u36 Z2228 36) 48),Z3589,Z864⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1167 71),(R u37 Z2710 37),Z3878⟩,⟨Z478,(R (R Z1499 u89 89) u125 125),(R (R Z3101 u122 122) u123 123),Z3975⟩,⟨Z699,(R (R (R u36 Z1839 36) u40 40) u52 52),Z3388,Z4099⟩,⟨Z907,Z2349,Z3652,Z907⟩⟩,⟨⟨Z258,Z1288,(R u56 Z2766 56),Z3904⟩,⟨Z509,Z1555,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4016⟩,⟨(R u71 Z742 71),(R Z1931 u40 40),Z3449,(R (R Z4144 u60 60) u107 107)⟩,⟨Z954,(R u48 Z2448 48),Z3721,Z954⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1051,Z2580,Z3787⟩,⟨(R u71 (R Z333 u69 69) 71),Z1372,Z2806,Z3936⟩,⟨Z588,Z1598,(R (R Z3263 u123 123) u125 125),Z4045⟩,⟨Z785,(R u106 (R u105 Z2148 105) 106),Z3534,Z785⟩⟩,⟨⟨(R u65 Z66 65),Z1115,Z2630,Z3833⟩,⟨(R u1 Z401 1),Z1462,(R (R u56 (R (R (R Z2884 u24 24) u40 40) u52 52) 56) u64 64),Z3958⟩,⟨Z652,(R Z1737 u42 42),Z3333,(R Z4069 u96 96)⟩,⟨Z869,(R u106 Z2265 106),Z3613,Z869⟩⟩,⟨⟨(R u20 Z153 20),(R u71 Z1174 71),(R u101 Z2736 101),Z3882⟩,⟨(R u106 Z482 106),Z1534,(R u57 Z3110 57),Z3999⟩,⟨Z704,(R u37 Z1874 37),Z3410,Z4120⟩,⟨(R Z912 u84 84),(R u106 Z2374 106),Z3658,(R Z912 u84 84)⟩⟩,⟨⟨(R Z272 u5 5),(R (R Z1312 u28 28) u58 58),Z2770,Z3908⟩,⟨Z525,Z1559,(R (R Z3206 u122 122) u125 125),Z4020⟩,⟨(R u71 Z749 71),(R u101 Z1938 101),Z3495,(R Z4155 u60 60)⟩,⟨(R Z966 u84 84),(R (R u48 (R Z2460 u40 40) 48) u64 64),Z3756,(R Z966 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1067,(R (R Z2589 u113 113) u122 122),Z3801⟩,⟨(R (R Z360 u24 24) u40 40),(R (R Z1389 u89 89) u123 123),(R u56 Z2813 56),Z3941⟩,⟨Z595,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z4050 u96 96)⟩,⟨Z811,(R u106 Z2156 106),Z3568,Z811⟩⟩,⟨⟨(R u65 Z71 65),Z1125,(R (R Z2644 u113 113) u123 123),Z3861⟩,⟨Z443,(R Z1471 u30 30),(R u57 Z2927 57),Z3963⟩,⟨Z670,(R (R Z1761 u97 97) u100 100),Z3341,(R (R Z4076 u60 60) u96 96)⟩,⟨(R u20 Z878 20),(R u37 Z2291 37),Z3617,(R u20 Z878 20)⟩⟩,⟨⟨(R u20 Z158 20),(R u57 Z1242 57),(R u56 Z2754 56),Z3886⟩,⟨(R u106 Z486 106),Z1544,(R u57 Z3117 57),Z4003⟩,⟨(R u7 Z720 7),(R u101 Z1896 101),Z3425,(R Z4126 u60 60)⟩,⟨Z917,(R u48 Z2383 48),Z3665,Z917⟩⟩,⟨⟨Z293,Z1326,Z2778,Z3918⟩,⟨Z547,Z1566,Z3225,Z4028⟩,⟨Z764,(R u37 (R u7 Z1971 7) 37),Z3509,Z4160⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R u57 Z2497 57),Z3761,(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1076,Z2594,Z3825⟩,⟨(R u71 Z366 71),Z1423,Z2843,(R Z3945 u96 96)⟩,⟨Z602,(R (R (R Z1631 u24 24) u28 28) u64 64),Z3321,(R Z4057 u107 107)⟩,⟨(R u65 Z840 65),(R (R Z2193 u41 41) u59 59),Z3574,(R u65 Z840 65)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1146 7),(R (R (R Z2698 u84 84) u100 100) u120 120),Z3874⟩,⟨Z454,(R (R Z1495 u89 89) u125 125),Z3097,Z3969⟩,⟨Z682,(R (R (R Z1813 u97 97) u100 100) u107 107),Z3382,(R Z4087 u107 107)⟩,⟨Z889,Z2339,Z3632,Z889⟩⟩,⟨⟨Z178,(R u57 Z1250 57),Z2760,Z3898⟩,⟨Z497,(R Z1550 u96 96),(R (R Z3179 u58 58) u64 64),Z4011⟩,⟨(R u71 Z733 71),(R u37 Z1911 37),Z3434,Z4130⟩,⟨(R u20 Z924 20),(R u48 Z2389 48),Z3675,(R u20 Z924 20)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1338 u89 89) u122 122),Z2796,(R Z3924 u107 107)⟩,⟨(R Z569 u28 28),Z1578,(R (R Z3232 u59 59) u64 64),Z4033⟩,⟨(R u48 Z771 48),(R u101 (R u71 Z1997 71) 101),Z3515,Z4167⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),Z2547,Z3775,(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1046 u5 5),(R (R Z2565 u52 52) u58 58),Z3783⟩,⟨(R u71 Z330 71),(R (R Z1364 u28 28) u59 59),(R Z2802 u120 120),(R Z3933 u60 60)⟩,⟨Z579,Z1594,(R (R Z3258 u123 123) u125 125),Z4040⟩,⟨(R u48 Z776 48),(R u106 (R u105 Z2144 105) 106),Z3528,(R u48 Z776 48)⟩⟩,⟨⟨(R u65 Z63 65),Z1107,(R (R Z2618 u52 52) u59 59),Z3830⟩,⟨(R u1 Z389 1),(R (R Z1445 u84 84) u96 96),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z3954⟩,⟨Z628,Z1712,Z3327,Z4064⟩,⟨(R u20 Z865 20),(R u48 Z2230 48),Z3596,(R u20 Z865 20)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1169 71),(R u37 Z2719 37),Z3879⟩,⟨(R u106 Z479 106),Z1531,(R (R Z3102 u122 122) u123 123),(R Z3977 u60 60)⟩,⟨Z700,(R (R u36 Z1842 36) u52 52),Z3390,Z4101⟩,⟨Z908,(R Z2354 u42 42),Z3653,Z908⟩⟩,⟨⟨Z261,Z1296,(R u56 Z2767 56),Z3905⟩,⟨Z512,Z1556,Z3199,Z4017⟩,⟨(R u71 Z745 71),(R u101 Z1934 101),Z3456,(R Z4145 u107 107)⟩,⟨Z958,(R (R u48 (R Z2456 u40 40) 48) u64 64),Z3722,Z958⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z1054,Z2583,Z3789⟩,⟨Z334,Z1373,(R u56 Z2807 56),Z3937⟩,⟨Z591,(R Z1600 u96 96),Z3291,(R Z4047 u60 60)⟩,⟨Z795,(R u106 (R u105 Z2150 105) 106),Z3563,Z795⟩⟩,⟨⟨(R u65 Z67 65),Z1120,(R (R Z2641 u113 113) u123 123),Z3835⟩,⟨(R Z410 u41 41),(R Z1468 u30 30),(R (R u56 (R (R (R Z2885 u24 24) u40 40) u52 52) 56) u64 64),Z3959⟩,⟨Z656,(R u106 Z1755 106),Z3335,(R (R Z4071 u96 96) u107 107)⟩,⟨(R u20 Z875 20),(R (R (R Z2274 u100 100) u107 107) u112 112),Z3614,(R u20 Z875 20)⟩⟩,⟨⟨(R u20 Z155 20),(R u71 Z1175 71),(R u101 Z2742 101),Z3883⟩,⟨Z483,Z1535,(R u57 Z3111 57),Z4000⟩,⟨(R u7 Z707 7),(R u37 (R Z1888 u5 5) 37),Z3412,Z4121⟩,⟨(R Z913 u84 84),Z2375,Z3660,(R Z913 u84 84)⟩⟩,⟨⟨Z284,(R (R Z1313 u30 30) u58 58),Z2771,(R Z3909 u96 96)⟩,⟨(R (R Z541 u73 73) u107 107),Z1560,(R (R Z3207 u122 122) u125 125),Z4023⟩,⟨(R u71 Z751 71),(R u101 Z1939 101),Z3500,Z4156⟩,⟨(R Z968 u84 84),(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3758,(R Z968 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1070 u69 69),(R (R Z2591 u113 113) u122 122),Z3810⟩,⟨(R u71 Z361 71),(R (R Z1390 u89 89) u123 123),(R u56 Z2815 56),Z3942⟩,⟨Z596,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z3317,Z4051⟩,⟨(R u1 Z814 1),(R (R u106 Z2169 106) u122 122),Z3569,(R u1 Z814 1)⟩⟩,⟨⟨Z87,Z1126,(R (R Z2646 u113 113) u123 123),Z3866⟩,⟨Z446,(R Z1472 u30 30),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3964⟩,⟨(R Z675 u30 30),Z1765,Z3372,(R Z4077 u96 96)⟩,⟨(R u20 Z879 20),Z2329,Z3618,(R u20 Z879 20)⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1244 57),(R u56 Z2755 56),Z3895⟩,⟨(R Z487 u73 73),Z1545,(R u57 Z3118 57),Z4006⟩,⟨(R u7 Z722 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3427,(R Z4127 u60 60)⟩,⟨(R u20 Z919 20),(R u48 Z2385 48),Z3666,(R u20 Z919 20)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1335 u89 89),Z2784,Z3919⟩,⟨Z548,Z1568,Z3226,Z4029⟩,⟨(R u48 Z765 48),(R u37 (R u7 Z1973 7) 37),Z3510,Z4161⟩,⟨(R (R (R u20 Z993 20) u24 24) u52 52),(R u57 Z2499 57),Z3762,(R (R (R u20 Z993 20) u24 24) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1097 u24 24) u30 30),Z2607,Z3826⟩,⟨(R u71 Z367 71),Z1424,Z2847,Z3946⟩,⟨Z605,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z3322,Z4059⟩,⟨(R u65 Z843 65),(R (R Z2194 u41 41) u59 59),Z3575,(R u65 Z843 65)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1148 7),(R (R (R Z2699 u84 84) u100 100) u120 120),Z3875⟩,⟨Z457,(R (R Z1496 u89 89) u125 125),Z3098,Z3970⟩,⟨Z685,(R (R Z1814 u97 97) u100 100),Z3384,Z4091⟩,⟨Z895,(R u48 Z2343 48),Z3635,Z895⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u57 Z1251 57),Z2762,Z3901⟩,⟨Z499,(R Z1552 u96 96),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4012⟩,⟨(R u71 Z736 71),(R u37 Z1912 37),Z3436,Z4131⟩,⟨(R u20 Z926 20),(R u48 Z2392 48),Z3716,(R u20 Z926 20)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1339 u89 89) u122 122),Z2797,Z3927⟩,⟨(R Z570 u28 28),Z1579,(R (R Z3233 u59 59) u64 64),Z4034⟩,⟨Z772,(R u101 (R u71 Z1999 71) 101),Z3519,Z772⟩,⟨Z1023,Z2548,Z3776,Z1023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
