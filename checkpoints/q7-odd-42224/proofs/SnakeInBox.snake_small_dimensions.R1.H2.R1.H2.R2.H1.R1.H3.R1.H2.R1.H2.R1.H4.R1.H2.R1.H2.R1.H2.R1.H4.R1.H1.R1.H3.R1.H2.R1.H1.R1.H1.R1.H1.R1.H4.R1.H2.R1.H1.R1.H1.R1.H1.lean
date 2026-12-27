import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s1570056 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 139103322218709) (lf 139650862661696) (lf 17314234372)) (node (lf 35736342700049) (lf 1974385) (lf 35736342700049) (lf 35736342700049)) (node (lf 12416524441) (lf 3244303) (lf 12416524441) (lf 12416524441)) (node (lf 5436448837) (lf 3359079) (lf 5436448837) (lf 5436448837))) (node (node (lf 1433745) (lf 1008928926708973726) (lf 1433745) (lf 1433745)) (node (lf 1384489) (lf 679987) (lf 1384489) (lf 1384489)) (node (lf 4362592315) (lf 3506487) (lf 4362592315) (lf 4362592315)) (node (lf 1080987069898653840) (lf 3252619) (lf 1080987069898653840) (lf 1080987069898653840))) (node (node (lf 117108525703317) (lf 7449665575) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 2072701) (lf 12819243183) (lf 12819243183)) (node (lf 106115624272048) (lf 3408201) (lf 106115624272048) (lf 106115624272048)) (node (lf 1540282755446358038) (lf 105563317338136) (lf 1540282755446358038) (lf 1540282755446358038))) (node (node (lf 120409073885339) (lf 8389500973) (lf 120409073885339) (lf 120409073885339)) (node (lf 132503030833321) (lf 140203706269886) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839069255) (lf 3424599) (lf 5839069255) (lf 5839069255)) (node (lf 8265118743802991411352) (lf 131952938975276) (lf 8265118743802991411352) (lf 8265118743802991411352)))) (node (node (node (lf 22541666164741) (lf 139103053717661) (lf 131955623329876) (lf 22541666164741)) (node (lf 106113677910173) (lf 1657386792662171696) (lf 106113677910173) (lf 106113677910173)) (node (lf 1556667) (lf 3424537) (lf 1556667) (lf 1556667)) (node (lf 14832738501) (lf 3506535) (lf 14832738501) (lf 14832738501))) (node (node (lf 5435957257) (lf 1585320401457348688) (lf 5435957257) (lf 5435957257)) (node (lf 1333091880732508168) (lf 1900728) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 4228341791) (lf 3326269) (lf 4228341791) (lf 4228341791)) (node (lf 6107619411) (lf 3375485) (lf 6107619411) (lf 6107619411))) (node (node (lf 1677910035) (lf 16175145161) (lf 1677910035) (lf 1677910035)) (node (lf 35737416605737) (lf 2072796) (lf 35737416605737) (lf 35737416605737)) (node (lf 1613893) (lf 3162443) (lf 1613893) (lf 1613893)) (node (lf 122060287959190) (lf 1277980) (lf 122060287959190) (lf 122060287959190))) (node (node (lf 121506572230805) (lf 139104127393965) (lf 121506572230805) (lf 121506572230805)) (node (lf 132504104607913) (lf 3227907) (lf 132504104607913) (lf 132504104607913)) (node (lf 1646665) (lf 3318163) (lf 1646665) (lf 1646665)) (node (lf 122060556427418) (lf 1736788) (lf 122060556427418) (lf 122060556427418)))) (node (node (node (lf 40134926082057) (lf 53332690034775) (lf 40134926082057) (lf 40134926082057)) (node (lf 123708011454621) (lf 1657386792527724592) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362559533) (lf 3375401) (lf 4362559533) (lf 4362559533)) (node (lf 62128917192781) (lf 3375473) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 11879456905) (lf 1013431976714764496) (lf 11879456905) (lf 11879456905)) (node (lf 1342104577880981547) (lf 15571026104) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 106115691405471) (lf 3440961) (lf 106115691405471) (lf 106115691405471)) (node (lf 1531274456545771540) (lf 3359103) (lf 1531274456545771540) (lf 1531274456545771540))) (node (node (lf 10604445847) (lf 13355992209000642732074) (lf 10604445847) (lf 10604445847)) (node (lf 62126769446953) (lf 69827243663455) (lf 62126769446953) (lf 62126769446953)) (node (lf 46734143692805) (lf 3342667) (lf 46734143692805) (lf 46734143692805)) (node (lf 14564384969) (lf 1376296) (lf 14564384969) (lf 14564384969))) (node (node (lf 12819112095) (lf 8523751535) (lf 12819112095) (lf 12819112095)) (node (lf 417811) (lf 3350935) (lf 417811) (lf 417811)) (node (lf 1477224663142154248) (lf 3490145) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 53332555767885) (lf 2064508) (lf 53332555767885) (lf 53332555767885)))) (node (node (node (lf 95118293082253) (lf 69825498701855) (lf 95118293082253) (lf 95118293082253)) (node (lf 1315075283132653572) (lf 1085498367650955440) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8389140525) (lf 3359031) (lf 8389140525) (lf 8389140525)) (node (lf 12396716465226405969936) (lf 3482023) (lf 12396716465226405969936) (lf 12396716465226405969936))) (node (node (lf 1220629) (lf 23891640388) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 8389615675) (lf 3288719399) (lf 3288719399)) (node (lf 140200551866543) (lf 3547567) (lf 140200551866543) (lf 140200551866543)) (node (lf 120960776315028) (lf 3473791) (lf 120960776315028) (lf 120960776315028))) (node (node (lf 1261025489527685128) (lf 8389533805) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 106114751783085) (lf 1720444884026638398) (lf 106114751783085) (lf 106114751783085)) (node (lf 117111747322053) (lf 3391829) (lf 117111747322053) (lf 117111747322053)) (node (lf 14564368537) (lf 131952670539816) (lf 14564368537) (lf 14564368537))) (node (node (lf 53330676293663) (lf 69826438324271) (lf 53330676293663) (lf 53330676293663)) (node (lf 170427658059798) (lf 3547567) (lf 170427658059798) (lf 170427658059798)) (node (lf 8560262142083443769480) (lf 3391845) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68725718556701) (lf 109964048269376) (lf 68725718556701) (lf 68725718556701))))) (node (node (node (node (lf 2483101701) (lf 139103322218653) (lf 131954818023496) (lf 2483101701)) (node (lf 53328528744465) (lf 62129856946225) (lf 53328528744465) (lf 53328528744465)) (node (lf 105565532782744) (lf 3326223) (lf 105565532782744) (lf 105565532782744)) (node (lf 6241787981) (lf 3408231) (lf 6241787981) (lf 6241787981))) (node (node (lf 1433759) (lf 1144037465621479582) (lf 1433759) (lf 1433759)) (node (lf 22542605918217) (lf 203417839091762) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823350956091) (lf 3522871) (lf 69823350956091) (lf 69823350956091)) (node (lf 5839167571) (lf 3449251) (lf 5839167571) (lf 5839167571))) (node (node (lf 14228324501) (lf 24025874502) (lf 14228324501) (lf 14228324501)) (node (lf 1450033) (lf 1711436586065690716) (lf 1450033) (lf 1450033)) (node (lf 106115624206496) (lf 3424585) (lf 106115624206496) (lf 106115624206496)) (node (lf 1540278906820018198) (lf 131951596797976) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 119857371906203) (lf 139104396091597) (lf 119857371906203) (lf 119857371906203)) (node (lf 106114751766673) (lf 3187075) (lf 106114751766673) (lf 106114751766673)) (node (lf 179226167279687) (lf 3473751) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967087323) (lf 1523770) (lf 14967087323) (lf 14967087323)))) (node (node (node (lf 40133852209157) (lf 139103053652125) (lf 40133852209157) (lf 40133852209157)) (node (lf 123708011454623) (lf 13577312605488510795824) (lf 123708011454623) (lf 123708011454623)) (node (lf 12752216218) (lf 3473689) (lf 12752216218) (lf 12752216218)) (node (lf 15906480325) (lf 3539303) (lf 15906480325) (lf 15906480325))) (node (node (lf 5436088337) (lf 1585320401457348640) (lf 5436088337) (lf 5436088337)) (node (lf 1333091880732491784) (lf 1769656) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8523341871) (lf 3350935) (lf 8523341871) (lf 8523341871)) (node (lf 5839151123) (lf 3391869) (lf 5839151123) (lf 5839151123))) (node (node (lf 2080579607) (lf 16175145129) (lf 2080579607) (lf 2080579607)) (node (lf 62125695672361) (lf 16980476124) (lf 62125695672361) (lf 62125695672361)) (node (lf 46734412161093) (lf 3195211) (lf 46734412161093) (lf 46734412161093)) (node (lf 118761685827734) (lf 102265050841116) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 720662262378037388) (lf 1957999) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 132504104607889) (lf 3285391) (lf 132504104607889) (lf 132504104607889)) (node (lf 44535120437257) (lf 3375457) (lf 44535120437257) (lf 44535120437257)) (node (lf 1810525) (lf 1753174) (lf 1810525) (lf 1810525)))) (node (node (node (lf 9740205152083120300036) (lf 69825498701915) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 123708011454609) (lf 132507192107241) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362559517) (lf 3408169) (lf 4362559517) (lf 4362559517)) (node (lf 62128917192777) (lf 3408241) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 14026940553) (lf 1013431976714764448) (lf 14026940553) (lf 14026940553)) (node (lf 3288703013) (lf 8523849851) (lf 3288703013) (lf 3288703013)) (node (lf 140200686117051) (lf 3473729) (lf 140200686117051) (lf 140200686117051)) (node (lf 1531270608053633044) (lf 3383707) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 1253401) (lf 1941613) (lf 1253401) (lf 1253401)) (node (lf 62125695639569) (lf 1720444884832075870) (lf 62125695639569) (lf 62125695639569)) (node (lf 4899512325) (lf 3178833) (lf 4899512325) (lf 4899512325)) (node (lf 14564384921) (lf 116559507521576) (lf 14564384921) (lf 14564384921))) (node (node (lf 12819095707) (lf 7584210991) (lf 12819095707) (lf 12819095707)) (node (lf 3959840787) (lf 3416479) (lf 3959840787) (lf 3959840787)) (node (lf 1477224663142137864) (lf 3514795) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 68725987057749) (lf 2080894) (lf 68725987057749) (lf 68725987057749)))) (node (node (node (lf 112711552966797) (lf 140202833862871) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154452519) (lf 1085497268139327664) (lf 3154452519) (lf 3154452519)) (node (lf 8389140509) (lf 3408183) (lf 8389140509) (lf 8389140509)) (node (lf 132506252353737) (lf 3539313) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 46730922074131) (lf 23891640356) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 8523833451) (lf 7449485359) (lf 7449485359)) (node (lf 140200551866527) (lf 3227975) (lf 140200551866527) (lf 140200551866527)) (node (lf 118761551593620) (lf 3506559) (lf 118761551593620) (lf 118761551593620))) (node (node (lf 1261025489527668744) (lf 7584194637) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 132503030849709) (lf 17114710238) (lf 132503030849709) (lf 132503030849709)) (node (lf 13691846853) (lf 3473749) (lf 13691846853) (lf 13691846853)) (node (lf 15101272265) (lf 1409068) (lf 15101272265) (lf 15101272265))) (node (node (lf 35736342732825) (lf 8523735087) (lf 35736342732825) (lf 35736342732825)) (node (lf 170428463366166) (lf 3178761) (lf 170428463366166) (lf 170428463366166)) (node (lf 8560262142083443753096) (lf 3457381) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139103322218715) (lf 117660629778496) (lf 139103322218715) (lf 139103322218715))))) (node (node (node (node (lf 4630585349) (lf 139103053717709) (lf 117661971955796) (lf 4630585349)) (node (lf 53330676293657) (lf 62129856716849) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531963) (lf 3375385) (lf 1531963) (lf 1531963)) (node (lf 14027432133) (lf 3424615) (lf 14027432133) (lf 14027432133))) (node (node (lf 11678236816) (lf 1843297) (lf 11678236816) (lf 11678236816)) (node (lf 1333091880732508196) (lf 15638143161) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8523358271) (lf 3195197) (lf 8523358271) (lf 8523358271)) (node (lf 6107603027) (lf 3187075) (lf 6107603027) (lf 6107603027))) (node (node (lf 1237015) (lf 24025874470) (lf 1237015) (lf 1237015)) (node (lf 62125695688745) (lf 16980476124) (lf 62125695688745) (lf 62125695688745)) (node (lf 869299194036617376) (lf 3457353) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1540282755446259734) (lf 92369446043676) (lf 1540282755446259734) (lf 1540282755446259734))) (node (node (lf 119859250970779) (lf 139104396091565) (lf 119859250970779) (lf 119859250970779)) (node (lf 132504104607917) (lf 3195139) (lf 132504104607917) (lf 132504104607917)) (node (lf 1638599) (lf 3490135) (lf 1638599) (lf 1638599)) (node (lf 14832853147) (lf 1572928) (lf 14832853147) (lf 14832853147)))) (node (node (node (lf 22541666230281) (lf 8265136760400524181660) (lf 22541666230281) (lf 22541666230281)) (node (lf 88521223381137) (lf 13577312605488510795824) (lf 88521223381137) (lf 88521223381137)) (node (lf 12752216218) (lf 3522841) (lf 12752216218) (lf 12752216218)) (node (lf 15906611405) (lf 3391851) (lf 15906611405) (lf 15906611405))) (node (node (lf 5436219409) (lf 1585320401457250336) (lf 5436219409) (lf 5436219409)) (node (lf 127555698294953) (lf 15571026104) (lf 127555698294953) (lf 127555698294953)) (node (lf 8523341855) (lf 3375425) (lf 8523341855) (lf 8523341855)) (node (lf 1744981) (lf 3416479) (lf 1744981) (lf 1744981))) (node (node (lf 47830836387863) (lf 15638012073) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446957) (lf 16980476124) (lf 62126769446957) (lf 62126769446957)) (node (lf 5167980613) (lf 3244363) (lf 5167980613) (lf 5167980613)) (node (lf 14564384981) (lf 123155772080156) (lf 14564384981) (lf 14564384981))) (node (node (lf 990879889489084556) (lf 7584211051) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8855301943827497287824) (lf 3293443) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1477224663142154308) (lf 3408225) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 53332555817045) (lf 1835104) (lf 53332555817045) (lf 53332555817045)))) (node (node (node (lf 110512261243017) (lf 69825498701911) (lf 110512261243017) (lf 110512261243017)) (node (lf 3020234789) (lf 132507192074417) (lf 3020234789) (lf 3020234789)) (node (lf 8389140539) (lf 3522857) (lf 8389140539) (lf 8389140539)) (node (lf 53331750363153) (lf 3441009) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 11879587985) (lf 1013431976446263456) (lf 11879587985) (lf 11879587985)) (node (lf 11812577420) (lf 8389615723) (lf 11812577420) (lf 11812577420)) (node (lf 140200686117039) (lf 3506497) (lf 140200686117039) (lf 140200686117039)) (node (lf 1531274456545656852) (lf 3408255) (lf 1531274456545656852) (lf 1531274456545656852))) (node (node (lf 1261025489527685140) (lf 7584194667) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 62126769446929) (lf 1720444884832075838) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704884293) (lf 3211601) (lf 5704884293) (lf 5704884293)) (node (lf 15101272277) (lf 117659019165736) (lf 15101272277) (lf 15101272277))) (node (node (lf 14966579351) (lf 69826572574767) (lf 14966579351) (lf 14966579351)) (node (lf 170428463464486) (lf 3449251) (lf 170428463464486) (lf 170428463464486)) (node (lf 7969930299079227113608) (lf 3539297) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 53332555767837) (lf 138550948364346) (lf 53332555767837) (lf 53332555767837)))) (node (node (node (lf 148437157003280) (lf 140202833862815) (lf 148437157003280) (lf 148437157003280)) (node (lf 335911) (lf 1007699) (lf 335911) (lf 335911)) (node (lf 1423205655862673436) (lf 3424567) (lf 1423205655862673436) (lf 1423205655862673436)) (node (lf 123709085524113) (lf 3391859) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 46731190542357) (lf 23891312676) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 8523833435) (lf 7449468967) (lf 7449468967)) (node (lf 1581121) (lf 3342663) (lf 1581121) (lf 1581121)) (node (lf 1761367) (lf 3539327) (lf 1761367) (lf 1761367))) (node (node (lf 7969822190145161576584) (lf 7584194605) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132504104607919) (lf 17114710206) (lf 132504104607919) (lf 132504104607919)) (node (lf 14228750533) (lf 3359063) (lf 14228750533) (lf 14228750533)) (node (lf 15101272217) (lf 102266124582956) (lf 15101272217) (lf 15101272217))) (node (node (lf 53328528777241) (lf 140203907735727) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953526441) (lf 3162383) (lf 12953526441) (lf 12953526441)) (node (lf 181426532859980) (lf 3506533) (lf 181426532859980) (lf 181426532859980)) (node (lf 139103053766869) (lf 123158187999296) (lf 139103053766869) (lf 139103053766869))))) (node (node (node (node (lf 1122313) (lf 121510330736797) (lf 123159530176596) (lf 1122313)) (node (lf 53330676293649) (lf 1657386792662171728) (lf 53330676293649) (lf 53330676293649)) (node (lf 12752216218) (lf 3408153) (lf 12752216218) (lf 12752216218)) (node (lf 15906513101) (lf 3457383) (lf 15906513101) (lf 15906513101))) (node (node (lf 2214731785) (lf 53332690051153) (lf 2214731785) (lf 2214731785)) (node (lf 1333088032240467976) (lf 1900760) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 69823350956079) (lf 3277117) (lf 69823350956079) (lf 69823350956079)) (node (lf 5704933395) (lf 3219847) (lf 5704933395) (lf 5704933395))) (node (node (lf 17044108140563) (lf 24025546790) (lf 17044108140563) (lf 17044108140563)) (node (lf 62126769446959) (lf 2072812) (lf 62126769446959) (lf 62126769446959)) (node (lf 106115221553312) (lf 3490121) (lf 106115221553312) (lf 106115221553312)) (node (lf 122060287959238) (lf 94568469331996) (lf 122060287959238) (lf 122060287959238))) (node (node (lf 1286173) (lf 132507057627309) (lf 1286173) (lf 1286173)) (node (lf 132503030833297) (lf 3219847) (lf 132503030833297) (lf 132503030833297)) (node (lf 1753287) (lf 3539287) (lf 1753287) (lf 1753287)) (node (lf 14967070875) (lf 1638472) (lf 14967070875) (lf 14967070875)))) (node (node (node (lf 40133852274697) (lf 1826911) (lf 40133852274697) (lf 40133852274697)) (node (lf 106113677893777) (lf 1657386792661942320) (lf 106113677893777) (lf 106113677893777)) (node (lf 1532058) (lf 3309861) (lf 1532058) (lf 1532058)) (node (lf 1712209) (lf 3285391) (lf 1712209) (lf 1712209))) (node (node (lf 10805715081) (lf 1585320401323032608) (lf 10805715081) (lf 10805715081)) (node (lf 1044936280432255112) (lf 15571026104) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 106115691405487) (lf 3408193) (lf 106115691405487) (lf 106115691405487)) (node (lf 1531274456545771588) (lf 3473789) (lf 1531274456545771588) (lf 1531274456545771588))) (node (node (lf 5838675991) (lf 131957033337000) (lf 5838675991) (lf 5838675991)) (node (lf 35737416572945) (lf 2089087) (lf 35737416572945) (lf 35737416572945)) (node (lf 5704851525) (lf 3260747) (lf 5704851525) (lf 5704851525)) (node (lf 15101272279) (lf 131951865233436) (lf 15101272279) (lf 15101272279))) (node (node (lf 990879889489035404) (lf 69826572574827) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 483379) (lf 3326211) (lf 483379) (lf 483379)) (node (lf 1477220814650114056) (lf 3440993) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 68725718605909) (lf 1966192) (lf 68725718605909) (lf 68725718605909)))) (node (node (node (lf 92369178460297) (lf 53332690001951) (lf 92369178460297) (lf 92369178460297)) (node (lf 2751766533) (lf 1085498367919587504) (lf 2751766533) (lf 2751766533)) (node (lf 4362444829) (lf 3260715) (lf 4362444829) (lf 4362444829)) (node (lf 62128917192721) (lf 3457393) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 14027202705) (lf 1013430876934635680) (lf 14027202705) (lf 14027202705)) (node (lf 15839109260) (lf 8389615707) (lf 15839109260) (lf 15839109260)) (node (lf 140200686117023) (lf 3522881) (lf 140200686117023) (lf 140200686117023)) (node (lf 120960776315076) (lf 3441023) (lf 120960776315076) (lf 120960776315076))) (node (node (lf 1261021641035644936) (lf 8389501035) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 97318524526761) (lf 1720444884831944766) (lf 97318524526761) (lf 97318524526761)) (node (lf 5704818693) (lf 3375445) (lf 5704818693) (lf 5704818693)) (node (lf 14564368585) (lf 123156577386536) (lf 14564368585) (lf 14564368585))) (node (node (lf 1318945) (lf 8523735147) (lf 1318945) (lf 1318945)) (node (lf 170428463464470) (lf 3482023) (lf 170428463464470) (lf 170428463464470)) (node (lf 8560262138234951729288) (lf 3375461) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68725718556749) (lf 139650460008506) (lf 68725718556749) (lf 68725718556749)))) (node (node (node (lf 1302673) (lf 140202699579551) (lf 1302673) (lf 1302673)) (node (lf 385063) (lf 1007667) (lf 385063) (lf 385063)) (node (lf 1564735) (lf 3473719) (lf 1564735) (lf 1564735)) (node (lf 1008921229187940496) (lf 3539315) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 46730922074117) (lf 195720318058532) (lf 46730922074117) (lf 46730922074117)) (node (lf 7449600047) (lf 8523833403) (lf 7449600047) (lf 7449600047)) (node (lf 1441187619047604256) (lf 3375433) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1540282755446358086) (lf 1245208) (lf 1540282755446358086) (lf 1540282755446358086))) (node (node (lf 102815008792731) (lf 8389501005) (lf 102815008792731) (lf 102815008792731)) (node (lf 97318390276241) (lf 17114579134) (lf 97318390276241) (lf 97318390276241)) (node (lf 1630279) (lf 3408215) (lf 1630279) (lf 1630279)) (node (lf 14564270233) (lf 116559775957036) (lf 14564270233) (lf 14564270233))) (node (node (lf 53330676293661) (lf 16108085422) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953526425) (lf 3211535) (lf 12953526425) (lf 12953526425)) (node (lf 1786060) (lf 3539301) (lf 1786060) (lf 1786060)) (node (lf 139103053766813) (lf 131954281152576) (lf 139103053766813) (lf 139103053766813))))))
set_option maxRecDepth 524288 in
private def p1570056 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5c223dc27108f510fe21f81c489e3064c11640518396071c03a805089df09c4121445b86420c741b283b708b513b609f84c7051912fe0938275018e12fc16c44eb83e2052c2548431886206ba270c2bb09c113a60d181be89cf05b41218415067d139609380c7027d0176022805c89c709c41d082d905760e62270c2bd08710c9617f83250239124624880f68383013c1d782a10381116e0e0829d08b5137e0fe82c889bb063416444db83260a4426cc393089211fa0d8c34d0361135e042813e89ab04d413f416f86be0d8c2248301068a08f40b780a3048d134e1218389070a0d941db81bf053a0982222c193050700f403e81f5088908ee141823a89a308e4225c44b035d133e263828885ef0bdc07c44cd80fa0152262c161098910fe1b28388837310fc0dc41898312056a265c2010591132608a83e2898f0e1c199448d839a071a181c2a7049205920b1c0110919026e122824301360c0c0b14489868a0c7a065c0950196097424440f181e20b9a262c09d048e0e2c1c4832306ca107415081be86c30d8425044c3829e08e41e58172885f10bc1434261842a0b4a097c261025d13060cd81db046d12fe217828e897b0c041ad44bb889212e60ab8097047912de08a83e4896b06940d7427984f20b52136c26d04850ce619c8163048d04a602580ef025203da259c03b036512c610782d6895f09a40bf44ad823e0b72255c12d02560bfa079c0f3034e0bf20c1c1ed045506060c18181036912a60c881f104510e9609183a4894f0dac11544a584e20b4a142c22d050a0b62251c255047511be0d281ed03610f861378255051103b6011801f01d90f762178288800f001c02d43cd865a0ec416c43ad807a07d41d6846e879711241a043ad860e0d34239407b810a01ec1e643a7807a07d40d843a5857e0e821d1c1ed03e205f21d0c27105a90e7e124832a873b053c11e43998426086421c4397801a020c02d438d80b601540068480814f0024053437386920f821b4c1a703610cee0e782a6847f097411f432b83a20a9a185c301061505ee185830102dd05461ab836b036a08bc0a4818f02f504be04a823a820f05440da40e381c60f1c08883ca81c7044c08b83dc8157025405540d981b2038c097810700490ca6195832880030da4000433987420cea104c3a704110c961d38324803b0e9400e431586720c521a1c3a306850bf61d682fc84a30eb4128436586e60d921a3c373068d0e1e1cc8396868b0e641c3430187320d12151c39f05450bf61ce82a284a30e34128401d85fa0072176c30100390006176800080c701a403144a18346013c0e040e7829e05ba038c045039500d601a807081b7039c06d80248767078c16f438187660e04121440d826604221acc3ad06b21032214c3b30851127e22a802501b2050a24ec1a30361126e135829885370a6c24cc18d02fd042e099810b0286017c06e4497853a06ba24ac1a30385124e0c98290892301140e4448f808a083c0e4448d809e015a245c16d037e0d7419f436184560bd617a836084c7098c1624351882a0c42158c24b056105f61a8817c891311ac23a823a890f06540b8417783be093400a8176890b07cc0d84483853a06c2240c04b00920b9223fc14f047111f60e782aa875f013c07b41318262041e02f810686f70584123430d84720ebc1bd430987460c2217cc2f906190bfe17f801c88f70584121447981fe10621bcc01b016d0bce19782f306f111be01e846e886b10d41174477832608ba222c44508e51086210835888eb1124189423f829e08fa239c14f036911c607f81d3055511be03e834f8022016a175c17d05d60d3a236c09d048d10462088308883b027407a41418282051c09b841c86f30de411d446b813a0292234c09d014d0d761d9835c80c7079403140dd81d60374012434984c605fa171c2e3069205f2233c271042a0b62232c0d5032e0a42231c271081511860d181c088bf0a7c16b445d84e20a1a226c25305990d2e07e824d055108261a5817c827704e409d802480830104104412f825e113222dc21505ad035e06b802488b307ac164445784920a9a101c2030591115609a8137004910ee21d8380841308240dc445381fe0aaa132c25303d60b12070c0e104ca0a6a0c4c18b03120b12228c1db054d0ebe1cc83ae889f075c156444d82620092225c37b07320d6a038c0c100e20092224c3ad06f10dbe12682ac85eb0bd41b7444784ca0b1a222c22f086310c41ac444383d606da1c7c1df05610c5e1c7831688830ec41b5443f8312056a21ec1cd055510ee1d98390887300740be82ff074e0d2a21bc209059110d619a837186e60dc2219c1d9055910c61d6836c885f0ec41c8438587460e12191c2f9064510b60fa807f04550ec61d983b088570e141d183b688530e04122431d87460c72213c3b7084b0e8c1b0442384a60b1a210c3ad060d107e00e801305fa0e9417d433d83d60b0a181c33d05e300741788302883b023c012441b81fa104a17bc31f05ee0e1c12243ab875a0eaa20cc1d90555105e1bb841587660e0218cc3b30631104e12582a888230e8c19842e58002007417283a705fd103e14982c6866f0be419b434d875a0d62174c00102fa0ba41d0834c85df000417882ee84fb09f416e440d829e06ba173c2e705ca0002205c09d048909ce04f82730489) (ReplayFast.packedGroup 6 0x125c0ad405d83ea074c0ef83eb07ce068c168830e80730494020810100720ac41e483ef016e059c1f5823b042a119c00a824d02ee0eec0bc8365030a0684230808d00b902de08082b107de09c41b783e7032602dc0a7825d04aa096c1ed80d707c60afc07783a5076a0eec22480f305fa0d1c11e81a502e605f400182ee81af0b0406b4039824a074c0ef83c907d6068c10a83e7011e0fbc0c984eb029e08a425f81eb03da0b34129842f04de05f401c837d047104661d88125053e049c22f409b84320632034c12500d1010602083ec80d3087c0cd404187ca010403483f102360f22034c04101360fc408c84c900d20f6a020c3d10616026c14983eb042a0494020807905220cb2185c09b052601040928079065a0c64148848f006901e603c83c88137026c1f2416d829e0c2c0b642d984ea138416a409b81360f42087c2d905ae0af413a409b85260c7404d810f024a087c1f7410f813608541f582a70492043a04dc3e903ea049403f8291094d010e13880d1042a086409f8043065a064c0cb8415013508d60688271079a04fa10fc21f046a0a7c20e431d87920c7407dc3f10232045407d83e2863b0d3c092808f07de087c0478358843f0c741db831f068a027410f83a086b30fbc092841d08c60a7c1c283b702b5043e107810e869f023c0cd83ee81f7006c1ed408f811e03ea0cdc12504e2066c16c430f842a10b2014c029045d0bc604e837a80f301fc09f8207088e030201cc07900710b4e0d1845904510b461ac836c85270fb40e981df07ca0a4c1e8406f8592137403742af858e09a407d4293824a0fac1f3821509890a4618c83b109ed0a3e0ae82ac84ef0b1c13482c903fa05fa133c01b0361060e1098182848b09c41c0423b897a0fba093c2d5024e09dc1cc421f85a20912105c14f089608f20dfc3e9042a068c0b081bf07d205be0a7816e840f0f6c08b83c883cb085427441b187e204641ed418d80f208aa0c4c4c907e105d60ba82de830f087c1704175843e00920b1c475073905761268164827709a4105410f82ca071a07dc06f059102be14082c705920a4c169837280df07fc0bf405780e2015a01bc1fd006d01ae100803680cb01ac03781e500c900de0c481b6806700cc01b80ae81db092415740d984d6133a05dc21508b502de26c82868087010c09f40b58006107a04cc25908f6105c23f400180020c3c04c408782c206fa039c23b05b101b607780f480c7068c10a81b080bf135c196831906ba0702021c4c7051d00e604382f0806b027407d403183260a1a00dc01b0062036405a40318522006c08480b5006a00c403980b700be01b2018c3d100620a4400d80b704ce0fba018c0d70036081c068803107e604941ee40318a0e006c06b8207013a01a41f48291016e061c0c6815d04a6028414080b501da04240878035027601bc01880390086018c1f681f302c60f9c0ef817502be091c05d83828523141c0bf4207816a03641f2418b83e60ea20b1c3e904b203440b184db07d9058e031849900dd018e031804303ba08da06fc4a305d5036e07f804281af141c06b84af07e101b60c6806c81af006c05b4073816a037c06b406980d2075c0c5406980e60754034407380e6076403440c187de03441e840738212006c05b825306f2043c03980db0182009406f80d90186047c1a782070072058c14883ec82c70ff40b183fa869f07340c5429187f20cc41998309070e0a4424983e685230f641e1834f0805058e1f783e703260a441cd833705f20f441fc816307810fe61fc813e840f0de401a801b0a0e01bc103817e87f302141df4379816a006e283801a83730ff41ff83f9087e100200dc01b02fd062e28380690a1205fa0adc3a107dd01a60dc815b036e01a4087415b82b6062c1bc450982b2081c0db44dd89ba0b1a283c061021d0da601d8368852f0a640c3829685a7078c16d40bf85ae02fc16940bb869a0eac05d44f9813a091c1c5838506460edc27bc45f083905c60078170802f092400b4373895e0dca017c00d001200ba26ac3af06460a8a269c31501490c2e27c834082e30654041817106160162266c04f099910460c9816c80ab104402a44c1813a0a6a25ec3e7087e0faa258c331027d11ce0a781b2885f10bc16c437d86fa0dc427842cb897a06ba105c20b059510fe13884b085eb0bd40e2443b829e064c25e847283770584027843f048506e60dc81ba885310ec1444127824e09ec16a41b180fe07d40d843dd85660f720aec18b02b909f609a827c836306c411543a984b20acc161827108520ea21a7c085069d10c60fc849c845310c411444b182c2085426941e9853a12c40f440bb89060b0a05cc0bb01720912047c20b04c502260478089004908b60f183b309aa0b6a013c029004e08b2244c449025d10ae0b2850285430bf41c1429b809e058414d81c3054203e42448246853713dc1b142358742066e2158462805f03c417f401783b6066c0bc8017005e00c4260823503c60a6a0bdc17b00b1141616b84410455140e0e680508a03095c1744495809e058424a44ff80ae00ec01f82e689fb096423f43dd874209c412c83dc879708e41e5816c89f70e0c27cc34d035d13de1a282468423085c108843889eb075c22b444f849a113a13ac27504de10e225ec4bd02e506c60d8836c86df07441b744f382c2)) (q (ReplayFast.packedGroup 6 0x2141ec803189de09141c2832d07220edc01884e509c6064412d845c800b015402f801500a6016c281815f03ae0494002405f80aa016c0eb813d002a014c08180ed0012017c09283ed07de005406884d7065a0ec423383ea80bf0f5c1ea821500f1016e02a805b073e01a202dc01500ea01ac00480610002101410a812500be0344064806300b5002603a8055002a014c00484cb00d301a4035400589f211b4107838b000a0722034c00100d101fe12682a680f30494027807381760ebc09181c080ab0054029804708560152022c1cd0089015603a805500e601bc1e48117088e0f6a039c23b07d90156023805500e901a6034840880d700041e94067811e0eb41e44063888e0f7a030c001080d016e000840880ab0754035405184960a9a00ac3bf008e0b3c09e801500ba132c1f8404780020fa2022c33b02ba0142021c25f047101060ab803b81e20bf201cc0f101ed00c604080d5027d00a608083be8027068c26a400180ea000416484dd0025007600e811704060f2200ec3db002f0b1c13482c9002707ec0bf400983b60c0c00b400789820faa002c323008a00d2001c1a3010d00061f6813d059e00541df808500ba0fc4039812500120f4403183ef00020074066832d06620ccc19a83b106120e1c1b88183011a00140f5844d000e016c0018013032e09c41464013807201fc15d821905c613c417d8012800f04f41678015077e00fc01d808500ba01cc1f8812500120f4403183ef00020074196833506e200141998387019a00a40cb828d04de001a014c13d059e00541df803f0076021402e807307e2049400483d100c60fbc000801d065a0cd41b88005011a060c1d880390576001e17783a2800b02340c1811900810006167813d002a01741f883bf00120f44039812500c60fbc000800707c60afc00281ed03e200a419683b1021d00a615f8085027e139406a8039077a0ee417c8323070e016c0018129087209d420f82550061001604280fb0009001e00082cf027a0f6c0398015077e01741f8812500120f4403183ef000e0f240428105027600a40f581ed03e20b34129817f00c2010c196832f06620ccc1d8834d06120e1c0f4805b0366000c0a7846501ad010e042813f09ca047406380d5064e00e418b82eb076a09bc05882508053021407d802902320382000c2cf027a01cc00a83bf001200ec01f80008083026c07a400787a2021401e81f5000e03ec1b680f300090026167813d00ba0fc400a83bf024a01041e480a1010a023c1f780c109ae0cb4198833300860ec4184838703d607b40f88009059a094c1f08465074601fc177803b008e0152020c0a100ce00f40fa8079019e02da014c0850051007604280b3027d00160428119016e139400e82fb027e1414109804106d60dd41b683b105f20d3416a805b000a06d2020c085023202dc2728477011a01041de82f9016a016a02ec2c100b901ce167813d00e601d2091c42708bd002601f800882370f6c00dc11b00360f2202ac055027d00a601480b7866a0dc404280fb016d033e0428397019e0c24258402986620cd418483710052016a08cc0d5032e10d409f4005800a034413a814b002503ee10c809b0a0a0db4079c34d090502de1178183065a0cbc19883b1069a0c2402d81b5090606040b58039016d031e15f82bb057a0474194817c816f06641aa83530412007415d8278815703240554073824a0fb407d80b707a2018c1f7808500e60f2401e81f5000e0dac1ba836d07620cdc1a6813f036a03541d3846f01e5001e0fa803d010a060c187809b045e023423b83eb032e0f9c0e8824d01ea0c14003815080e70fb407d80b707a2018c1f78085023207c40f680c706d60dd41b683b1066e112409f84e501aa01cc16c40c787da03ec05b83d100c604640f681f103d6019c1f780c707c6043c1de8337064602140948122818f0fb41f782c1020a0b3412982f3010a04fc02080cd076a047422480c6824704fc272804101aa10e41da84490945046603383ef010a0b0408c836b06ea0db41d88337089204fc06a810f020a0384039c21900e5046604282c10306026c115822f011a11dc1078215032e0f9c1f581d101ea0cb402080e1077a03bc191849081eb0c641d8811905b2027c07a40e1810a04fc27280cd0649018e047824b079200f403183eb073e0f9c141818f01c2081a020c13f01aa0102087c3e3057e048c0ad40b781f60fb405b83c903ea043c092804380860fb2087c03d00c60eb41f5839f07cd02de07d83ed011e04941f78085016d010e1f780a10182021426b833506e2010c11540fb802a0efa079c29d02aa00e206fc24d0655035e01c801305760b8c17d403985aa00e416b40c781be0c9a013c02700b10026004805a816f010c11a408d83e20644117407f84ea0b6408780c7044e13b2020c4e5027e0b6410c82848073086413a401587e60fb402080390202113c01c80150082040421e83fb0372092c2194015802a01d61f8805d82360f2413384c8802b00e402081d902020ac41478075047604040ec8015049a05dc0bc815900b901d6147836f091a072c03a8037044500e61f2803907e2046c01c80fb079100e61f4803907c9017601981a0807304940208101007201fc0fa805d05620fbc04683eb08ce1104187408d87de0dbc1f38477029e0dac1b683b1069a) (q (ReplayFast.packedGroup 6 0xe01283eb0006016e26083be803f007c03183be803f007c029805b020500960e681d3002f0fa400b83be803f106c07f83d1077e019c07f83bf006e007c1f381d703a20fa401283ea803f03fc1df80370982020c1f583db039a00661f483ad0792034413e8089011a007c00c80db00c901c61df8071019e035402d83e700fb0fac03dc4c107a101c61df806b07a2007600e809b07c901ae0068169077e059406f800680bb02ec055403787e2017403583e901a613d406c8037069101ae1f8805d088e0f6c04a806700ea0032033c0cf01aa001c1f3405d87e200d41f3800d03ae07441f483eb00c20172031c00307a204042094003800a00c40ef81d903a60f9c1f483eb0346053c0b08002806b0fc402d83d1006a019c1f4405d811e0f2202dc41b009300741f2403587e200d40bf820504c500d60b48037039a001a018c0d7000900be1f8810905920fc2014c029014a0f42014c00101620f92002c031005200bc02882ab07a203fc1f28035031202741f880cd000900d61f982a7081e0b72014c00d00a605a415382ab0052093a018c053001a05a401883f1005e0fcc15382ab0052093c02982ab00520f4401a8095015d00d6006811f055603fc1f2805300520f4402483eb006a11ac06480ae806b05a40b28311063201c401a4049813a111c1ed80c9012a024a017c001005d00c602e802f88a60f92006c3e7001a0f9400083f308ae0fbc01883f100b60f440608423009209ac017404985b60b2426e804880630f9c00683e500b60a04060803080b7093400e8029055900c600683e500620ab408a83e300b60f4400e802880b70f94065811a80630f9c126800d07ca0f4408a83e3013a00c408d404983c605fa017c429081500361f384570019009602781a30076016c1f983c901a20f8c15c80ef00bd008604e80f9006a04ac09684ab005e13fa006c2ab01fa0f441f780ff077e00341f8802107e6008e26e82c9045a05fa010c09d04e2118c1c5841505f20c541c8807b05921374211817f03fe03b40fe83c907d201f401e8289018a0e32006c3ef055603f41e8825901fe0efc01083e9001a112411c814900460f8c1f7809d081a0fcc22183a880470eac15c833d036d00361c18463001900861f782ab01fa0f44065809d01fe0efc1f380210752018c006c00d07e50086079802107e5003604e831b07060c4c2058273001a09ac024806a80430f6c0f581f303f200941e480210046024424f406384b211241d5834d06d20b0c15b806281e702740c580a4814f0f441d681410791021e0b0814f01e6029a026c161010e07140d4804d087103860f681ae81170b6c16e813701f5009604580f501e203840124043834e010c00a41118122051a087c2590925039e0fa803d0875000e0b78003041e0b6c13584e70486089c27d40a5813a09641598463075210541c281eb07220edc05240a38146039a079c2650795038e0458144804b038c01240a7834605840b64083812a04bc23a80828093013c025833905d900e601c804905cd018e031823909720554174407b812e029a006c00d00f5036606c82c481bf037c06a81c6814b09c42528287041e063c0794093814a0d441bd408b8116024c012410b81aa0a9a005c16103260d1c1b284f30386071400581ab042e0b92084c4dd01da05fa083c22503c10416112819e81f7089411040f584660fb2079c23107d903c611b83ec8127024c1f6408b81160fb2076c1fb07d9038e0ce83ec81c308741f640df84360fb206cc20107d9035e0ee83ec81ab073c1f640d383aa0fb2048c09107d90346085827d0111033e0ed83ec819b032401840c783460a8417840bb89120c4a05bc095047d02d623e83ec8167003c243406983e6053c12c80b3053a01a2059c14f03e61342058c0fd0555028609982dc813703f41584083802211a2013c083004d023622a8174810b03fc219408188f20fa203fc249071d01ee06980a880bf027402f4079823e00e203ac01100e7058c234403f807e041a02fc2a3064603e202dc05f00b500ee0f982b3042a068c0048361094204b4095808306be0bfc1a68485007e00ea035c4ad006901a618682c280c70ad412b82c280b700f4266401d803a016c13b801707d1006e00d83f080b70fc4264801b0039011e06f842a808b054c005817a803b081c00b81b1086e0fa200bc01700020fca00bc01d00c601d4163825305921374022804707c6038c0888113088e005c1e283cf02fe01ec06881e3027e036416d401d80c601d416484dd035a0f2400e8117041a0f6c0f183b3088e0b6c09c827e808b01d4031806b059207ac09e805300d2016c1f683c907d600f4022406b81be01a600e83ed07ce0f2408b83db088e11141f7406380de01d2030c03d03ea011602284cc80bf0c1c1a6803d0861005e00b83c680b7076c15382ab049a040a02ac2490551011e0008047023e048408483f6808f047c023805d023e048408483f4808f0b241d984dd02fd0116210849c806304bc04a84d306fd005600a8501047100560f784b4800b046c1f8400180aa000400a8053000a011c022850302be13d41f683ef024a02140184009809e016a000c00100aa075c03f80048003000400a8405024a013c004806100b70854039400980aa00141268450800b015400a80530012016c02f839f0a06057c00283d7024a) (ReplayFast.packedGroup 5 0xd5c1bb803f0017010c0d7400380160efc002800307de002c1df8017001e0f9401281d901ae0fac0c98013010e0fa200bc3e703be0032009c00b077e004c1f481d90009004e00183ef00d20fc2007c00b077e11e41f4800307de001401881df03a60f9c1f580690326021c1f8400b80060fbc02980490016003400983eb002e064c15580fd07a2004400c850307d2053c0b983410892003a00cc00b001a05a40b2400f802202dc00740178092002c02982ab01fa01ac1e840138016003402482ab01fa01ea005c00b005e002c06a83eb019e0f9c06983e900060fbc24a835f089213f2005c00b07ce07440eb804906960fac1f4804907a2004c135804f013a01841e4801707c604cc098810d05be079c07d401781de0bda009c3d107d60fa40d1804901420f8c0248003009e03bc02f82b90025003e1ed806901ce0fc415783c88017003c061801707d207341f5816100160c841c48243017209ac00c82f107a100661f5804900060fbc07e804f003201dc0a2811f026603dc07783e28033013c0b880450032083c10b82e100f20bfa00cc2f509e1002e1f5800307de05841a380b30536013c04f800a802f012400183ef00d2004e01183f0801f012400183ef0326005c1e8800f021e0fc4009842307d20a2c0a7847f04d60f2c1bb82dd0142090418c811f00da0f8a007c00307de064c029839107260e541ae841508920d0c00c83e9008e0fac279816106f6003c208826d048602f40a6821100990066034847f08460fc200bc00307de064c0088017072a0d0c279817307d6053c0e683e8802f004400183ef0092064c08783f10846004c26183e880270734211828b04d6137c0454003800600141df801d00060aac0018005002600341df83d10022005c1f2805d07b60f9416084b700360f8a00bc003001a05a4002801300e20efc04184c107b60fac21580188027000c00283bf00a200dc1e84003803e005c1f3800300c6104c1df83d1006a019a001c01f002e0f9c03283bf00aa01941df8013002e0f9c00f800307ca016c1f580d50552104c03e827d014d01f606e8295030d016e0d680650026005c00183e5003e06f4083805b07a203a413e80e280b7019400b805b07cd019600f801707ce07640e980d707d20fac0f9814f0346058410581af08260d5c1ad83d1082a0c0405182468027007c00b83e700060f9409983e3057203bc00983bf03a602041f580c700c9004e00b83e7003e004c02ac3e90826073403e401380060f9409983e301de0ae422a80eb026a047c00f801707ce004c1f580d50826029a00bc01f00a9000e00f801707ce000c032c41307a1005e0eb807f002d)))) (q (q (ReplayFast.packedGroup 4 0xf6c072808f07e207cc0078019082a063c24d840a803b006c1f7800307e600041f2800902d2085426081bb07a209ac07e80e905320a5c01981048037006c004800307e600bc01480d501a60fac04c83e88037007400183f300020f9400d83bf01fe002420c801e803b000c1f9800107ca006c1df80ff0012064c1f8847107d6085420c83e9029e0b4a00dc01d0792006c03783f08037002400d801f80d20fa200ec01b07d21114004401b80a60a04004816900060fcc215823a802f0c1c224834d0012053c25d8473008600ba006c0090022000c1f9800b00320c1c02c802b0041002600183f300360fc400e800d07ce075c1f480cf08b20aec15e81d107d6068c10a8017077e013c250836706be0d7417c834d06d606bc0aa82090012009c255401d80360fc400683e703ae0fa40e883eb0346033c00183f3042a005c1df804f09420d9c1af835d084a0be41a6836b076e0e9c1e4808f07de00242548261004e02fc09684ab04de10e402080e0803700341f381d107d6075c1f48017077e033c001803b07e5002e0a7834d089212ec00540198022053c165817306820d3422484bb00850056008814f03d607dc0fc83c9012203c40c7817306820d3422484bb008612cc00a40138022053c19f800f02e607ac0fc818f07920244078400f829e) (ReplayFast.packedGroup 3 0x2a401682fe801f002400d83ef003a092c1e88005077e004400183f302d2007c1f5842b07d20eb403983c9012e023c1f881f3001e006418c8415032a0034205827b0901007e00283bf0012006c1f7801d049601ea002c01b07de007412583d100060fcc004800107ca00c4238800503b206fc1f5401d8012000c1f9801b07de00041f2801d077e00c4238808507d60fa410a8161029e068c0f2848b06c605bc0c7834507a2090c074849a803b006c1f7800307e600041f28009003a042c1f584c107a203f407480ac803b014c00d83ef00060fcc00083e5001205a400e83eb0856106c1f483d1075a00441e48073012a)) (q (ReplayFast.packedGroup 2 0x2d40034003800a0efc01e800900360fbc00e824b07a200440b48165054a13041f58057001e006c1f7801d0496005c1e8400180360fbc00183f300020f941ed80e5001e002400e824b07a200141df801107920244047811102860fc4152811f013a004c00a8319082a0064005800d081600e4189804b04f6) (q (ReplayFast.packedGroup 1 0x600d83ef003a092c1e88003012a0002001c009000a0efc00d83ef003a092c03a83d08003006c1f78005077e0024007801d04960f4404b80010006) (ReplayFast.packedGroup 0 0x360fbc0048169003a092c1e88005077e00041f4842b000d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1570056 : (runProg 5 (evenMask 217) (s1570056,get4 s1570056 0) p1570056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  intro h26 h27 h28 h30 h44 h50 h52 h58 h59 h64 h66 h73 h90 h113 h128 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u124 := (R (R (R Z4031 u26 26) u60 60) u90 90)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u51 := (R (R (R Z4029 u26 26) u90 90) u115 115)
  have good : Claims4 f s1570056 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z2367,Z4078,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨Z775,Z2859,Z775,Z775⟩,⟨(R u124 Z1440 124),Z3385,(R u124 Z1440 124),(R u124 Z1440 124)⟩,⟨(R u37 Z1906 37),Z3784,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R u71 Z321 71),(R Z2430 u103 103),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z970,(R u57 Z2928 57),Z970,Z970⟩,⟨(R u27 Z1554 27),Z3578,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2061 u103 103),Z3854,(R Z2061 u103 103),(R Z2061 u103 103)⟩⟩,⟨⟨Z479,(R u51 Z2613 51),Z479,Z479⟩,⟨(R u71 Z1163 71),Z3158,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z3653,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2193 u44 44) u59 59),Z3945,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩⟩,⟨⟨Z635,(R u50 Z2771 50),Z635,Z635⟩,⟨Z1221,(R (R Z3262 u123 123) u128 128),Z1221,Z1221⟩,⟨(R u51 Z1773 51),Z3719,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨Z2271,Z4013,Z2271,Z2271⟩⟩⟩,⟨⟨⟨Z155,Z2374,Z4136,Z155⟩,⟨Z787,(R (R Z2881 u52 52) u64 64),Z787,Z787⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125),Z3434,(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125),(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125)⟩,⟨(R u101 Z1936 101),Z3791,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z2456 u44 44) u64 64),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u27 Z1565 27),Z3604,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2076 57),Z3873,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨(R u27 Z496 27),(R u124 Z2690 124),(R u27 Z496 27),(R u27 Z496 27)⟩,⟨Z1193,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z1193,Z1193⟩,⟨Z1712,Z3661,Z1712,Z1712⟩,⟨(R (R Z2219 u105 105) u123 123),(R (R Z3962 u26 26) u90 90),(R (R Z2219 u105 105) u123 123),(R (R Z2219 u105 105) u123 123)⟩⟩,⟨⟨Z685,Z2799,Z685,Z685⟩,⟨Z1226,Z3321,Z1226,Z1226⟩,⟨Z1818,Z3756,Z1818,Z1818⟩,⟨(R (R Z2325 u105 105) u125 125),(R (R Z4025 u26 26) u90 90),(R (R Z2325 u105 105) u125 125),(R (R Z2325 u105 105) u125 125)⟩⟩⟩,⟨⟨⟨Z161,Z2383,Z161,Z161⟩,⟨Z800,(R (R Z2885 u52 52) u64 64),Z800,Z800⟩,⟨(R u30 Z1502 30),Z3508,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2025,Z3826,Z2025,Z2025⟩⟩,⟨⟨(R u71 Z366 71),(R Z2482 u128 128),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1044 u5 5) u17 17),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R Z1044 u5 5) u17 17),(R (R Z1044 u5 5) u17 17)⟩,⟨Z1582,Z3616,Z1582,Z1582⟩,⟨(R (R Z2140 u44 44) u58 58),Z3880,(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u91 91),(R Z2722 u49 49),(R (R (R Z540 u67 67) u73 73) u91 91),(R (R (R Z540 u67 67) u73 73) u91 91)⟩,⟨Z1200,Z3225,Z1200,Z1200⟩,⟨Z1727,Z3670,Z1727,Z1727⟩,⟨(R u124 Z2257 124),(R (R Z3981 u26 26) u90 90),(R u124 Z2257 124),(R u124 Z2257 124)⟩⟩,⟨⟨(R u71 Z739 71),(R u51 Z2811 51),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z3328,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R (R Z1843 u44 44) u52 52),Z3762,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2340,(R (R Z4032 u26 26) u90 90),Z2340,Z2340⟩⟩⟩,⟨⟨⟨Z287,Z2392,Z287,Z287⟩,⟨(R (R Z885 u17 17) u26 26),(R Z2910 u128 128),(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨(R u30 Z1515 30),Z3572,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2034 u39 39),Z3830,(R Z2034 u39 39),(R Z2034 u39 39)⟩⟩,⟨⟨Z440,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z440,Z440⟩,⟨(R u7 Z1135 7),(R u57 Z3112 57),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1594,Z3620,Z1594,Z1594⟩,⟨(R (R Z2166 u105 105) u122 122),Z3884,(R (R Z2166 u105 105) u122 122),(R (R Z2166 u105 105) u122 122)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R u50 Z2764 50),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1210,(R (R Z3236 u59 59) u64 64),Z1210,Z1210⟩,⟨Z1749,Z3708,Z1749,Z1749⟩,⟨(R u124 Z2265 124),Z3995,(R u124 Z2265 124),(R u124 Z2265 124)⟩⟩,⟨⟨Z768,Z2821,Z768,Z768⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z3339,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨Z1869,Z3776,Z1869,Z1869⟩,⟨Z2348,Z4067,Z2348,Z2348⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2371,Z4110,(R u1 Z38 1)⟩,⟨Z776,Z2863,Z776,Z776⟩,⟨(R (R Z1441 u90 90) u91 91),Z3390,(R (R Z1441 u90 90) u91 91),(R (R Z1441 u90 90) u91 91)⟩,⟨(R u37 Z1907 37),Z3786,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u71 Z330 71),(R Z2432 u103 103),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z973,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z973,Z973⟩,⟨Z1557,Z3579,Z1557,Z1557⟩,⟨(R u57 Z2067 57),Z3861,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),(R (R (R Z490 u66 66) u73 73) u90 90),(R (R (R Z490 u66 66) u73 73) u90 90)⟩,⟨Z1182,(R (R Z3179 u58 58) u64 64),Z1182,Z1182⟩,⟨(R (R Z1656 u94 94) u128 128),Z3654,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2194 u44 44) u59 59),Z3956,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z2793,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨Z1222,Z3318,Z1222,Z1222⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),Z3721,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩,⟨(R u101 Z2304 101),(R (R Z4018 u26 26) u90 90),(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩⟩,⟨⟨⟨Z156,Z2375,Z156,Z156⟩,⟨Z794,(R Z2882 u52 52),Z794,Z794⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z3436,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u101 Z1937 101),Z3792,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z2458 u44 44) u64 64),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u27 Z1571 27),Z3613,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2080 57),Z3874,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨(R u27 Z499 27),(R u124 Z2691 124),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨Z1195,(R (R (R Z3208 u94 94) u125 125) u128 128),Z1195,Z1195⟩,⟨Z1723,Z3663,Z1723,Z1723⟩,⟨(R (R Z2220 u105 105) u123 123),Z3964,(R (R Z2220 u105 105) u123 123),(R (R Z2220 u105 105) u123 123)⟩⟩,⟨⟨(R Z699 u94 94),Z2806,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1228,Z3324,Z1228,Z1228⟩,⟨Z1831,Z3758,Z1831,Z1831⟩,⟨Z2329,(R (R Z4026 u26 26) u90 90),Z2329,Z2329⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z2385,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z804,Z2886,Z804,Z804⟩,⟨(R u30 Z1503 30),Z3509,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2028,Z3827,Z2028,Z2028⟩⟩,⟨⟨(R u71 Z367 71),(R Z2484 u128 128),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u30 Z1087 30),(R u57 Z3106 57),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1583,Z3617,Z1583,Z1583⟩,⟨(R (R Z2141 u44 44) u58 58),Z3881,(R (R Z2141 u44 44) u58 58),(R (R Z2141 u44 44) u58 58)⟩⟩,⟨⟨Z546,Z2753,Z546,Z546⟩,⟨Z1201,(R (R Z3232 u59 59) u64 64),Z1201,Z1201⟩,⟨(R u50 Z1728 50),Z3689,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u124 Z2259 124),Z3990,(R u124 Z2259 124),(R u124 Z2259 124)⟩⟩,⟨⟨(R u71 Z745 71),(R u51 Z2813 51),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u57 Z1254 57),Z3331,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z1844 u44 44) u52 52),Z3763,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2341,(R (R Z4033 u26 26) u90 90),Z2341,Z2341⟩⟩⟩,⟨⟨⟨Z293,Z2414,Z293,Z293⟩,⟨(R u51 Z924 51),(R Z2911 u128 128),(R u51 Z924 51),(R u51 Z924 51)⟩,⟨(R u30 Z1516 30),Z3574,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2054,Z3832,Z2054,Z2054⟩⟩,⟨⟨Z444,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z444,Z444⟩,⟨(R u7 Z1139 7),(R u57 Z3116 57),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1595,Z3645,Z1595,Z1595⟩,⟨(R (R Z2167 u105 105) u122 122),Z3885,(R (R Z2167 u105 105) u122 122),(R (R Z2167 u105 105) u122 122)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R u50 Z2765 50),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1212,(R (R (R Z3258 u123 123) u125 125) u128 128),Z1212,Z1212⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z3712,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u124 Z2266 124),(R (R Z3999 u26 26) u90 90),(R u124 Z2266 124),(R u124 Z2266 124)⟩⟩,⟨⟨Z770,(R u51 Z2824 51),Z770,Z770⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z3351,(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨Z1870,Z3780,Z1870,Z1870⟩,⟨Z2358,Z4071,Z2358,Z2358⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2372,Z4132,(R u1 Z39 1)⟩,⟨Z777,Z2869,Z777,Z777⟩,⟨Z1447,Z3432,Z1447,Z1447⟩,⟨(R u101 Z1932 101),Z3787,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2435,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R (R Z992 u28 28) u52 52),(R u124 Z3098 124),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u27 Z1560 27),Z3599,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2070 57),Z3866,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨Z493,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z493,Z493⟩,⟨Z1189,(R (R (R Z3205 u122 122) u125 125) u128 128),Z1189,Z1189⟩,⟨(R Z1657 u128 128),Z3656,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2195 u44 44) u59 59),Z3960,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z2794,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨Z1223,Z3319,Z1223,Z1223⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),Z3722,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115)⟩,⟨(R u101 Z2311 101),(R (R Z4019 u26 26) u90 90),(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩⟩,⟨⟨⟨Z158,Z2377,Z158,Z158⟩,⟨Z795,(R Z2883 u64 64),Z795,Z795⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),Z3439,(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,⟨(R u101 Z1939 101),Z3803,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z2460 u44 44) u64 64),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1018 u82 82) u83 83),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z1018 u82 82) u83 83),(R (R Z1018 u82 82) u83 83)⟩,⟨(R u27 Z1572 27),Z3614,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2117,Z3875,Z2117,Z2117⟩⟩,⟨⟨Z500,(R u124 Z2693 124),Z500,Z500⟩,⟨Z1197,(R (R (R Z3209 u94 94) u122 122) u125 125),Z1197,Z1197⟩,⟨(R u50 Z1724 50),Z3665,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u124 Z2252 124),Z3973,(R u124 Z2252 124),(R u124 Z2252 124)⟩⟩,⟨⟨(R Z702 u94 94),(R u51 Z2807 51),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1233,Z3325,Z1233,Z1233⟩,⟨(R (R Z1839 u44 44) u52 52),Z3759,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2330,(R (R Z4027 u26 26) u90 90),Z2330,Z2330⟩⟩⟩,⟨⟨⟨Z187,Z2388,Z187,Z187⟩,⟨(R u50 Z877 50),Z2892,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R u30 Z1504 30),Z3515,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2029,Z3828,Z2029,Z2029⟩⟩,⟨⟨(R u71 Z368 71),(R Z2486 u128 128),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1123 u82 82) u85 85) u94 94),(R u57 Z3110 57),(R (R (R Z1123 u82 82) u85 85) u94 94),(R (R (R Z1123 u82 82) u85 85) u94 94)⟩,⟨Z1588,Z3618,Z1588,Z1588⟩,⟨(R (R Z2143 u44 44) u58 58),Z3882,(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R u50 Z2754 50),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1202,(R (R Z3233 u59 59) u64 64),Z1202,Z1202⟩,⟨(R u50 Z1729 50),Z3690,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u124 Z2261 124),Z3991,(R u124 Z2261 124),(R u124 Z2261 124)⟩⟩,⟨⟨(R u71 Z749 71),Z2815,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z3333,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z1866,Z3764,Z1866,Z1866⟩,⟨Z2342,Z4063,Z2342,Z2342⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2418,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u51 (R u27 Z926 27) 51),(R u57 Z2924 57),(R u51 (R u27 Z926 27) 51),(R u51 (R u27 Z926 27) 51)⟩,⟨(R u30 (R Z1525 u26 26) 30),Z3575,(R u30 (R Z1525 u26 26) 30),(R u30 (R Z1525 u26 26) 30)⟩,⟨Z2055,Z3835,Z2055,Z2055⟩⟩,⟨⟨Z453,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z453,Z453⟩,⟨(R u7 Z1148 7),(R u57 Z3117 57),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1606,Z3651,Z1606,Z1606⟩,⟨Z2170,Z3886,Z2170,Z2170⟩⟩,⟨⟨Z597,(R u50 Z2766 50),Z597,Z597⟩,⟨Z1217,(R (R (R Z3259 u123 123) u125 125) u128 128),Z1217,Z1217⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z3716,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u124 Z2268 124),Z4001,(R u124 Z2268 124),(R u124 Z2268 124)⟩⟩,⟨⟨Z771,Z2841,Z771,Z771⟩,⟨(R u124 Z1438 124),Z3382,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3782,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,⟨Z2361,Z4072,Z2361,Z2361⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z2373,Z4133,Z141⟩,⟨Z778,(R (R Z2880 u52 52) u64 64),Z778,Z778⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),Z3433,(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R Z1494 u85 85) u89 89) u94 94)⟩,⟨(R u101 Z1934 101),Z3789,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u7 Z339 7),Z2437,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1562,Z3602,Z1562,Z1562⟩,⟨(R u57 Z2074 57),Z3868,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨Z494,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z494,Z494⟩,⟨Z1191,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z1191,Z1191⟩,⟨(R (R Z1658 u94 94) u128 128),Z3658,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2217 u105 105) u123 123),Z3961,(R (R Z2217 u105 105) u123 123),(R (R Z2217 u105 105) u123 123)⟩⟩,⟨⟨Z652,Z2795,Z652,Z652⟩,⟨Z1224,Z3320,Z1224,Z1224⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z3724,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115)⟩,⟨(R u101 Z2317 101),(R (R Z4022 u26 26) u90 90),(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩⟩,⟨⟨⟨Z159,Z2382,Z159,Z159⟩,⟨Z798,(R (R Z2884 u52 52) u64 64),Z798,Z798⟩,⟨(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125),Z3495,(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125),(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125)⟩,⟨Z2011,Z3823,Z2011,Z2011⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z2461 u44 44) u64 64),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1021 u83 83),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z1021 u83 83),(R Z1021 u83 83)⟩,⟨Z1581,Z3615,Z1581,Z1581⟩,⟨(R (R Z2138 u44 44) u58 58),Z3877,(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩⟩,⟨⟨(R u27 Z503 27),(R (R Z2696 u114 114) u115 115),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1199,Z3211,Z1199,Z1199⟩,⟨(R u50 Z1726 50),Z3666,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u124 Z2255 124),Z3976,(R u124 Z2255 124),(R u124 Z2255 124)⟩⟩,⟨⟨(R Z704 u94 94),Z2808,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3327,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R Z1842 u44 44) u52 52),Z3760,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2335,(R (R Z4030 u26 26) u90 90),Z2335,Z2335⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z2389,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u50 Z880 50),(R Z2907 u128 128),(R u50 Z880 50),(R u50 Z880 50)⟩,⟨(R u30 Z1514 30),Z3522,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2031,Z3829,Z2031,Z2031⟩⟩,⟨⟨(R u71 Z370 71),(R Z2487 u128 128),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1127 u82 82) u85 85) u94 94),(R u57 Z3111 57),(R (R (R Z1127 u82 82) u85 85) u94 94),(R (R (R Z1127 u82 82) u85 85) u94 94)⟩,⟨Z1589,Z3619,Z1589,Z1589⟩,⟨(R (R Z2164 u105 105) u122 122),Z3883,(R (R Z2164 u105 105) u122 122),(R (R Z2164 u105 105) u122 122)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R u50 Z2758 50),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1209,(R (R Z3234 u59 59) u64 64),Z1209,Z1209⟩,⟨(R u50 Z1732 50),Z3707,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u124 Z2263 124),Z3992,(R u124 Z2263 124),(R u124 Z2263 124)⟩⟩,⟨⟨Z758,(R u51 Z2817 51),Z758,Z758⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z3335,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z1868,Z3775,Z1868,Z1868⟩,⟨Z2346,Z4064,Z2346,Z2346⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),Z2427,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u51 (R u27 Z935 27) 51),(R u57 Z2925 57),(R u51 (R u27 Z935 27) 51),(R u51 (R u27 Z935 27) 51)⟩,⟨Z1553,Z3577,Z1553,Z1553⟩,⟨(R Z2059 u103 103),Z3841,(R Z2059 u103 103),(R Z2059 u103 103)⟩⟩,⟨⟨Z455,(R (R (R u50 Z2567 50) u52 52) u58 58),Z455,Z455⟩,⟨(R u7 Z1149 7),(R u57 Z3118 57),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z3652,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2191 u44 44) u59 59),(R (R Z3942 u26 26) u90 90),(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩⟩,⟨⟨Z628,(R u50 Z2770 50),Z628,Z628⟩,⟨Z1220,(R (R (R Z3260 u123 123) u125 125) u128 128),Z1220,Z1220⟩,⟨Z1765,Z3718,Z1765,Z1765⟩,⟨(R u124 Z2269 124),Z4008,(R u124 Z2269 124),(R u124 Z2269 124)⟩⟩,⟨⟨Z774,(R (R (R Z2855 u103 103) u115 115) u117 117),Z774,Z774⟩,⟨(R u124 Z1439 124),Z3384,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3783,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117)⟩,⟨Z2365,Z4075,Z2365,Z2365⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1570056 ok1570056)
