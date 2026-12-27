import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2479467 : Store4 := (node (node (node (node (node (lf 155653) (lf 95119098552453) (lf 1794253) (lf 7986798647)) (node (lf 1187857) (lf 1053937981860438178) (lf 999917878962176150) (lf 3326231)) (node (lf 118209782210711) (lf 12550824099) (lf 17248805081) (lf 117658213859356)) (node (lf 4228112411) (lf 35738356260913) (lf 549499634860179498) (lf 4228112411))) (node (node (lf 13221568645) (lf 100616656707747) (lf 8707854109071898083468) (lf 1153060609204256988)) (node (lf 1543675923) (lf 3288719399) (lf 6376104027) (lf 3260715)) (node (lf 101715094446217) (lf 106115288719513) (lf 7181492323) (lf 116561118134336)) (node (lf 18143888220177) (lf 55530505183301) (lf 8523735147) (lf 18143888220177))) (node (node (lf 40134926082057) (lf 26391030841380) (lf 14698586323) (lf 140754603065566)) (node (lf 10182981046450943836164) (lf 3288719405) (lf 68725718491165) (lf 3293511)) (node (lf 120409073885339) (lf 102816283967642) (lf 130307497681093) (lf 120409073885339)) (node (lf 10805813393) (lf 125908377182341) (lf 901168) (lf 10805813393))) (node (node (lf 95117487743109) (lf 1400875) (lf 9003002018649834406084) (lf 3350935)) (node (lf 30238650343447) (lf 106114751783081) (lf 139103053717661) (lf 3277151)) (node (lf 2213753419977885646860) (lf 35738356211759) (lf 128108608413863) (lf 2213753419977885646860)) (node (lf 12013838499) (lf 44535120453641) (lf 2007219) (lf 12013838499)))) (node (node (node (lf 1335429) (lf 1368103) (lf 1679437) (lf 8389615707)) (node (lf 3288604689) (lf 270242368941490188) (lf 14564384981) (lf 3178785)) (node (lf 963870386419851410) (lf 279253416822489110) (lf 17248788689) (lf 1490998)) (node (lf 6375858207) (lf 35738289143856) (lf 16040943787) (lf 6375858207))) (node (node (lf 11074183301) (lf 127005875314855) (lf 1513254010118275088) (lf 139104597410012)) (node (lf 10403094675) (lf 4228243495) (lf 4501428942933745877018) (lf 3195197)) (node (lf 7969822186296669536392) (lf 105565532897432) (lf 15504023779) (lf 138552693194836)) (node (lf 10625473221738958618640) (lf 55530236715013) (lf 8523735087) (lf 10625473221738958618640))) (node (node (lf 84122371432581) (lf 97318121824421) (lf 14698569875) (lf 17249067201)) (node (lf 86321931657349) (lf 35737416605737) (lf 16980353243) (lf 3244363)) (node (lf 837756402579759250) (lf 68723570860077) (lf 9003074085041039229092) (lf 837756402579759250)) (node (lf 12953329817) (lf 1630279) (lf 974947) (lf 12953329817))) (node (node (lf 112710479093893) (lf 10994736874783114616866) (lf 9003002017000365523092) (lf 3178765)) (node (lf 47832446984211) (lf 106114751733905) (lf 69825364418591) (lf 3309923)) (node (lf 121506572230805) (lf 69823350956063) (lf 1044962122311188646) (lf 121506572230805)) (node (lf 24741763391523) (lf 43985364631560) (lf 134155586912434) (lf 24741763391523)))) (node (node (node (lf 2483101701) (lf 56628003282983) (lf 5167947789) (lf 8523833403)) (node (lf 14026940557) (lf 130303739125901) (lf 14564384921) (lf 3195173)) (node (lf 18143619751945) (lf 531458844581478422) (lf 1153043565163249824) (lf 1736788)) (node (lf 10671579287) (lf 141300197695665) (lf 139104127639725) (lf 10671579287))) (node (node (lf 1122313) (lf 819750800968704162) (lf 114912656949392) (lf 572024230805094494)) (node (lf 15944596496403) (lf 16040468655) (lf 999920078253867162) (lf 3277119)) (node (lf 32437539397651) (lf 34638710399019) (lf 15504007331) (lf 32437539397651)) (node (lf 10805829789) (lf 11953940561512800755716) (lf 140203773485231) (lf 10805829789))) (node (node (lf 110512261111941) (lf 128105521160357) (lf 50583239802948) (lf 3187075)) (node (lf 702645114753925252) (lf 3288702993) (lf 139103053766813) (lf 3178833)) (node (lf 51129505521691) (lf 68723839311901) (lf 9003074085041038983332) (lf 51129505521691)) (node (lf 2885984291) (lf 179227241136199) (lf 1007699) (lf 2885984291))) (node (node (lf 918828892453732493) (lf 129204361732267) (lf 531476438915366982) (lf 3244303)) (node (lf 10256777044239291965458) (lf 3959873587) (lf 17114587355) (lf 3252619)) (node (lf 990878240020267148) (lf 69823216705583) (lf 128108608659625) (lf 990878240020267148)) (node (lf 55528357437477) (lf 8560262142083443769540) (lf 1040503) (lf 55528357437477)))) (node (node (node (lf 4630814725) (lf 56628540203047) (lf 15906480325) (lf 8389607484)) (node (lf 11879587985) (lf 1062946280693907596) (lf 119311307448473) (lf 3227943)) (node (lf 17593863929864) (lf 828762948696850582) (lf 1859683) (lf 2064508)) (node (lf 1318945) (lf 140750441808032) (lf 139104127393965) (lf 1318945))) (node (node (lf 40134925950981) (lf 26940786663461) (lf 5704933395) (lf 572022031244836926)) (node (lf 46731190542357) (lf 1071953480082866342) (lf 68725718605853) (lf 3227973)) (node (lf 87421711769747) (lf 102816351084699) (lf 6778798148) (lf 87421711769747)) (node (lf 88521223381137) (lf 125908377215173) (lf 139654017663150) (lf 88521223381137))) (node (node (lf 900812294115631236) (lf 8560081976655523119240) (lf 50583239688212) (lf 3260675)) (node (lf 1237015) (lf 4362477585) (lf 16980353229) (lf 3178845)) (node (lf 51129505521685) (lf 35738356244535) (lf 531485236082262054) (lf 51129505521685)) (node (lf 6644129827) (lf 15436792007) (lf 679987) (lf 6644129827))) (node (node (lf 1302673) (lf 102816082649251) (lf 122610110881991) (lf 3178773)) (node (lf 118208171548823) (lf 3959840787) (lf 1144036915530088606) (lf 1245208)) (node (lf 2214846487) (lf 96111964126363120197550110) (lf 128108541313192) (lf 2214846487)) (node (lf 10773348923200854310916) (lf 8560262142083443769480) (lf 8523800679) (lf 10773348923200854310916))))) (node (node (node (node (lf 286739) (lf 125905692598437) (lf 1925325) (lf 7986667575)) (node (lf 2214731785) (lf 1417261) (lf 972895731106496662) (lf 3195163)) (node (lf 819742003801809042) (lf 12550824083) (lf 14967054497) (lf 138548935098396)) (node (lf 6375596059) (lf 35738356260897) (lf 16040960235) (lf 6375596059))) (node (node (lf 10000375941) (lf 127004935774371) (lf 1712209) (lf 140754468897004)) (node (lf 1812127763) (lf 4228259887) (lf 8255152219) (lf 3309867)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 6913024035) (lf 117660629778496)) (node (lf 35736342732825) (lf 42336097181701) (lf 7449960495) (lf 35736342732825))) (node (node (lf 9740061028098951421956) (lf 22542538801160) (lf 14295916691) (lf 17114710238)) (node (lf 86321931657363) (lf 35737416622121) (lf 12839352759550854397980) (lf 3342663)) (node (lf 102815008776339) (lf 35738222026797) (lf 134706081112293) (lf 102815008776339)) (node (lf 12953329821) (lf 954875284611965060) (lf 7382630448) (lf 12953329821))) (node (node (lf 95118293082253) (lf 58827831877675) (lf 8117540287063797563540) (lf 3178761)) (node (lf 47830836387863) (lf 106114751766697) (lf 1826911) (lf 3318163)) (node (lf 3394471143134332141580) (lf 35738356211743) (lf 131407143297191) (lf 3394471143134332141580)) (node (lf 11476983971) (lf 44535120437257) (lf 1859795) (lf 11476983971)))) (node (node (node (lf 10872832132) (lf 30239321546787) (lf 5436448837) (lf 8389615675)) (node (lf 5436088337) (lf 97318390292645) (lf 119311441764553) (lf 3211553)) (node (lf 1253401) (lf 531458844581576742) (lf 17248755873) (lf 1523770)) (node (lf 3468267126628559306774) (lf 35738289143840) (lf 1071986469458690218) (lf 3468267126628559306774))) (node (node (lf 13221666949) (lf 100617059360931) (lf 14027432137) (lf 2089087)) (node (lf 12013707411) (lf 7449468967) (lf 14832853147) (lf 3244349)) (node (lf 7969822190145161576584) (lf 101717040758936) (lf 15772459235) (lf 138553766936676)) (node (lf 10625612834976808796176) (lf 55531042086981) (lf 13503584176538450182190) (lf 10625612834976808796176))) (node (node (lf 92918464454789) (lf 101716168335525) (lf 1744981) (lf 17249050817)) (node (lf 117108525703317) (lf 26941055115281) (lf 14832853149) (lf 3260747)) (node (lf 981871590655615122) (lf 68723570860061) (lf 8707908163813707907236) (lf 981871590655615122)) (node (lf 12953329809) (lf 56630687899719) (lf 974931) (lf 12953329809))) (node (node (lf 112711552835717) (lf 10994736881380318609451) (lf 9003002018649834291348) (lf 3195149)) (node (lf 47832447049751) (lf 797232803100295312) (lf 1576312102422495262) (lf 3211631)) (node (lf 720662262378037388) (lf 34638576148527) (lf 1071984270166769830) (lf 720662262378037388)) (node (lf 55528088969251) (lf 43985364615176) (lf 16980549861) (lf 55528088969251)))) (node (node (node (lf 4630585349) (lf 56628540153895) (lf 14027432133) (lf 8255266875)) (node (lf 10805715081) (lf 130304007577765) (lf 119311441666201) (lf 3227941)) (node (lf 17593863946260) (lf 4353710854812276670486) (lf 1153043565163184288) (lf 1753174)) (node (lf 14966579355) (lf 106115221553312) (lf 139104127590605) (lf 14966579355))) (node (node (lf 22541129293829) (lf 1035923583082487970) (lf 1728595) (lf 572024230805094462)) (node (lf 46730922074131) (lf 11745452199) (lf 1810525) (lf 3350935)) (node (lf 50031738724379) (lf 4501284810151336230954) (lf 15772442787) (lf 50031738724379)) (node (lf 106113677910169) (lf 117111747322053) (lf 140203773452463) (lf 106113677910169))) (node (node (lf 92919001391241) (lf 128105521160329) (lf 50583239802900) (lf 3195139)) (node (lf 954848893111279762) (lf 35737416572945) (lf 14832804045) (lf 3211601)) (node (lf 51129237069845) (lf 68723570745373) (lf 1892455) (lf 51129237069845)) (node (lf 6644080675) (lf 127008023060679) (lf 1007667) (lf 6644080675))) (node (node (lf 385041) (lf 102815948431523) (lf 531476438915366934) (lf 3260687)) (node (lf 100615582834835) (lf 3691405347) (lf 17114587351) (lf 3187075)) (node (lf 990879889489035404) (lf 69823216705567) (lf 128108608430249) (lf 990879889489035404)) (node (lf 55528088969221) (lf 7969930299079227113608) (lf 974951) (lf 55528088969221)))) (node (node (node (lf 9463472261) (lf 10847144907794660253730) (lf 13758931085) (lf 68727664771132)) (node (lf 14027202705) (lf 1062944631225090188) (lf 14564270233) (lf 3309863)) (node (lf 88520954929301) (lf 101167352037526) (lf 6913040483) (lf 2080894)) (node (lf 18144022470681) (lf 1153027619828400288) (lf 1067481769849749676) (lf 18144022470681))) (node (node (lf 22541666230281) (lf 22542605918217) (lf 6107619411) (lf 140754603065566)) (node (lf 46730922074117) (lf 1450033) (lf 68725718556749) (lf 3342661)) (node (lf 102815008792731) (lf 12550815914) (lf 6778798116) (lf 102815008792731)) (node (lf 106113677893785) (lf 117111478853765) (lf 139654017630382) (lf 106113677893785))) (node (node (lf 1155085) (lf 8560118005452542083208) (lf 119311307530437) (lf 3285391)) (node (lf 17044108140563) (lf 91880723694654925561987088) (lf 14832738461) (lf 3277149)) (node (lf 51129505521677) (lf 35738356244527) (lf 531481387455791142) (lf 51129505521677)) (node (lf 3615787041520735256611) (lf 1646665) (lf 549504032302579762) (lf 3615787041520735256611))) (node (node (lf 1433745) (lf 129204361715875) (lf 122610110881943) (lf 3277077)) (node (lf 118209782161559) (lf 12550856883) (lf 14967087321) (lf 139648178307096)) (node (lf 4228128799) (lf 96114251527134608856825886) (lf 128108407095464) (lf 4228128799)) (node (lf 95119098552483) (lf 8560262142083443753096) (lf 8523800663) (lf 95119098552483))))) (node (node (node (node (lf 141839281831940) (lf 125905424130181) (lf 1925339) (lf 8523849851)) (node (lf 3288473609) (lf 33538393350181) (lf 999917878962077846) (lf 3244315)) (node (lf 963857191877664914) (lf 1499191) (lf 17248805073) (lf 1376296)) (node (lf 4228112407) (lf 35738356162593) (lf 15906726115) (lf 4228112407))) (node (node (lf 11074117765) (lf 100617059377319) (lf 5436448841) (lf 140754468896988)) (node (lf 3025491222364862709779) (lf 7449485359) (lf 8255168603) (lf 3178801)) (node (lf 7969714099905612644488) (lf 106115288604825) (lf 7181459491) (lf 138551351017536)) (node (lf 35736342732817) (lf 55531042054213) (lf 8523735143) (lf 35736342732817))) (node (node (lf 9740205143287027277828) (lf 26391030841352) (lf 14698602707) (lf 17249067261)) (node (lf 117108257235091) (lf 3288719401) (lf 12839492372788972978204) (lf 3162443)) (node (lf 120409073901723) (lf 35738222026781) (lf 130307766132933) (lf 120409073901723)) (node (lf 106113677861009) (lf 1026932878649892996) (lf 655408) (lf 106113677861009))) (node (node (lf 112710479126669) (lf 58827831861283) (lf 9003002018649834406036) (lf 3227913)) (node (lf 47832447000599) (lf 97318390276241) (lf 69825364451415) (lf 3342687)) (node (lf 3394471141484863324172) (lf 69823350956087) (lf 1071984270166999238) (lf 3394471141484863324172)) (node (lf 8338730055520019054755) (lf 43985364631620) (lf 1859763) (lf 8338730055520019054755)))) (node (node (node (lf 1089541) (lf 56627600613411) (lf 6241787981) (lf 8523833451)) (node (lf 5436219409) (lf 97318390292621) (lf 119311441764505) (lf 3326241)) (node (lf 18143619768341) (lf 531458844581576726) (lf 1153043565163249872) (lf 1572928)) (node (lf 10805829787) (lf 35738289045536) (lf 139104127639781) (lf 10805829787))) (node (node (lf 13221798021) (lf 127005875298467) (lf 14027432081) (lf 69827243532351)) (node (lf 10403111059) (lf 7449600047) (lf 14967070875) (lf 3277117)) (node (lf 7969822190145161560200) (lf 105565532782744) (lf 15369789603) (lf 7969822190145161560200)) (node (lf 88521357631641) (lf 55531042021381) (lf 140203773485287) (lf 88521357631641))) (node (node (lf 92919001325701) (lf 101716705222823) (lf 51132995624981) (lf 141304291885248)) (node (lf 117108257235077) (lf 3288703017) (lf 139103053766869) (lf 3293515)) (node (lf 981886983952621714) (lf 35738221912093) (lf 9003056068993060733092) (lf 981886983952621714)) (node (lf 1335331) (lf 179226167279687) (lf 974899) (lf 1335331))) (node (node (lf 112711552966797) (lf 96218878664867) (lf 1761367) (lf 3162383)) (node (lf 10256632915856673923090) (lf 864788446912512144) (lf 1576329145188302878) (lf 3285391)) (node (lf 990879889489084564) (lf 34638576148511) (lf 1071983720075411622) (lf 990879889489084564)) (node (lf 55528357404707) (lf 128107668906183) (lf 16980549845) (lf 55528357404707)))) (node (node (node (lf 4630618117) (lf 30239724199971) (lf 15906513101) (lf 2072701)) (node (lf 11879456905) (lf 792728653582860428) (lf 14564368585) (lf 3309861)) (node (lf 13745371906056) (lf 101167352135846) (lf 1153043564894748832) (lf 1867876)) (node (lf 14966579351) (lf 140750441873584) (lf 139104127590573) (lf 14966579351))) (node (node (lf 22541666164741) (lf 1035927981128999074) (lf 5839167571) (lf 572024230804963390)) (node (lf 46731190509587) (lf 16040452267) (lf 68725718605909) (lf 3178821)) (node (lf 10404368998033204142098) (lf 4501284810151336230938) (lf 1876069) (lf 10404368998033204142098)) (node (lf 10805829785) (lf 125907840344261) (lf 139654017663206) (lf 10805829785))) (node (node (lf 110511187435657) (lf 6789194545579406164104) (lf 46734747664404) (lf 3227907)) (node (lf 954846693886673028) (lf 4362477609) (lf 16980353237) (lf 3244369)) (node (lf 51131384569883) (lf 11658630518499585654812) (lf 61029808136231) (lf 51131384569883)) (node (lf 2886000675) (lf 14362935495) (lf 811091) (lf 2886000675))) (node (node (lf 385055) (lf 129204227498147) (lf 531472590289027094) (lf 3293455)) (node (lf 118207768879251) (lf 3691405331) (lf 14967038111) (lf 3219847)) (node (lf 1302559) (lf 69823216672815) (lf 128108474212521) (lf 1302559)) (node (lf 55528357404677) (lf 8560226109437932765320) (lf 974935) (lf 55528357404677)))) (node (node (node (lf 10000343173) (lf 10847144912193109418018) (lf 15906611405) (lf 68727664771132)) (node (lf 7674638256168252833928) (lf 1062946280693858444) (lf 977398781112287384) (lf 3326247)) (node (lf 88520954929289) (lf 100617260679318) (lf 7181475939) (lf 102266795671606)) (node (lf 35736342749213) (lf 1153027619828400288) (lf 1957999) (lf 35736342749213))) (node (node (lf 40133852274697) (lf 26940786663433) (lf 5839151123) (lf 17181958382)) (node (lf 46731190509573) (lf 26941189365801) (lf 51132995575837) (lf 3211591)) (node (lf 102814874558611) (lf 12550815898) (lf 55531914428452) (lf 102814874558611)) (node (lf 10805813401) (lf 125907571875973) (lf 7449747505) (lf 10805813401))) (node (node (lf 9887797121270329483268) (lf 8560118009301034123400) (lf 121510330785989) (lf 3293443)) (node (lf 30238247673875) (lf 97318524526761) (lf 16980353181) (lf 3162463)) (node (lf 51131384602653) (lf 35738356244511) (lf 531485236082032678) (lf 51131384602653)) (node (lf 11208532131) (lf 44535120453701) (lf 2007267) (lf 11208532131))) (node (node (lf 1433759) (lf 129205167055019) (lf 122609976533143) (lf 3227927)) (node (lf 100615985488019) (lf 12282388643) (lf 17248805085) (lf 1277980)) (node (lf 6375612447) (lf 96114251522628260181950494) (lf 1925227) (lf 6375612447)) (node (lf 125905424130211) (lf 876635) (lf 8523800631) (lf 125905424130211))))) (node (node (node (node (lf 1204357) (lf 125905692565637) (lf 15705260236) (lf 8389615723)) (node (lf 5435957257) (lf 216197523944275980) (lf 999917328870719638) (lf 3277083)) (node (lf 963870386419859607) (lf 34638307581975) (lf 17248788697) (lf 1409068)) (node (lf 6375596055) (lf 35738221944865) (lf 15906726059) (lf 6375596055))) (node (node (lf 13221601413) (lf 127005338443943) (lf 5436416017) (lf 140754468831452)) (node (lf 10134659219) (lf 7449468971) (lf 6376087579) (lf 3178813)) (node (lf 7969822190145161576596) (lf 105565532897448) (lf 13060772241828668530722) (lf 138551887888456)) (node (lf 35736342700049) (lf 46734143692805) (lf 7449927727) (lf 35736342700049))) (node (node (lf 9740205152083120300036) (lf 26391030824968) (lf 14430134419) (lf 141304359002305)) (node (lf 117108525670547) (lf 4362477615) (lf 14832853205) (lf 3195211)) (node (lf 120409073868947) (lf 68723839311931) (lf 9003074085041039229124) (lf 120409073868947)) (node (lf 10805780625) (lf 1026937276964839556) (lf 1007735) (lf 10805780625))) (node (node (lf 95118293049477) (lf 10994520702001000833058) (lf 9002984002601856041108) (lf 3326217)) (node (lf 30238650327059) (lf 106114751766673) (lf 69825364451359) (lf 3228003)) (node (lf 88521223397525) (lf 69823350956079) (lf 1071984270166999206) (lf 88521223397525)) (node (lf 1351717) (lf 40136872591368) (lf 1728691) (lf 1351717)))) (node (node (node (lf 1409359877) (lf 30239724216359) (lf 6241755205) (lf 8523833435)) (node (lf 9731940489) (lf 130304007577771) (lf 14564384969) (lf 3178789)) (node (lf 13745439023113) (lf 531454995955236886) (lf 999920078052524192) (lf 1638472)) (node (lf 10805829783) (lf 35738154827808) (lf 130307900350637) (lf 10805829783))) (node (node (lf 7231862348606289805445) (lf 127005875364007) (lf 14027399313) (lf 69826438225983)) (node (lf 1220629) (lf 11879702695) (lf 14698569883) (lf 3326269)) (node (lf 1269787) (lf 1531963) (lf 15772475619) (lf 1269787)) (node (lf 106113677910173) (lf 11953868503918762827780) (lf 131407411994799) (lf 106113677910173))) (node (node (lf 110511187370117) (lf 128104984289447) (lf 51132995510293) (lf 3162371)) (node (lf 117108525670533) (lf 4362477613) (lf 121510733455517) (lf 3342667)) (node (lf 1286173) (lf 68723839311917) (lf 9003074083391570215076) (lf 1286173)) (node (lf 2617548835) (lf 179227241021511) (lf 1007715) (lf 2617548835))) (node (node (lf 918828891648401540) (lf 102816082665643) (lf 52232641372183) (lf 3211535)) (node (lf 10256777031044749778962) (lf 1466419) (lf 14967070935) (lf 3309935)) (node (lf 990879889489084556) (lf 69823216705591) (lf 128108608659657) (lf 990879889489084556)) (node (lf 24741763391493) (lf 114912455598217) (lf 16443547861) (lf 24741763391493)))) (node (node (node (lf 2483200005) (lf 56628540137507) (lf 14027432077) (lf 8389607516)) (node (lf 14026940553) (lf 1062946280693907620) (lf 14564368537) (lf 3211559)) (node (lf 17593863946248) (lf 101167352135830) (lf 1153042465383121056) (lf 1884262)) (node (lf 999887088878043286) (lf 140750441873568) (lf 130307497500845) (lf 999887088878043286))) (node (node (lf 40133852209157) (lf 1384489) (lf 6107603027) (lf 572024230268092478)) (node (lf 15944596496389) (lf 16040452263) (lf 51133398294557) (lf 3195205)) (node (lf 10404369013426501156891) (lf 4501284809600976371738) (lf 55531981545509) (lf 10404369013426501156891)) (node (lf 12953329823) (lf 112713432342661) (lf 131407344877742) (lf 12953329823))) (node (node (lf 110512261243017) (lf 8560118009301034123428) (lf 414377900465750036) (lf 3252619)) (node (lf 954848893111279748) (lf 3288670225) (lf 14832803997) (lf 3342673)) (node (lf 33537319477269) (lf 11658900734477227884572) (lf 531485236082262086) (lf 33537319477269)) (node (lf 6644097059) (lf 15436677319) (lf 811059) (lf 6644097059))) (node (node (lf 148437157003280) (lf 129205167038635) (lf 531476438915268630) (lf 3326223)) (node (lf 100615985504407) (lf 3959840803) (lf 17114587295) (lf 85772107743256)) (node (lf 2214846491) (lf 69823216672799) (lf 128108541542600) (lf 2214846491)) (node (lf 10773096719422698307588) (lf 8560262138234951729288) (lf 974903) (lf 10773096719422698307588)))) (node (node (node (lf 11074084997) (lf 96218610196643) (lf 15906480269) (lf 8389361724)) (node (lf 1204243) (lf 1433647) (lf 1794139) (lf 3244331)) (node (lf 101715631349911) (lf 106115288719529) (lf 6778806307) (lf 117659958689846)) (node (lf 35736342749209) (lf 1613893) (lf 7449960551) (lf 35736342749209))) (node (node (lf 40134926016521) (lf 26940786647049) (lf 14430150867) (lf 17181958366)) (node (lf 10182728842672787832836) (lf 35737416622125) (lf 68725718556701) (lf 3227975)) (node (lf 120407060603027) (lf 12550750362) (lf 6778552356) (lf 120407060603027)) (node (lf 106113677893777) (lf 125908377247941) (lf 901200) (lf 106113677893777))) (node (node (lf 86321394720901) (lf 8560118009301034107016) (lf 117112149942421) (lf 3326211)) (node (lf 47830433718291) (lf 106114751783085) (lf 139103053717709) (lf 3211615)) (node (lf 51131384569877) (lf 69823350956091) (lf 131407277777095) (lf 51131384569877)) (node (lf 11476967587) (lf 40136939708425) (lf 2007251) (lf 11476967587))) (node (node (lf 11678236816) (lf 129205167022243) (lf 999917878962176198) (lf 3277079)) (node (lf 118209782145171) (lf 12282388627) (lf 14967087265) (lf 116558702215196)) (node (lf 2080595991) (lf 1581121) (lf 7449960491) (lf 2080595991)) (node (lf 125905692565667) (lf 181426532859980) (lf 7986798679) (lf 125905692565667))))))
set_option maxRecDepth 524288 in
private def p2479467 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x90a451c67707a1228616785c4913f15342a48419078522760f88246913717f41854899832202b4084489780c60a52090c2590242095a3c9c5dd0f251e561728794912b0bec3f1489386420e4c35280f7111d224617183250725223e17d8316911b0c0c42c8406911717bc29585e88d9b0c0c366472d8bde1cb2444c41d083211a2443c2fb06752216025809c90f70b7c17386ec8deb14742ed46f38a3e176a378c5ef0a9d1bb603f86e982760cfa373c61f0c3212e426086070d911b8e18083408dbb17842f384688d9b0c0400546b38c0621ea357c6b30d5d1a76359869c8d1b1acc34646818d661a02333c6b30ccd0ffe37183fe80ef1b8c03b40058dc60012360c6e30d81196637686588ce31bc433846998de21a62349c6f10d2519f6378867c8d7f1bc435f46c78dea1b1a329c6f50ca51ade37a86b68d531bd4354466b8dea19aa336c6f30cd919d637986dc8a4f1ba429346718dce149a1ffc6cd07fd01de33a80768cdb19b403b465d8ce201da002c65d0009196632c8004842f17fc10b45438a52150a420c32310811e9e17d87a68e5f1804397454b8ae2152a40bc441102d1f562c887d4904f0bec3d247a985e21ea23e0c5ef0f810ad615a882690a3192427b864110a2144a441c5a51103146c2ac487f901a186a43ec3d30ac921ee21a887981ca11ca408c3d3102119ce33980768d6318cc2e082c50d6121de21c85da8d6318c42e0818905ae0de6358837890eb0394187476987fe1da436f46538ca60012439c04b04a921c62d286328a87159c2a185e890df16fc2e285a105ae1daa436c3a507c921ae29681e490d3175c29d486784120c3a432c27306751a1613a81e48cab04d400286550d09218e271847e90c303ec242485f80ae04b242ec5e30b15216e17d885984ee0cea42bc4e909ca1daa42ac59d0b7d214e03b866d0de61a22428c4230b3a170a348c6970dea1a42427c3d30909213632886b486f70dec358c6b100ed19ce37686728e3f17d42fb871e909706641cc484980fe0b7c1cc4847886a1142422c0f50901152e10185290a95210e06c87ac90830c5c18a80f70f2120fe1128314907b160c203475d8b3a1d7241dc0c902591df6174877c907310d41e58474906f014c04e48358c36174422845518aa217742a54833879220c621a84748f8b01443e2482f8c0a186a416c0d9090120ae06c882989c61202413c5890501209613981e49047181431a464f8de6193c00246b98de21ae2410c0e50229207e02b825c903b037408a46658de2199240dc31f0efd206617183948d9f1b3c1ff4817899a12c2235c5e708cd118e23185df08d5205621a8813874a1152408c05707ed203e29085230e7520260188808901b1744229480b81c203743a0480984120912403c0e50c060c32402c3cb0ab51a9617382df00fd0b6e16d86a500ed200e167838e8cdf19bc03b480187961ffe28d85568ffb0b241c7414d832605323fdc0770da21bcc33647f984520c523fbc43508a51fd61a287f28d931b241ff47f383460e2a3f8c3a50a7d1fbe10482408fdb14f42ea84548fd703ec18b47e9808204623f3c0fb06460c5a3f2c5710a91047608e82548fc7088418a47e1877e153a3efc1ef048d1f761a183888d971b6c32dc3ff0cb61b2a1b5c20f06d60c2a3edc04102291f661de854c8c3b18743ebc5cf0a751f5613b829a8f7314a42b887b88fa71efc102825b0a92153420c802107851d4e0da87528fa314a41e9856f0ad11d2e300874a8f9f14ec2e786188f9b084c12047cb8426090a3e4c2fb06791f1e192839a86fb01dc1be86b18ce61bb435847c5840a096a3e1c3bf08c11f0629483b90ade15323dfc5ef040a0f042a647bd81ee01fa3ddc44108c11ee60fe85488f6f0d9431a47b58c0a185a362c0cd08cd026604c82b100fd194632886c507fd1ece28d853a842f0c3418580e90432085c3a047b187b215cc1ea47af8b0616e415a833a8f5b10d4239463987ce021c1f246378c72171c31b47ab8b9a174c31a479b85c61e6a3d4c5fd06de0c323d3c7a50f2e01fa3d2c26f06751e8e1dc85468f430f4c24346c78d8e0ffa3cfc6450f3b13cc31f479b83f609523ccc2fb0f2f04ec19e479585ba01fa3c9c5e308c91e46112807e8f1f07f412d478d8b2a15223c5c22904b51e263b887128f0f0f4c24147858c0a18623c1c60b0c351e062f783b90a991dfe112831a8efb0b8403f477b888211923bcc3f907ee104c1e347738bde178c296877308cd1a0e37a86828eef17ac2ca86228eeb0c943864773818a002a3b8c43508a91a8637686a08edf064c0a5476d86de18d23b5c07707fe19bc3b4c6f50d8d116e2f1845b0a991d9e1b283888ecb10fc24147638a5215c42b347618b4a17023afc1a3071d1d7627186308eb7084c2ac4759887e11fa3abc0c5088611923aac4bf0c351d4e0e3807e8ea301dc023866d0de6198a3a7c6010ab2175c187474d80c60a7233bc6c30cc301dc33086768e97084c1854749873e1152398c6010e611d1e22485e88e8b146c3a1c1f10a751d0600280770ca61bd43374657800a195632b86548e7f0364186473d87561cee00283ff0caa1bc436447398c16186232fc0050cc2197a39bc60b068e1862352c66d0de61a9239ac1c1036201fa399c1c307311cc610985590bae0c2a397c2190b4e1562396c3b908c1) (ReplayFast.packedGroup 6 0x12ec25a8619069608fc29b86c70ca205dc2d186bd0d161b4c37586b5035601d40be817908f21f6c08a83cd085200d42df85c5076216ac11e84550be617542ad4941848e2146327885092170b1448548ef8d92147c32b426584ca1c2a407c30704891fb6363892311de1daa346c531045a159a132c2650df10cc61d681f30fd909c6178894c84cb253c388860b0c320cc41a586fd06921c1c4af837f0c1619b430b84b50d92192438d85f10a6e02bc05980bb089a05cc0b6865700c6019c03681cd05ee099400585db0e1204fc09c880f080e1a9403f871704e216bc4a045378c16185c25a866d0d1a168c11f43318696257c1bf860b0cda192438d85f111e216842e086310c660b5c0c4836f0662197429b8581016602ec292865692bf1cdc386495d868e1c324adc2f10e9525661b78632929b0dbc19b493f8112046247bc43708a11a3636386df0d9e1a3449f85f10ed606ac1b887e90226046431a803509d610d43b880df121914de32a866f0cba1fa408981190d6e19f401a853711ee0ec4001894c8a6f147429b853a92af0b4c490c1a7071d245e15d85c090df0b1410782448d97168431944c38d96130a368c04107d108fe3058617096a19b44ac823e8cdb12ec30b45a385ae022c2e2426584162484185830f058a0b5c0c2876a847f046401d80350fd221bc11f83ff0d8e194437786bd0da61ad421483b10b7e171422a8771058a08f42e585d5079a156c2d5423f823200ec08987e9122e0bdc29282650b02168c4ab866d0da210a42e2823f047a076a4abc18502fe0cda48bc119007600d408987e912ae0b1447b8937030a05fc32786b50da20ec421484550b7e176448b4177923e256c16282d70caa05e40bb87db022a00d411f853b11ca14fc2eb85c90baa0294486486f8be223c43f48119127e00ec3ee886e92b3182c30b84b50976247c4ac80b30176113c29c851d0e7525664ac891f8a3e247a4adc5c50b82022c4ad817902ee1f6c08a8429006a1b5432b82f9087202924adc1ab0caa1a2c2d186c692b31fa40898119006a00ec4ab82c5047e14ec472853f0b9217543b589371219255e2e285c108521b5436986d10cae1b1c06d85a30cd92556294856f0a91254e25a876a92a302bc3a4494f82661c124a6c77101e1252e0f486570fbf00d43ef41e983d2082c1204949861622ac18648518d1e07e2424c8511091251e0d3865c927b24f408b49458a5a153a4a1c247039e09124a0c22f057124fe2f887f4926b0874122453783d624d429b413382661c6249ec8db048924ee1b6830c9273087412049378166036c089493585f2195a495c5c10b8a0aac3eec7fb085104ce38886f90fba04cc38549098596091a483c03b03420462464c5eb0e2911e62fa87ac826724ac2f88133015e02e437e816d11921c3431285dd0bd624b431585c50b82108c2ce85a50a2e144c38b84ad032613e424784790af61592464c61105aa0d7c2e288c90c6904ce2f8861111e2241c3fa866f0cc21b94484835f0e1a24b409949098c6a18cc47c84eb0b4210d448441338cc21b5c33786110b8a170448984290b421fa436381330ca924ce2ce8931925a1702497c8b50e0d24ae495870d125224b615d839892570b54494c8cd1249249e2fb8708924b18f438d47dd8fba1c2a491c37706ea19ba490c20b05e60c3c0878244923f07ac29d491d830a044a48dc03b034e04623eec7dd0df1131636d84c48023090400882449233194c32b866f0b461b2248bc57f066d2456020824292271034205845892230b14487c2ad0b81243636786510cbe1ad417b86f30761242e2d185c092131b1c36dc453081e1152262c65b0db6131236cc8f90cda19cc36c86e109d610d43b88453081e1312483c03b0232022c04485c4920705742294133886e04cc25b88f90951240647c84ea8fbb1f741adc6450e350b0e161835b071123ee38d86470e1916562ca85eb0c511fd630888f506e6044a3eec5f10c22129c1af87f50fba18cc2ce86fd0e0e23fc47d80af016602ec0b9816d00da019c48086531206067c482c2d50719240e478866e920304bc0e682f700160cdc09f8261080e16442c585dd0c5123ee2f8835f11fe184431a88fd11f523fe16981a7071923f60cf8187022523ee2f8861106be18d447c863311e2168433786730d8e1b8427587f7081e1dc247cc4370942114a253c64b0e19028e25380a286e718440c3837291ef19b433786b50ca610e42298455081e0ec247ac17b02fa18d232ac8530355028e051865491e71f4438b48f18c220dc4477c5a90c6514de0f581f30ca610e42ed853708a923b61cf802e91d716742b348e986be18d2467c35f119d239e2d285f90c61239628e853a91c716842e0437386e618d2470c3b50ade151a46fc35f0fe9237625b845291b7082406c831c91b30f242ce856491af0d9c1b4865c91ab164c2c6840691a7160c2db48d18f3a1c6a467c61110e123362ce85c091970d7c1c448c989c6231e2118512918b0f241f248718bf221c2461c65d0d7e0f3a460c51b0ab522fe0208246917b0464089803b101522ee01a8242917310e406e80a4916f10e422948b58b32164420348b381b21ea2351c57f04d30014351826891630f4c2b288af8bc611fa3eec2c90fb922b62cc84069157083c105880a91530e9c22c48a7859a1712452c20b03d2)) (q (ReplayFast.packedGroup 6 0x2a6638c834f0e0d1fbe18e81e70fdd2a5e38583430e0d2a5603481728cf325dc38c464f8c9e19e2544c0c315112a1e117831c8c7314c4543404387ce18e4021498781f612344c3800a8f8b17842f282290f8a2582549c0c9009206e409246c58bde0f043624a9184520b82547c3c1040e1bc2546c1c5036601fa3c6c5eb04061e32545c361058e0e22544c0c900152a1e11685688f1f08843c7488b911629d2542c0c9150701240964a8180aa01fa53fc32304520c6a3e2c5710f8918ee322863a94fb15b43d88566915f123c2b983d3115e15a253dc2e50b321d3253cc5710a521efc4b085e887cb103c1f24a7785f60c7253ac3bf080d29ce29685e894e308b418a4a6f8776118a536c2fb0bd11bfe26e86fe94d7061408b4a6984120c6a2e3c5c70c3111762f1845d0a9d299e16a838e94c710fc5314a6588c200ac2324a6389161cb2530c02b07e5297e1dc846294b70b3c1a18a5a94bb004c3a84a5b86b20e2252cc2d912411f9e17d87e694af0b641c64a55810e170a529c0d90635294632f86c28d2b12cc3da4005800a1a540fb4a4f879611c2526c3ab0a71292e1cf853e9493130430f426586a20992523c9b30db1240e0ab8902948b078c1184a4381b211da520c9b30cdd28fe0798318947b0114332865c947722bc2b64835874a20d250ec201143928e630583490c3128de17a80dd061d226e178889a946b06641c645cd83ce1eca188c1f3075a14fa184c3110b9a0c2248cc4b5123128ce2eb85c90615218e3ff88e70792218a412c223104928c63d987148fc30b54382459783fe165c3f04a2d8b1e28b2517c8b50c5128b62cb8406945721c438b4a298c4610743124a2784260f2c301874b0ab615742ea862f08e1226e1b7889a944b02ec19848b7816622da511c4dd0c4928861e086dc8dc709fc3714a1f874a271a50ec0670539286e01d8116943309bc14a4a1782820cf250ac5870675284e0df805f02e52116223884481e319cc33f80f09423199c3614a0f86420c5a429c85303512096180853103f620924bac975063923ae10488ea9357050425847ed8bfa1fb245cc0b31171258e299896293170b644d548958bfe262a099c23702651f4e19188948f8b1f143e947d18ade1f42345c6090d1522e617a88b890e70b9443943f58aea0fd24f3c57513cd258e180896291c314a44704a0d83c608ca505c9bf0211024e0498058941309dc1a04a078772119a502c4130861280e2c8862694030f2c4c5c98b08e927fe114897a93fb0bec18a4873840221ca3e2c5750f89151e2ba854693f70b042e049f9818e002a4bdc57112f527de2c686228e9314642ea87490a9927d617d883e93e7179c23f49f18a62088c2b340ff888e03fc24349ef827a05c24f6c3a107521cea4f5c0d91061098e2cf82630b0127a6172804b0402097a3f1c2fd0fc50fd602883bd07e9064605681908ebb0f4c43e875d08fd279e02889e5840a097a4f1c60510e1278605c84bf08a5277e1a78784910717e444140fd85fe01fc07e83168323064408243ed8ace0fb42b649dd89e218fa4edc2fd045a0c624ecc0590255275e093801d025515862b083d693ab00841e349d3897e1fda4e8c2fd0015025612b809504b5273e10281fd0015273616a83888f6f17c43db49cb8ae60f4c2b54449889202a425849c9901a185a4e3c4550baa14e2477c51d11dd27162d2855885c30c9417482e100fe270e07b831a936312e44d8478b86461e2a4e0c0cd001526fe096818f02510a9615282a10ab126f62f585468fa314a43e8884910f926ee2f58624810b021404385c482a3054408949af935e18623b2c3d30ec91e8e2f787a293731b7c2764741841e082c3a049b78bb211d24dac115136702cc05d8652901f203c08b49b18c12186a0cac195021126be2e78538935b0d9c1b4876a93570b1c3b589a98c0e18624d3c443001526962d485a10ed5268e06380cf00152686104855c900300fc213880081db0284076480187960fa23ffc5f90b4a1ffa2fdc5fb0b4a20024cfc5cf0c2d26761cf853893370d3c1c4499985fa08b418e4103890611fc0ca80a70205265e43885cf0aad035e06b8546931f18344c74995886a11c24c9c367058e0e324c8c43f08c1263e307876a931b0364242498b8baa155a4c4c52f0bd1261e0668467004204a24c2c4cd08c9260e1dd86c48b9717642e5894881af00b41e140d381a6001c06b49818e5e202a4bfc2d5117d25f60ff8207001525ee294856892f3179c2324977868e1c2a4bac2b70c7925ce32986bd07990a06159828090cb0c044324971860604f419e428183c60a024b7c18f020525b6230896b88ca00ac1e24969806a02dc08c49678ba618ca4b2c321062a0c5c11787bc8ecb03ec3b2496384fe07924b0c2fd05fe002a3e6c1f1059a1f324afc2f305ea194a49dc5ef077215342ee85e308cd24c62d8863c91b317ec23888d90c610b2e165880a90930adc11846f38a721754228468b896a186a132c2d50ebd073625f882e82ef1c2c37c8711129e1ce44a7826512be0d24383836b0dfa182c345871b0cda0dfc30b84b5126216840bb86cf015e02cc05d865f02e605b40e68067001604e435287328d171ccc15d82e710910bde17b86f28a6f0aac152824086d7182c1a58754847f147429c423d85e20daa0d5c2f101c224ea0bbc60b0c2e) (q (ReplayFast.packedGroup 6 0x1c143f080450102069455f870710b6209c432833d05da01fc07b8143028a002c203859900d61fbc14e40458df21c141b4836706ca235c332867d0d32254c1a68707104e1d4c4ab898f017a02d40af804492af0bec19e812f0e0a1c4c24880fb154e154c49a8031024a02bc25449538d3219f43328705071e06644ab8953131f10d43fb86db096e238c3b5495785f60cf409787050e26124407d8aa70aa624d40188125015e05924a9c0bd016a0564022c0ed0cae211c418894307be0112254c6730dc2131448086310952269448985c482cb19cc37084c5120218c425489a5097a059422c44a9886e12dc254469185b210460d2838e82cb10440b244c58ba21a4219ac3350c6a23f426247d3886e13aa36bc95f06191a760e681a3017216d44c980e501c219cc37089010c6a2b9425e880c8d231b6c4c745b5834602e40894035806a1c620d8c63704b2174c307830d08de13aa01ac605006a1a440d889df104618cc336859d0b4216a40e685b5016602ec51588570e261a7410482290e120c2418582f310151a7611b89cb0ec61c3c38a83a50fe214e428f80048b6b23f447c876a839b069c52b41b186be1c2c01a869113be07341b286050c560dfc32686fd0e0e1c24432885b05f6285c20384db00da1e141c08383036216d41258201001627bc053831c8b6b216c17d8a17080e01b426d87610e2e08a418e80d9022602bc54e8a190e6906c642d82fb142e101c26d862b0ff21c5c2da85a511ce170c27184230a2606c439a8795044a09bc15c46918df21a4433c87848d23073430289df0dfa1c1c0de886515122a7425986168a6f0bec37c86fd0e0e06f450b87d310b62a2458e43358c1a183c19a44c58c6618d42d486d8866b1744262421d85aa0e340d3819f03460e2408886330c6a16a436c853715fe07ac4d94035806a1c62088c5cf0e86171429c840b0dad00d63828b1f0c0a2c5434e8035120a18cc31a85a9034e067c16a8aff0cf623e40888943136500d64ef853505aa0d941b3836912a60e0c01a8335048a091c4a181f90d22087219ac6050cda0b5419a85c491b7236c08b495386d20d9c302866d105e26a44ab89528d3b1814315837f0c9a19b4583869d0e292c1e30282d5120a2c1c31a469d85aa1a7258fc7050c0a18ac1bf864d05aa2c7c31a838d160f138c0cc8b06963f277c302875506be0d9437c870b0e0e1bf4384886510b606f417d8a89142e2c7658b8a9c960f1ed42e284b3118d1a76471836706ca0b543da891f0b8a12d4367869d043a09140438b069637169416a85c095930d1c5644b1986ca21c258bc4db080d2c562d287e10b812c4e26589aa9623271c29c80b3017623ba587c6c7161b1a5c10d4aff833e2bfa585c3a50fe20fac29c89c7006e147c05980048ccf01143338428961313642cc86269553288c55488538e0e188c3128a290b221324203417d82fa214a4a3c19f128d24d64a1893483ab0ccc0ea821a953b21940b9816d00ce2a72583c2d511c626b2486c041048920ee37284ea866b00ec02087dc85f3013c41d41318c2210d4319863502a6168427283ab075a243417c81310669054e29c89c70bae17540a98334960b0b3c2e04b0389361d4c093812d01ee2a02580c4bd07561142430c49110c11d561a88754948710d4527489594860f2c317889495ff069c33748eb913623ac3194a7b85f60cf442d81410f4e29ec2034afd8fc20e321e1c027078500d605d8034898b13144064537848e14dc08886d895f7257c4a446d78c22183430783570d5e1b3a2acc2a90ab1199e33386d6806b00d408c4af98d720eba14bc59104ee0a5a57bc3ab08b12bd6295854895e716643144af1819a1dca4cbc8310d7a0f3a12cc5a5132d07ee0fd822304b1232e16788ca930b17b4220898495df175c29c496b92d62642576c1cf04352bae1d2853894330b7450c49c1818a2702415c82b0c692ba61de8550959f16945674ae7934a263c3194ae58c6e18d430789a495c710d421c80ee8e8f0c0c3a3498d842615743a783c913192206109888095c3259c1854ad183e62b42416c2ef0bce20b41864adf87a6213c06c8309061a08242e987ab0c66138c2ce8a3a82a7054c2284add85a606941c64adb804e0f12528ca51079d19ee302866d134902fe32c867b017d2b66164899a95af0eac29f44d182821342424c5690aca07744244ad58116214a569c59d041215aa568c3ad0a791c761b2835f0e3915562aa85c2959f15642e788e6959b0804005478b8ae2273c3c5499d933a0fca565c057077215d41fb4a6980162584079831694870f2c5218a6895930b5446541cd86a20732563c26103c92b160c284729587032c37e45318a621c5a4ccc9990e2d28be5178706835b04ec0d64345868a1c2a560c0fb12c20c5a55fc34d0ff9281e2f78a06957b179c17d84810e16138c4744abb839e156a55cc1fb0f2a095255bc3450df92ad6112825494d311c42ea8a690ab52ace06c847895632a5c1c4477f8efe01fa474c61111d128361598a0c954f0bec5534aaf931e176a0d6c1ad02d52ab60418852954f2ab45534a3d802228f41224aad863a078c19d4aab8e0e2aa61a686fc89a313440b64aa7863a0cec1598232954b0c8c114834513fa1c2a551c19d034a1972360c6c10d352a861a8882e953f0d7c3854a9d827a002a54dc85b080d) (ReplayFast.packedGroup 6 0x137405786150fc21c141c6821d0332213a03bc229063901ae1b28015006a1bf4384897100d601dc3838865159a29ea03bc06b046e00d400a86fd09ba0d9438482fb142e0e1438a833d06ce0da4022810b059e2c142e2859d0b4a1c5c114831d01b2064413e89cb0e1e1fc421381ed148101ae01a80150dfa13741b2870905f6285c1c28715067a0cec4b8879906ce0114085837f065a1f8438283150412283415981e3048a220c39a807f00160c5c03b803100be06443878173091e0f4c2178a60802b00d402281a301720c6411b85f1132604640898015039a0e34167869d0e0e01ac47e86350ba21834307880d0db6115432884b30026198c2ca8047143e1c52035c1cf04b222dc078401586d20d9402281a30172046401889930632112c085814f01a61c2417d801507020d3419d833d0e0e09bc13b8273025e0594040803d00fe1c3c0a181450016101c10083b700d600ba0b2c5f1131e12a200ac3650e120bec1b480450346264c05c838f05b20b3c337866b067a04bc00a8164863301140d18afd008a02e40d1810b06fe0d94196811301b2223c38442c78d5a19cc0bf84e701c2062a14bc0450be2073401a8615066909f60898115138e287c0d38a5c839f02e407182590fed06c60728807034a0c24179895f0b522c320b2c3690be2011405c81a313260b641c08164834b17f44b388068223123c1eb40ed87a6123c51d407780820c1449e89350d32251a01ac5f1006901162f8804501da00d416381a5036204440e787070e160bc4308889b0f5223c4515837302621c5403b82d9052d073e163870483630a0c1678ab081db01140d28111036203b40d280350df206f413e40ed859e0e3407685a90b8106c60d286fc80ef01dc33086730d361b9433f81b115c6086c0e781d715ae2aba163c2d5034a01140888183052f0e34076c20f01d909f637e870709ba0d02107c17911ea174c18641a5834a0d1413e41d585e218440ea889a8223044438441838b52083c570417f830605fc3d5830c84b312dc25e8ae6834b09f408880450df209641c681a50f2d09661a6803505760b1c16a8259052e0c6405a80bd0e12139c3d586350616173c29d81cf0009139e0c384e7061a0eac5774319806a0d3415d82d5052e09641c382c7063212f40aa87090e0a139c3d5863703160c2c2ce85a501d6082438b8a1f108e1c4a14bc705052e1c1a18cc2d5058e2bdc38484e70631211e4e5870e89cf139c0c3830d0612174c179863310e21684587479784fa01141c6815702ba067402287f70b8216a433086e512020c66406863485db1da4275427d822201141c4838b033a1be412cc035059e0b1c16c87e10e121c1c33086e503621c5c09887150f2e096413e860f0b7a18ca13ec4e30cc21b940d8871704b2139438988a309222184436870e84b319843728ae709d612f41d58846836316940d88870826315c4176411184fa1be4088832302620114385861111e218d43198a2b0b3a1684114825905b2240c24880fb157a0c62481c7630e2a1c4c53e88570a32293212cc38d0c22096213ec111026209f2457c5a51609213e38a84d10709044602287e1071a04c4088870b0c221f8412cc8f111ea03b20a9c7130e2e1c3c07d884e8263240c12c8045068a1c2c30886330c6a28ac2ce84e304521d8c38a8131074a054a098c70f026222bc389490384b20d14022816082fb0e2c1c4808902f9235e300898c912b17bc53c48818c0222023d7c5730f5d165e2f7859690c317f456f48118bf22b3a3fcc43f130d1fbe2ff8a0084c7184c1314177846e05da3f3c2fd14e11ebe24988108f1b17fc52147658932260a346c48b0ec9116e2f7845a88bb177c22e45978a5a165a2a1c2fb150d14de20d8ada898b0acc522411184b200d402286f902c2044438386fd09ba06f41a0c86515122a72088c6fd09ba1c1437e82cf071a066417d862b02221c542f583850c5213440a087af15120d042e0852d03c6169438b868d0a8615b42b7844507a90446167861502222c1447a85a901d90bb6294878c84b300d402286f905da14dc1a68aa50e2e169412c86330c6e0f242e884e310c21c4c2748903071a264c16c84c48a6f00d402286f905da0e241c582cf05b20b1c0ce84c585760c8c383866f104e131405780bd016a2c0c329870f0a6e0a5e38a8595040613642648297080d14de28f8aea898b0c8c17d87f9098a28aa22bc5d508ad0bb601a816105da209c3f08705071a2b743a9815d02ae06743fb8713092203ec29b84d909922a6a29bc5950e2a14dc31485df0902138c3cbc63515ca173c52645378b3216442e28407084613bc28742ed869a1c1a0b0c7e1071101161b28709153e0584022827d85f61be419187f90e2e1694582853682c30d7c3858045006a058417d833b0c2a1be437e870509ba06f450b89710f2e0e1438a82ed010201fc13c827d1512002c3a2ca95080d0bb61c0836906ce0d941af88d70ce61a6435682ed06ad0e162f588d50c510bb63a2891f03e224e20b0c04506d20d9c3f0838f01db2b542e2404586ca1c241af80450e160bec37c83230fce1fe4389871701da0b643b040ed8ec20e041c2836906ce19bc33588d70cfa0bec1b2838f059e1c1c413833d025e005405780ed160622543874015886a1dc436d8161002a0172022c35f0e1600d41bf82fb0df2)))) (q (q (ReplayFast.packedGroup 6 0x12c1bf810b0f3e04420b3caab0c8a2c244ee863f111a198a088c2fb067a0644125403182ce00c40d186fc80630dfc085832902ce012c150824d0c8a24141c682bb1552177c37e80b90b6a0464384870501b20394018871309e6044431d84870ac6157c12e4167851e012c30a882b05420e1c0d3819f049a1c242fb87970b82059c05d810d06121b5c155428f849a0e3416787070096191441584dd1612177c501828f080d012e025871905420d4437e404b8542012c33c41678b8a17dc50f89c71226059a1b3ca2d0a9d0a3e2788b12822313cc088416792560eb4214830b12be1b4a025c71905422a64432824d06ce25c4005800d00961c1414787090bee23fc4a482ef05420d9c432897100160a3c0b3833b04de09dc39a8b1c82cf0034057824d0e1217dc48d89490b962bec17a82f308a61b6c32f84b50d9e24144858afe809721944b8800b00ce080450c873502ce1e9c03f804b0e1213dc09d82ef0bee1cfc0cb41678402019c172874d110a225c2c3842d080d012e43289710676285c19e800b04de09dc203813b00ce01fc1728a1d082a1064442816700950e064cf853a86cf13c426583671355012e0258201005d0a8600a82a10e350a963a4855a8543183c15085bd07020a942db81a30dfa1c64085856a854b005415285b7033e1a2c4d484ed021a172423c44ed886a1b6c40a86c90d8e1afc36f83cf09da19aa1c0c3810f2d16f62de8712854316f41c087130e121a74150479791921c622dec24d07021c641c5819903461bf426e84f30c8a144c31d842310a904462ef8110854b09342f9851b0b6e067c0d38389054a16f2370c0b913a50fee1fd87b107e51b6603f85b30c79044608884868c1f183c34ec1a30b6d044608884808c1f1bf4415860e834b180c0d2460f8e320e06126838b033e09341c08388854303941268479100e0c241c5838905e60a840cf81a7148e2bfa2dbc24d07150e062ab868b1315093600a83810e35092e443888f065a29dc11282fb142e092c14086450c79092e19d8277067a04ec307888f14ee2a9c125824d00fe22b43a644a5865a0c5a1c0c3810d3a129455b86fd0e1616dc17d870901ca16d22dbc381094a1bf41a68707156e1c2c34e846d0f320dfc085833b067a09dc13781910b6a039438486450c1e16dc31e45898bc220aa2b4c5690e2d129634e8799021615ac252870887031a743cc83810e12042c322863f09c615ac37e85f5086a02e456281a314b219ac3af82a302321dc41ef801314ce1d422b5c6450c7e138c1bf882b0bc215ac1968ab3062d15ae26e86450c7a167431f84e308f21b8406c807b160a01dc3838a030b6d0e0634e80e50b6a0e02252c6450ad50e0652c8589070200541b086b30cde198437280e50bea10d436c84ed017612943cb456b8ad618fa415c64514451f4e21b84528f5707c4120479987021c62381c4db0e051a761c087190f3e1c4a1c0c01507021c6a307c2fb00ee0cb4447438382f624721c0c38107060a3e30a835112ee2a6444386fd05f6209c3d3885b10ca018c4b88a170e6a101c00584db085a2a74015801d08420a3c04e438387061a2c2ab85890d3a262c4874589830a062423c438387021c4c27986430b3a170415d82a3059e1f84383860f0dfa1a741ae870b05f61e9c42d8865142e25c40e08063080e002c216888487031e64384836306c20e0c1c0897706a21bf430a8a9910ca25c400585f7001a00543d58713086a039423c8113022e138c05986430b12167452a47ab89e6233432147998e120d841b1869c8f2f26cc3b7c95f03ae176a393c8810e291b8631f84e309ee11e403f80d912e91a7634589a90aae1dac4c589208cd717d44ca4663895a1dba2c4c6730cba19bc370865712be13b40eb86090bb50a062c482808c6f1da427645c989da1b7c2ab86c683af17240eb830e8c1f1d542e889e08b7b1a2c4d485570ed515ae27186b28aaf12ec30f44e7815e134637e8a9d0e0d12a610f81e487871fc439343b785a60e16477853885570aac57f43678bce285a1abc56b0e2d0d0620d83c281af035c2a44335809a258218cc71707a61c4a17bc28315310b661a8871885a712d447b42c7802a1c42159c4e310590a5e42b8ae484fb127c53a42598a42155a0d2c0e5034908762fe88ea83c70824441416582ca11920e7c61110561ea20d8c53708c506964db880682cb29944fc414581b210ec2394143894210ec238413181ca0694569830881e30ee42ba878115e224ea076c0cd14dd01ae1e0806a81a70b4c208406b819a118a016c02d001501160668a82802b01ac00a80350c2a0114085844b0e1618442f888710e2e23c43198635039a237c2ce86fd052e137406980ed033e043457f86610f5226cc372870904521d8c38a82f7086a1f4a076c44b008a042c01a8615002a01ac2f8870b11be1bf426e80d3046e0a5c05d86110c6616842ce81cd0c6a23c44388717071a0e2c16785bd152e04c438a8b0b0e1e03b438481b111361c4c10489ca81db138c11480ed1205034e3f08a35129d01ae54f8015806a1854022832f002a17c40358297039a02bc05980bb0dfa1374069823701e21c1c54e85950e6a066438a829f104e0e2c38482c706ad03c60e682cf071a06640cf84d1070a1c5458285a90cba195c0f6851f0a75034e01a85f1002a011403582970dfa) (ReplayFast.packedGroup 6 0xc7c11489fc8343082c0d088ab0162045c0cd874088af02f41d6845715a1172e2e5891f0c2e173c29c8ad10e7922ee0f988ba936b202c4da866e8d3b00ec34e47818aea1e024cdc3a50a72287c29f823f0baa147c00b80b508a2197c25b84bd0d9d18862f684d50c4123ae12082090acd00ce16b8033048d1e2e47580f30f152306025899a9013138c211850c86af0d5c40483f88a7b12cc28943a983ea0ea429e4095879215b2040c51b0be602043d985390b8a079c0fa85c907ba0f6c460857704120252465c1f1059a091c29f85c5010a004c1f185c886870d0c46549e587aa15923f9c34b13610b2e1a887f2839706dc0e5807e857b04b4283839683df084c02087cb121a22940f782bd05952786110886a936f132426c8406890b126c07d88f307a6121411789b68e9301e43a449218642072449087ea93bb1104263872c9237138c426c43f12350ebe42683ae8317038c0c5404b869e0e3c0bd85c100960ab408d46b78d6e0eba4edc4c7080d27662ce85648107020c32a498f8c96263a068c14f01a1274e21783f2895f12bc2f449cb87a6123c1f849b7892613d403f8a81085e0fe24d0c1c9024d25ae21f896a8f4715bc29487a292370f4c48d498f89b2189a4c6c4d508c9262626a8624930f126c0e485168abf0d442af44ed8c0613b20eac36f03a91c5e2fc8716841f05ec10741838bfa060a0bfc5fd02fd0476192811c81e3126407849838bfe293a2dbc5710b6d03d624980f48cc717f4331476d8bfa1db24bdc31f072d03b624c80ec8dff135437f48b58bd6164c45a456987a615a24bac5ef040612b24b8c0e508ed0cce1b78332843b0dbc10e4773877212643b9487b90f60a52145c28b10f504765468225023a206a4b7c2ff147d259e13b858f053521fe1a984bf10fd172620583af0b9210a24b2c59d0ad9256e30c85cf0a7214ec30f8a490dce006425f8af88fb315d43ec49598ae61d724abc3490f0907160e288c8909f09fc00540f1877217bc078884f03fa08141ec800b087e0314233481f864a207a49dc5ef077224ec22d846892ab14a42f4474981ee1d2207ac3d301e9200e1a688028917122c3c341a1823204540d0880a92a714c417e85e8929f17ac4fb47178b4a0f2c4d08716928f03943d444a98846229a13cc30104f212a24a2c243050a0912157c43f0bd108c61578230927b12fc30f493983e21fc2490c96101f60c844eb491d84460d5a48dc48b08fd234e16685c08e2f169452987ee8b6f16dc38b44ad895a1c5a2a9c55311a51b6636c8716843b087438b413182621c5a03bc0770e2d22c64588716922727c438b490f93fe1c5a0fdc1fb0e2d1e2e3c587169093212438b468d8d1a1c5a2a1c5430e2d240e4ed871691fb262438b48f795221c5a3f3c7e70e2d1d8e3b187168f8b1f1438b4895912a1c5a31cc6390e2d1ebe3d7871691d729fc38b48e194fa1c5a3d0c7a10e2d209641287168ebb1d7438b48dd93961c5a1f6c3ed0e2d23664bd871690fb21f438b47d18fa21c5a466c8d90e2d23264b28716916b238438b48ad92aa1c5a2a5c54b0e2d1ee63dc87168f831f0438b47878f0e1c5a117c22f0e2d089e11387168447088c38b422d845a1c5a1e9c3d30e2d16ce2d987168b5b16b438b45af8b5e1c5a114c2290e2d15c62b887168ae715cc38b456f8ade1c5a119c553046515b62b687168acf159c38b45658aca1c5a2ddc5530b7514be29787168a5314a438b43d98aa60f6211ac553046915de2a9857687af154c1eb45798aa615e2454c399072e0b8c19548a3896a1f4a44bc4270b8505660ac8116882f105c21848858d5a0d523e5c0410f951b061e786c1043521b63d980190a7121861a5873885530aa41c748559126209c546484f89322b2a12fc057064a097a423c04d13c904461108110905b10fc246846490570d4420847df859a1f7a0c1c37503051db6308876c902b068450d480581c2066c08947e58966183a3d5c4bf0f691e9e040842888bf0d3c4d743678882117c1b347a5830e0c32025c9a90c32187c2e2860900951e7e21b88dc8f3328b44a243678bde178c1b342a987120904123817b05522ab23a6c1f10f9d11c6239847101be2942339ca2d0de112b629487e4883715d4574414d895a05321e3c02708360f1a241c2c505ae19ca07ac44701ea120a3a4c9d713b103be187830b030a03ba208ca8b1492046c1b1855e823726a44d88a490ed6262c20840a78236029c4b7473f8bea1c4a11dc23b15d908462d382110ab91ae601f869d85ae09120e7c36f039d198e30889588c7702ec45440a981520cf2307c3530c3d172e30386168b931ae436a45bd868e1e122dbc5290f821cb43df81fd134d16d60bd8aac86670bc4185833304122b1a2b5c5e10f49158e2e085c50b4e2b5212cc59f04b1157e4d88389071606744c5455b84fe0cea200c401080a166a276c43508f211c40748a50890f0b343d5442d84422ae220aca0b02510e8e1ac895a83c307740f08314870f17d4402432982f629aa15fc03707460faa155c425084e2b9a150c2f106b2201a147c361057e266a126c0310e21092e3118625099a22d20d3c58f15e9059e53a854e822307f412b404b881a130a018c0150e360a84018804b068a1bf2025c0310542012c54b864509ba2c2450189dd080d00c602582a100620bec19e81670062)) (q (ReplayFast.packedGroup 6 0x122421f88628f3b1c6c324879c8eb717c42748634841b148c10689c48c03084c300875b0e9e148c40548f991aa1882470c711117700c437c4307860e1a7445d880a9013181430b85bf0c6212cc40448bd83a207da2e5c9a30df911de30b86090b95092e2f6824a825310fc09443e9807a0fa404581168877195c075865c81c70f2c4c184770876038c3b5475989121d622acc0090df1114614287b2855b114421c84370e75073e1568558825312240e74093824e024c09442ab8556171243bc1fd054921ce4a9870886671844199421d8c220872420c31b0e1920fe21385c48ab70c042ad48398a5e188c514859a903f16943c0447f88fe27cc2f1856d1027131419d478184261e023ffc227103d1fae221843f02111eee4b488bc8f6306743b547a7887e12242324791892a277210cc72f04320d84519478f86c60c323c6c64b0c4d1e0640884e311ad068608b811505e206ac11e830f0caa02dc0d0477f82be057408946db93da14e2296c52d060217a22a2c5e112f115062a2854113b216fa36cc4e313051736007801704850fd62e083f50b7d15de2fb875a8aa70bd443b44af85e6248c4a440618c6218cc1bb84ea80ab10d424d807b00aa01844a8812c88bb07241cb442d831e01fa1fdc57b13c90fd604682da866b0bf4539431b8c962622172c51b0b4a1ffc29c83dd0b7d0b86244899085bb15cc4fc42a58a5a1e0212ec5eb12a9095634e865484730f2c0a1847513061b1c07189b8840308e42e041c7899a1eea0c3c3210df104ae24b89a0822314bc2c54081895e12c2038c3d50ad9018603f8a81038e274c09583c913d5002619180710222061c00480610fd500260888187038e014c03880090fc61c4421a87150646126c3878061024602bc409406180a60c8c03c842d0f2a071c07983f5001608a44f48061010202720c3c7070fc611b4038871500121c44088818708da14e458285190a36167411488e0822304440388009058e1c6c38a832310820bfc17e863d0c7e002c27b804d00fe1b6411282b10b9a0952088c07100120b1c38d87110e2a191438c81110402210417d82218e1619e439c42018fc611b4191805305ca061c29f853903ce146c1148254830f014c1cf83a50e1e126c21783fa822301c400482c70e361c5438886450e321c1c54c89a9059e28e430c868b0aae171438585cf0d8e0bec29c86d310820e943d3400980e21f8c236818702220a9400480810e2a146c1ec8497133a15da040c42f0aed002603882a50222061c1918009019a0314005820101ee10b4383822108961c5412e82bb01010a960c3832300120334062800b040203dc216870704421f8c236853111c2096e2ce8b048223002406680c50221080600480cd018a002c11083230635061e00480cd018a002c17e82e08013125c191800900a6061c03f80f7036a049a0c3c009009a0894191883f12de2742004c497064604a409680f3038e0024088c00b05fa2102004c323092e26fc09681c700fe06f409480f300120444016820108c62aac4fa84b309aa1c2c3c1871882230c8c24b89bf025a071c03f8225037a01c43f1846d05ba096c12a8aab0f62026408884d509fe1c6432187850e3504460768577123901c61918791009a08140888711092e0334362806b025a21cc220845d09a6135c0e384070b1e01c2088c78f0fc61e44026878b0bfe0c8c08885750e1e0f2c19a8711030e10d400a8175036a048c057878d04b20a9219ac497019a04a20c3c1110aea1c3c3f18791009a1e2c1e585ff06461c4421a801510721e3412c8187054a02bc3bf8122854b1b6c47c863682231f8c3c8804d0f1617fc23683d9040a001c29a83230222096c10482250aa61e5403f8707038e1fac19a8123092e1c3c05787110796223c3858a390f2e0a922a9c791009a0814191825b044a1e2c0da8123019a00ac3888551002a154c38d84f70c851e461918791044229a23c8c32312de002c17e831482230c8c423811100150fd607b80f30646014c1fa478f81ee03cc06c87e308da0c8c41c80570aea1e2c3c783d90016081419a879104b520e62fa846d07aa1c3c41c890e90ff080438348738782081401747eb80a6071c09547e38e2603ec19187eb0bce12444b0848113ae13d43bfc1c70efd191e163871a8827107420343f590e610b4005433593ce026c1fa42dd85ba2ad2124c3cb0e1d04761248323066a25bc08e433586461f8a08ec00b082604740f382051461092608e8225151a0c8c124839285d313e428741b380ae126c095411d823a089454681b285c3014c420424f8efa0e4a08ec32305c204720d9c323072606cc174884083670c8c0d9811d823a0e4a0d9c33505fa0c8c3be81b301ee048c1278a89138202bc3be82e30e0e1c4437e89ff10fe191c38c49ff89ee18fa127c77d03660cd419180f702460b8412785e10bca2584015854d0e360b84104841311061c5247bc9611191104e47b832303920e4a1e2c463082628141e28079012e17bc09681250eae20b41908108927715d449d49898bda26224fcc531044615a2233c9c108cd27de24b84d50ead217e24d885e923b1e4c2b640ab8a5215c43df891d0015008e0b6802302dd02a605580a88fb308143ec49f18a5215224f7c057093204b24bdc31f0c9625ec0db877d072922ae19781768107044c04181148e7b) (q (ReplayFast.packedGroup 6 0x17f438443c38f6a0f0c394429b80ce03240de817302d612ac19c829b083a101c2ae878f0d491c9625984d709d61c6c16387b50e491e3e25987190f6a1c6c275c4eb09fa24c2352c067019206f40b583390d4a06b40c282fb00fe01241938123025a1e062488898830b1a1443f81848d070bec14743cd91120f3214cc2b105310a3e384828f0e3115fe38880150e1913ae2d88642826b0bc427586df0d061b1c09a857f12991dde079809283df0ee43c881ee8ee706f437e439d85c60e723b2c1cf03120fd23a7c0850ea10a961de87ae84db243c2b88529112a1efc152422b89ae1bf2029c753025a049c02987bc80f308ac136886a80b3016403c87ea8387070c37e4477897e11da3a5c3250e0915061a58782881f0e7c4628540881b0d3c30f43e5881e130a0a1c2cf118101ce0a184c3081a0f9201fc073007e24d237fc6ff0f4d1d0e2f888f080972b64164804a891710fc245420385c6080a07ac2dd01ea002a37ac99f0e85184e30986f480ab01e402a47318b4a1c9e48b83928e470c841cb8a8d05be0e52390c5e1067907162c782fb0389021e043870a8c3b07c41a9861c83df07fc0f740df81be02c408947078bda2552299c0eb0f1d09d629982750b151c061dd849509aa11821dbc3a5076d10e621c80b508a5106630085488803106420e8460834f069c383436186c21c1a101c2030e0d0a0e14184008df70a0c41c424b84961c1a37bcaf30e0d1b2e54787068d87259c38346a590f61c1a342c7950e0d0a2e14587068d0325d4383454b8a961c1a33fc8590e0d0d9e1b3870683f707ec3834677904a1c1a339c8550e0d197645487068ad715ac383427b84f61c1a30bca090e0d0a0614182808c1b0a0c54b4601945a1c1a2e6c8650e0d165e2cb87068b6f2064383459f92fa1c1a2cdc88d0e0d166644887068b231a94383458f91261c1a15ac283056915de42d87068abb1f543834521904e1c1a237c79b0e0d018e031870685230a44383426d84da1c1a146c28d0e0d0b7e16f870684ef09dc383427584ea1c1a149c2930e0d10de2c8870687c3163c38343cd8506166a033c0670e0d09ce139870685c70b8c383406f850601ba175c28305d50a6e14d870685330a64383406d80da1c1a1d1c5990e0d0a7614e8706840f081c38342e785ce1c1a01dc03b12110db602089450c310c3e059881c834b06941e48130852b1244288427b8a661a120bec17d031218da137c7770e0d087e299821f04f607920fcc48d03f108f6137870683f310fc3ab8a650015061614a8706821b169400040cb8c1a1b2a04bc8990679021e109889b0e360e8c109889b010e00042ce863d11f6192439240878bee084c1d1860b021a061404380970696186204bc2f1061e036411b870d0c921c440e486fd092e135c065851708c604941f78097004201620c2c10d0bee084c44d80010e36084c178830f0e960db411e83a30b3a084c2cf86f914721c1c06c80e50d3a06140fc834b0fe629243b541858e421c8c21f848909e61202086c5f70c160bc43a5836d04260c3c44d823d074600042ce836b030a19b451c8707021a07e4386410d8002167c10985f70df61a743b584371146176c291810c83f3192432084f309ee1a9439986f701ca1c020c2c3a3000216740fc8184848710dc57186810d9d07e638681c90c92190427b81a70c2a16dc38341a78d4a0e620c2c213010f226c38d4001810e1c340c2800111a2069c00084910f0106160d380010922192440f871a810f069c00084910e620d9438d84f311ad000610985f70aba021c000818507961c4a0c2c731042617dc3a7818503f215740d385c1058a198436182bb03920f34237881107320866324871a83f30b5c52a4001834e084c08587310bee1d3c0c285770a46175c4408243048a0b3416b8483058a197433f8693043203bc00081f8843317dc1098245058a1cc43a7818505ae197416687070486079c2bb85230a32220407486570b9a00643b8871504320d861b08710810f084c0d3810b0e6217dc2ae874f030a021c386436187721e44339408786c20b542e18245010e0f8451e44678bde178c3b2877284fb269c2334249929e26da10cc713049215720f7c7990e0d069e37c81a7042603943a741a78df2069c10982190e9e15dc398869d0cee03842e785230a42010448687cb021a046416286550c0200641f584250ed612e430b41a78df2084c34e87270a6a08dc33b85770e9e0f6c020890d0f96146429080e103de15e416281e70e0e1804006801907d61e5c212889f0a9a069c13e876a8cef084c34e85f7146e15dc2ae874f0a4625cc1e680e1058a19da10cc2d50426086434e80110c0125ce486801112e50436087810d0b9a203c151880a92cb226c319820912c925be17885da92c30b4441f41c78bda071a396c4950e5916562ca8706854b10fc22189a707aa273c152495589aa18a24a8c0090e11097e39b870a840715d4101825e929303944d9899689b3132c26c41ff83fe1c1a209ca0714be110420945318a62002a3e2c2030e0d1c0e117807e89b3101c26c87028b6f28e438c42638a42098a251c2290f8a0c521b1c5b70e090a3e386834f0c3e1c341b1828f081a22821b1c34f09461862147c70d069e26a4363828f059e20ac1c4838f06c62bfc56a88a09203126c24a88e08ed3228c3b48900923b) (ReplayFast.packedGroup 6 0xe2415d87e100ae15cc0fd46438bda2b0c4c28a2e8c831c2c17c88cf123518fe23484650a6e142c0b9463d850a14fa315c4370e0d049621b8406811f03644cc406f871a0e240cc834d02e605b4037808f0249185e29b81728c07147c405830c8bff088c4b140bf814202fa2fcc9db0e210fe614a875887e324e438242ab87e227541fc428382821f22107c70f041e0a0c383420f915e14a42f5849f002a1c442208a6d0e120d9416785f1160a16a41c6820f05550cde26a85948147184419b80a30c6916ee21f8489052a12022dcc06302dd121e0f885f1007628943f882cd090e229c3eb891f053610a449586d511ea24dc32b45b389c603643d0428d82de0a3419f45b1892e2b0c11584648b5f2b0c41645ad819e269a2c4c4c70ef5161e067800a837b06f43bd455d958608ac2314401887e10044b545598b3a138c275453d827a002a299c59d09d514be09e8616809f013c064812c8a4714bc26c84eb0ada0a541ea450989c60af227ec1830f7508e61e58259047113ee061800a829f136c203414b829e052a0a4c14f029105be0b786fc82e305c437e416d82da1bf20e0c1c10df9137626e86fc89b7136c37e44cb89961bf20d7c1af0df9018e03186fc80cf019c37e416982d21bf2064c0c90df9033e06786fc837f06fc37e41b983721bf20ddc1bb0df9138627086fc8187030c37e40c7818e1bf2032c0650df901b603686fc8283050437e413b82761bf209cc1390df904fe09f86fc827b04f437e44f98c56193227bc62b0b7513ce31585b889e318ac27c44eb8c821c6a26fc4f70e3513662d6871a89af16c438d44cf8b661c6a262c603129108e62ff823882370d4408d43338bfa0cca030c5fd00c112ae28d886c85270a4c28b441d8be218c2003c0070839129e2ee86fa894b068c401420f8bfa083a191c6030a65014e1918052894717b437f420d8bf2083220cc1ff08311216190845c88ff15bc242447d8c0a18ca0bfc37702fd11ee2f6870083df17bc0f7407983fe01e2238c31f094511ae24d892083af175c0eb42498a560922222c3211385106e2f689f6882f081420d40918122105a216c7e3121e11b41ea441d818a1dda153c2a70d45100e39a86fc878700c438886010d950e46278871a8203040427a8480862f17b426f86f6803725dc1a8801b0df90be62f888e885d31c240048704857b18fc38d42b98ab21c2215ac7c505f609cc4f04277847a0cea088c27702210a6e205853e85331114536406985f601a214ac4f30e350a4e32282e88517110424b84c708c9096e50b86fc824b22640924005800a14fc47289ec82e705cc37e424987c21b2a11ac4c50b1508c63258249137508be2ee88130ad1009601286fc837b133c37e41ad8056002a022c5e30c222592010c0cd0642011409688c90042178423541958966135c55086fc825317dc094418f8bde134c3e1416b847a072c32e41658a462aea091c7190e721c2a084c4ef0529041e38a8a1f0e1d029e05c87108137247c238406980ee129202fc315062e08bc2164049831e029c3d38106804f1be438880310e19008e4c4871080370c04181800b0212006c2f084dd094e189200dc01b0bc2179c1808164803703240de80690036008c2658b16804b053c26c40238bce26ac3a2401f918e171200dc1bd00d20424091871b08060c0417d85e500be026c38c801b0b0e007c0d6870d0dd20e4c024877d046210c4398856d0f6a0f5425984910a1d007e00d85870e32026c02f82fb037a007c034810902461c6c20e82ef0e1a1c24388874b0722012416686ed0f6a0ae425a8209061609142e08377010a19ea00dc7190136017c06481bd003e04242f085e50b160ce4011816b0966141c00d8025004e04b42a7870d0e961bd438a409b8e3206f4034810902461c6c17d830105de1c341cc8397064a08c402f85e5032a026c248849b07aa15b4384874b0e26289c387409b837a0e5c192839900d2007c28a809b05d50656201807b032a1a54288419589361ed4218853c80bf0424386805f003e03240de80690212048c38d839707320c9415882eb142612cc0ca405f8602007c15a81bd02120bec38680490dda08d438440498192012402f8a130a120af41c8809c846b16742d782b100021d2c1c941238c7e19243864109837a0324084812309c21b7401381728247191c034801f04b6190a084c37f0d06007a034c01f05f601a41bf828f00d203242f385e10b121c6c08486250a02263416341098e3613841634069803e06f4064830305f60bbc2f2870d0246042411a8a1302da05cc09d814100d2006c27c807f080e124409280d908fa1c6c382841d059a1c243b085af10ce15b211ac1090966137438d81958f6a1c62084c70d01920c0c17d84f309ee192408487330c7a0ac403f8a9309f6284a091c325009a048a0b2c4d7092e0592091c12d024611ec0ca41ad89360be200fc067019206b40de816b06720bec11a807f0536007c0b98293003e019c386828b034e142404e429380fe019c064816b030a0dfc1938a850f02048a11ac067019206f40b9816b09562c5c0de80c900ce05ac19c8293086e08d2149c5e50532162a11ac2fb0192019c0d681bd02e605ac180829b09d61c6c00f820703ce0ce40c284b30526160c15c823509ae1c940d384fd0a0e049444c847f07a60f0c3da872a883b))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c34882f106b2184c46182170ed602f43cf43c780ae126c3a9807f085e274c1e38836886f0d6c26e8627086e0e8c1598406879b1c3438880310df20f34386801f0803002414743cd8e2a007c1e6870c829f132c0a743cd8e2200c437c87110e3210041e6447b838e09dc03f43cd846e1cdc38583cd0e1e015c23b86cd00360324033887f11da26ba23bc773038e09dc342807f00c610bc41b446786a624f2204c55d073e26ba1e6c3a50de60b4c25d838a803f007c38240d389be145200fc01f079a0aa438c401f8e1a007c1a889a91362034c4e68a67149224443d843cd8e2a1c3400f840906b61c641ad82d90e2212fc1e641538be6054c49344098e1a1f844944401897e0d441e6c83512b502d625f87f7016a11da00fc7050e1a007c1e686f90062232c38a43ef92fe1c3a1e6c01f0e1a22ec38882a90e32007c38688bb0e221be409183c184561cdc385822184ee071c03f8063038216e40b980cf0781026e2fa87b30135007e00f8221071b0d6c3868b0505931674492422184421c6200fc01f0e090aa61ad8988803f0884386877305aa1c641ad84dd0c4e10dc1d184070722007a110c10b0e2a1c341108705069e07c416482a8844308843888ac30ee60e340a2438b874a287c29f8539047e005c28f86510d1e07da110c7730e1a0e2c30a838d0192030c00585cd04410e3638686150ee60e340b9816d00ce08841e0c5cd0a790e3624d870d0c2a1dcc25984cb09b6101c1c687090aee19e430f41538bea1cfc14a8152871b0c1439b83270c3e1c2c027801b0b9a14bc005438b8e2a1c3c1d289c70de61cdc4d780af09661c2c00d818d838e09dc0c6817286c3125c525855c86870f3c4ca4315863e0be44fa81ca820b086418f811d036e072c112881b062a0bfc15e829502090cf610c81c3063e0e6c19cc77d09be0af218bc1c304320e5a17cc2e3063e0e4a177c22b092e2b0c2ae8145025a049c0b683ef015a0534287428d82760a320a2c22b092e2b0c0a242e1857a0e6426f8590857316142c1887c852305040b78291067d042626481c902110ace1c882bc854f02bc152c08311ea044a150c6050cc219ec3728060852f1a7416b820b1281028e2fb87ab0c0a19b417889571136251c3d4836f0cc606ac3b6820b01ba032c3b480bb054e028a13ec33d027601fa139c5f710e908d61cb81af0b220e520fdc1bf00fd07561ca839705be072a0e3c13b06790636031807e830b1c244b886f882e31c441dc84670bde1e441b081ff0c021b2c13e4123824605c42f08625024600c426a871082e305c43858123030a237c1ad4185830a048c30a80310e2213842ca806906b506160b8860d0e16048c01887110bce178452d82cf0e120e240c284d505fe0bf41af800b06b6033c49286211442160c1e64185869a1d7a0b8c0310e22048c26a82fb0e12048c0e383650bc20d6c312412380621c4438c81d502460b64115871903aa048c33c82fb0e120bdc16c806700621c44067817302e21b740cc818d06720eec0c2870f0e0a1f84020880f12090756366825e82471c641bf80310e22179c2f081d502460bec384828f06ca07ec0678067045605cc532850b0a060af20fdc1230e320bec415870883ab00c438885e70bc20b2c1c580cf033208ac5108a650dba240430b41c7838e0c0c00582ef100e1c4c018871103aa0e2c0d180cf0945075630a81c70606002c17788070e2600c438885e10bca075403483c105c200c438884cd09c20d341e141d5860a0bbc4038713124e0c3406c80310b761c420e3c0310e220c141778301124e1c2c403871305de0c3406c85bb091218441598634837b136411a856c8363010444e419f84320e6a0c5c067019205ca0a3c12713ae13ea09fc2a501e904963ff8a8c811708ac24481c300ef06c40b940698e3201dc16385ed028e138431480690e160be427181470686233c16384e10bda10dc1d184070c4a1104258863f0b6204fc09280cf0df21c4c00582a110e501a6163814709c21c3c2f68629011604943898069092e2b0c3b981458c2e1572034c2cf11c622bc58285a90be21be44508425084e062c42b8069028a26b2092c4890801022e16384e10bda18a40458317024a11040a0896d0a02205a0c5c5f101960b3c58288a1071a16a4212819f052d049618b8124828f17c43878715058e17b422581bd049613540e3862b062e101c24f844112da125c24485010df21c4c25881a301be17ec0978191028e264c034838d0196073448287e10cee002c00680050a3e14e41d0876b10ae062a034c37f06ca01a438441c78be21c2c1a2835f11e2233c46f838b07122a8c37c87e105aa1a6400481d50e1106f616788cb069a0e3c3b3870503460ae2045c5ed09c2189203bc1bd058e135424a85ed0be21c5403b862b062e101c22081c708f60e7c36685390a7e14642eb81e714da0abc384871306ca0c2c40382090df2106c005827303c901de2f8849507b6112c16788cb115e2c142e287050b3a108c03b838d0332022c28784e30c6a173c29c853b0032172203bc3650e120bec004822900ee0cf446e8190837b06f41a1870a837b0b1c26a84950bda17c4320870b0e260d7c17c88cf11e2032c27184e509d207ec37c81cd11be0a843b58709081218ac2038441037a112423d8953001507ee26a8495083603b40058643068a) (ReplayFast.packedGroup 6 0x13bc27a841d0efa16742b383610ab6094c1288505080e09e403f8065013906e601583db048e06ec0a241b78056091c00f80230c0a17c438a8a390f6a186409287110e161fc450f866d01ea0e9425a873d03da07d41428539047e1c2439d85c50bae1b1c05084270d2e248c10d8312805700ac12381b70e0a112c3878273037106de0db870483730dfc00f80230c0a17c438a849503720d4c1a486f9038608ac385873d0e1209dc07a82a5015e118c0b6839f07660eec0a0813d0a7e101c00581e70bfd06de0dc8715003e17c401186050056091c1bf835306921be4388870b0f6a12d425d8b11075a113c14d80f50e7a1c240db82a503da0a1407088e3026d06e600f8785004500ae123870f005606e4382402b80561c120dcc01f004618140dc83530c3106e619281b880571c44123801f0be2008c0e4832506fe1ed425f870f0536126c02b81b3009e15cc01580d90ef220cc389429b803e008c30287150c3211443b0424780460dec38640f581ea007a092c01f05ca1c5207ac5a913f5008e38a80f500461c140f887f11195008e07a8719003e01a4386864b0046192c1ed8715074a1bcc25989c7133602bc0e1817302da024428981930efa0e6207ac0f500270b3438a81f1003e232c24388a7048e14fc14d801281eb007c03480f5024a1c42139c01f0e2a169428d87b30b820e042df41258e1a0c6c38c40f58e0a007c034870d0e3203d44bd870881eb112c382801f00d21c3438787190be21c5407a86f9024a15cc0db81ed03ea09cc38980e5098a20c441083cf010a284402342738c96007c24783d3094e21f415b859d131e16fc21182aa836f049400f87150e0a1c3c2f887d710d214fc29d839f0a32147c0288713100e09cc07283750d8220c2028c573091e0f4c16e895907ee111c028800a824b007c38a85f10b4a146c3d984ab0e5e17042df853903da0b442058429130206dc36983770dad03d6386864b0e961172009c0850026199a015c7750f5e124c07a802b02490f3600f83a380d21c321cac5fd1246208a1c0c53903ea0b442e442b98c0a208c31984e30b3a22c215bc87d057215a415b84f2837306ec0dc437b93be007a1acc5db0c5a0c2a19cc61112dd0c0e1e9804586de1db43d480450b6504de32d873b0d0e04dc45c42f18ed619bc35b823e81531344054858685d702644928a8d12650b26477853a825b01b4210412580ae15cc092812c84ef0364072848b0e2508ee49280990b3a170415d839903f706bc0fd4125937e1df409241f786f61b5c33741b9958627ba0dbc75113690636181852e81632b0c2a280b08223136408840b1816206320a8c04111b62452058c1b908f5026e07d89d7158102662678924803f026c00f82190132249204dc01f043202c4468809b13120c9437c831f0e221c2438985090d65026e00f821902a20c8415e88d10df2138c0db87150e0a026c38941b7803e0864058892505660af40db81a70396189c26b83a3080d05460a8832a834f086426f84ff034d0546384801f0432249400f80b1039206dc10c871513120e6415882eb02a207544db83590e220fc438741b78552007a0a8c7cd0e9502c60588718816b0b8c1b040b1816a007c058831f020a052e0a5819e816302d400f87150362061c0d88219124e02c42db835302960e6c0e481cb0df20a7c468861f12b6186452487090e2612e42e985d10c0e1b1c11c87d702b209cc34b823a8297086419c40b183620c940a583530df2183c30c89af0f9e1b9c38485d30ba200640f68657016203740a880a48297086432e81b70566052a0d8c21906720d820c3c8610e1505ae26384410b1211240a484b080931224269804881330e5c1ca81b70131052e10c816b06760cfc181814a813707c416687df036214ec2ea809a816b1c6438280b5003e034e10c82c911a502d600f8219016a034c1b088610e1614840fb40d3843209da05ac0b5003e0bc40c380d30e21061e25f80b9139102d637c801f039202d410c8709030e0e5a119c0f7088a08cc17e8a0e86c3070c1cc40b58e321c141b080b50e2a0e0422588ca87031c4425f861c86c302d437c871503e20d8438a801f04321c4449c870f03e20e041e3c4b30952261a1e0ca390e1502d605a871883ab136449240b5803e02d418280d38432075419581c9092e24b41cc85c50b22108c06940b58e0a0bc400f871504321c4446880b50e250e361c8840686b310bc4c3434f8e220dac38542f1803e0b860e182a984320b8213bc2bb0b22170426f8532846b08642424217891201220acc0e502b22082024c2950b76012428841f783960e620b2c3210469007e10b82a90e321c3413b8715003e0bc4252823706a2068c1c782cb054626c44d48a49135e171c08d86e70f9e0ffc00c895b06521a4c37783e307be07dc2df81650b550bc61a7870d0e2a085c22582f0869f1c3413b81230782085a1a2c7830e150bc61a786190c1210344d483e508bd09de37c870d003e2544182828f0e321c344158217092e1c3400f8773158608ac13b854512ee11dc0a24277842e125c2048714842f0f341c6801f0e1a1c4401886f900120f3410b835b11a1085e38483cd0e3e10dc1e6821706b60af210bc3cd0e2a1c34388801f00621be4389899b0e1e10d4580835b09c6137c33584790d0a0f2407583c7053e214c2f08277068a)) (q (ReplayFast.packedGroup 6 0x1c6432587230c4e1c24497810d1336247c084870f0e26126c288809d09c613b2034c07700be007c00282c70026072438287190eea01a204ec0bd0661022e00f873b0ca6032c47182d7124501fe27284ec80ef1eac00f405f803e00142bf4033817217c40cd8383126e032c39d4005803e022c3028005006608dc009809d00be122424b84950c3215ec1ea80cf00fe18e4115895d0b961c2c03b803d080501fe03f870c80bf02741158033003e022c30a84f90c0a001411b870d05aa033c2e284230a2e14343b981c109c61be419687b70246017c384409d8116007c019878506a21c32045c3cd0067001438a801f002600cc04581c90456125c56184d105de0494190860502da04bc2ae839f0f26151404e80ed0a7e1c24385891f047e079c0f98183113609c4134820904c2027c0f2800a8067007c09280c100260294092808b092e0014339801f0d2a1c541ed844b003e03b438487b5098212e401981f3015a27040058463013e0e7c1c240338e2a007c0c185f10a7e239429d86c7075e175c019866f12461e941ca40a5814a004c07a801f01831c2c1a58784814b004c07a801f0d2a004c04586730e2a03d400f8005092e1c3c38487850f6a055426084b902be060c48f80f30182118c1cf853f0a7208fc0f985d70baa1dac39d80e701490306009808b0b9a2702056c0130b9902a61a583328117007c0928605000a17c41bf8013011602a411581c30df2030438480c70e161d0c06780db01b20a94057816d032202b40a6884c81b7070c11584951332172c0b681730a8a019c031812a819f1c5400f85a50f66080444140c789a217342e540c1800a08ac00f85f1002604340c182770f520a94273870a81530dfc054830507b6007c302844b0f0a1ed41a584c109721be438a891f02be057400f85f10d621dfc4b489070b52168439d80db05e102a637c8715003e247c3c287b502be057427e87088117049400f8605000a08dc009857b015208ac0e186f90e1e031c06080cf015e022c0b6817307aa064429b806700c618e436e812b8016045618e81390e05033e07980410be20dfc08a87e901b205e4067865511e21c2a079c2d7107d033e182837f065e0bec358831d0b52082412a40c1800a007c09280a90df208dc0e1822b00260dfc1958709018202bc045816d0e26251c385839302761642060c01f000a1c540c1891f0e1e010430285f1054a208406c83070e26208c244843f105102a60928005003e1e143da815d02be1be43f4870e806f03a421d4005800a1c12011c0c501e604aa002c01f000a00dc01180a90182033c3c240c1803e1814009870d12a21ed44158b1909662b0c3b9867700ed02a600f83a300470724192885f00ae004c00f87151382008c0f1846e806f007c01b8005015218140608619019f257438540c1803e185427c85f1092a004c3c287b5096620242ce85a50ae619dc38680c106a2172c11487930acd0306386870900fe0d9415c40a9803e0e8c01bc37f024a033c0548125000a007c1bf86f90e161c243d4803704ed02a60098315024a007c1bf80050f0a1ed425986f90e1200dc13b86770efe02a2002c005028a0f3400f870d01821e120a2c0050392004c2cc40698c960e72002c44b0026007c00280690df21e143da8351068e12cc38580c70e1e19dc2e581450e1206e603b8521080506de033800a828b1c5400f80690be21e141a887b50c0a0d943db81cd08fa032c25085a9098610941d082bf0a72175c3014005800a1c34092c01301eb1c64325824a819f007c30280130e1a0c5430c870b0696070c17c403d847a150c0c8833e806f1c5400f85f10c0a004c28d85a513c61d944734005803e1ed425986050c32004c37c870d0e1e031c01b8489007a1c2c18a86770e120014054c1c3015101de0b9816d00ce14f201ec7130df2004c00f834b128e070c07a4037818e1c3c386801f0f6a12cc00980cf0e160c5433b8709000a070c2e58076800b1c5400f87b50c0a1864009815d02be130425c81130232201406e803d006e001416489a50fda23bc0e88580819f1c3c386801f0f6a12cc302861900260d2c0e180cf0a1e138c3b680f585f21c22067c01f0c0a17c430c834b0e861ed42598013084602442e28173015e1fd416d803d127d031e3878715003e18142fd891d0e2503061a8809d8ee6051203fc6f90e261c241b281a480cb1c2c1af870c805701fc11e833e8047088c23740138e2a008c01581f10e9a0d4c29f839f0026019437c84970ab9019638a801f0056121c465401380561c540f887110fe2004a015c70500560f6c123837f003e008c30285f1036e112c51c8619024a0d4c38580f50e7a1c240dc86f9038602743898489087e022c03280af054a036424084f5049d027600f8715004600ac2f887b501ea181430c8353048e0dfc07282a5013a031c2ea843d075214ec06081ed0c9d031e00f85f10e2a008c302861908ea11cc31785c10b7e0f7431e409d803e008c30285f10e2a032c31a88070942175c17982f50db50196011801f0c0a17c430c8353048e00ac3da812514721c2c39e8709036e06e437c81c301ea12cc1ed837f00ca1c4c07282a5015e01da032c023003e18142f8861906a6091c015812514721c2c0db81b90df2070c07a83db06fe10fc04580af018e033c152800b0a620364111848109c6) (q (ReplayFast.packedGroup 6 0x1e9c0e1816d02e6064403380631332002c17f8114813f12cc2a0822a807b0014028870f0df217bc04087050a5215dc04f83d5007a13cc2b68209122a079c050860102cd028600285ef088229b204fc0050bde10fc14c8489031e101a040c4710009005e38c80170df21c24040870d051e125c39b870b105608ac05840818102086417540818102027400284970bde2b0c11585b10aba16242d7806b134e0efc2038005092e297c03585ef0b1207241e28a390a1e1c2c27881930dc5020600280a1014a125c0e482190152020404f85e70d8a1b340c3409f800a14a42f780490c021b2c05681ff013d02b600285290bde153c4f88a75037a158429140a985c61f1a052c0050f461f0424c83e103fe270420940a1800a125c0288081014a02842f386c50d9a0302052c005092e17bc0ff82071382269c0058589031e119425985410b361c2a050c00500a21c2404084970a5217bc0508589138202a42e6870a8143001430080c1000a14a436585ef0b9a027e4d385e8810300140e484970bde2b0c115816d03161d5c268814d078a143a00bc0170e31012600285ef0722131c2208080802f012400285290bde1c3414781230e6e1c2c00b85e9088611041e186010123002c0888597080d005e38687090e6e0a3c385805f0e0a18143c2836506a223fc115805101221c3c389804101ca201c410875b06120bd41f780170e81017e00285290bde15c43df86810cee002c3a386008093012402f408b800a14a43e0856f03ce23aa024c00502160dfc2f78709124e022c04f821901421c3c020886f014a1c4c10b87e50091029602080e5104220540d08117016e066c0fb4049800a0104384810b0bde112c1fc85bb042e01241e480d9098e17e41f481a10c02044438540a1800a1c2411b85290f8215bc02881e710920b341a9860f0dce0c64144894b02b6037a04fc09f0e1e0104052871301221f9405040a581ca0564410811702ae20ba050c0050bde122421f81290122063c38584c7080e23f412486cc813f014404ec3530f09022e085823706560c5c11589270e120dfc302818301161c3c02080910e26039408b88f50b461952048c0050bde122421f812914ca1c2c366807681170014115849504ee0a9c52f407f8c02110c365800a80bf017c03f8005043214a42f787090e0a249c2b887bf10c21c2c36688d1057a17a438984e3086621e203fc0050a521c2438287b50ae21efc3c288610e161dfc36680e500ee1c4a02fc70900be01a60d8870480bf0dfc30281c300be28e4002822b00d217dc29485ef0e0a1c2c2b887bf0d9a01dc1ea871301ca04c41ba82a5015e05b40b9813b027a050419d809109e2002c13f850f0f7207f4203845b111101de00285290bde0aba034c005092a0d8a02fc1c30456017c00287050e261a044a3860105221c2a02fc005045617bc3d381290b961c1433b870a80a300143c886010f45011629a8004800f0474190848d0d1a03ec00389030ff100e601c83e6806719f432b820b05e603ba012c5e10ad609f200fc28d0b21006624783d30206178c22381ad00a1004e39d813702fe22e2002c0050e22017c012801f0c0a1c5400c866d0066070c00282c70c321ed448f84b3096a011445587150032007c01287b50966033c18886050cda00cc0e180130be201a419080550e1e041c3f383b7015e027c0db817280ab0c840e1849b08d6013c389805511ed01a600f8005058e00cc00c8715004a181433685f10c32247c3da84b5008a033c188870901161ea407480a10e260c0c083404580262214009801f0e2a1a8432d851d0b4216044858266804b00cc00c8013004a027400f80330386004c11b87190c9613743c68165019e1c24385892f11361db433181090c4a0824271859d0bba14441f683fa804b00cc009804500d215dc012807680d3006401981c3000a01fc09940458066070c00c82370e320cac32583968033017c00c87050066070c00982f880331c14022871500d2007c3da84bb096a181430c80330386001416380130df21c2400c838b064a0d5438788b303650116034801f0f6a12ec25a801f0c0a18640198005058e004c3848019008a0d52034c0690e09027638c84dd00ed01fe26e871880ef070c38c878d052224ba034c03300261c6432580b4808b17c44a381ab0f521db433180dd0269006638a8013003e1aac35686930cb61474472823f0b42160400c88bc8067001438880770e2a011437c801f00fe02e40198459074a0eac22984330fa6203445b87f7144a017c00987190e1e1c4c325848f00d21c2408088630b221e1c06c884b022501a600f87150be2247c045403380d20f6c25e84b7008a1be405c8715003e01fc4838a25123e00cc4d285bf0b8210a416287fa80ff01a402286f90e32017c03f870912f61c1203fc7150172017c4e383ad0c960f6c0228013060a201432e81990396046414f874e80d3011437c80b9020d011603b871500d2017c00f85f10026027422b87190c961c8c384810d030602943878045086a2c0421c80ad0d3e01fc28f81eb05e6082c47281db067209aa03fc01f021a17c403f808a815b10d400f85f10e2a1afc32b83cf0a3e0bcc10583591329011632580130e461c2400f871306320424022892f0e16263c31184070bc219fa052c99b0e29027638a8069003e017c0e480130966) (ReplayFast.packedGroup 6 0x11b4248829507a22114005800d00ce0324026802f073e010a041c5d30c3101d6003805b004d018645d870c80b706c4015c0250056044c018c10303361c22015c005006200ac0e18927000e1c4438487190e1e1ed425984b50976258402d83d500c2030c064800b044603b2030c32502da04ec127405b800e1c443028325022611b4248806102ea0ddc3be863508fa0464271859d108a244c0054031800a00ac19781c30226001c49387110e121c6438786f90f6a12cc018846d0d66069424e84e30c5e143c21185be806325843da84b50c0a19b40e1837f0062016c030807501c20a92030c9a505420dd423e405b896602bc05d844f089a01840b985db03b214940eb805b03a603840878287018202341f540318bb20bcc0308455074e004c4af803080c302ec4d9801300631b7c016c5a100c100ae015802c800b0014018404f8d6a01fa018c0070e22040c386828f0e3200c437c87370e1611dc2f081250d99001600281b0806b086405a4005800a00960038711006a1c32002c005004a1c22002c0050e110096385871906fe044c4938025013e061a012c605000e1c441ed86f900320c0c3894005800a035c38c80ab0e26249c08981c30c0a0dfc1ed80190df20c9424d81b3009e1b3404b4019886a039435981a5106213a41ba83cf01061af405d876f0989001601280d70e32070c00c80cf0d9a0c9400280970365006606786cd0c0a044c49381030df21ed425980190bbe02dc38980e510620f2419d8565050203b205bc103091e1d7200cc0cf124e040c08080b700160e7c09e816d015e00643c44025804a00ae06984cb0055037e2e680de820f248c06540f9899e042206bc0070e2101e607380df00f20c0411740c18d8e1dac09b892305e608541854093867202b4364402d800e063c171809302f100960c782e3005a0a7403180248057050414881bf035e00aa055c10301ce0ada04fc71912ae1c2a049c341053901e608180e707a62124077402d831e041a003c007005a024c03c8009088213344a9813905fe02ac005402d800e01e40048103005a125c1ad81c1013e0e4406081b502d61dca055c0cd034100b6003802d012702c4383405980d60024232841500b2024a016c1d1000e045407c83d5005a058438680ab0c1a0532055c20f108100b603c84d5092e01ac20d80090206044c05580b1020e040401680d68157044c03c8497001210142c4800b0156088c048812081f301e4003841b092e13540048103087e0abc2d781f906021c1c05884ef0962120407c814883b7027c0e041d18636001a090c4f3056204820acc4e102b105860e68006829b1c740b04109844e042209ac1c90551030600484410e8e0534060800a813f0e44263851080f3001c37c870700f2027c18d8407088204e4091870c812b044c0818094822b04d40998115013e101a0cdc21d0e1504fe02083e6812b041c0cd8094808b011414b4005827e00120b8c1710009073619b8004838323e400241bd849200120d6c2b5000906ae118800483432884002419f885a00120cdc40f0009064e0f780048323081c002418f8f8a00120c3c203000905fe2cf800482f3152c002416784de00120afc419000905760ff800482b71cb400241598b2a00120abc04510a1055619a8004829b14b4002414590ee001209cc25d000904d63d1800482671e44002413188fe0012055c0ab000904be49d800482571e2c00241298d860012092c7d900090466423800481e303c40024115916a0012089c571000904263b18004820f12b400241038a520012080c7b9000903d61b3800481df22b400240ed91b20012073c56f0009037e3e8800481bb297c00240db91e6001206bc9bd0009034e3008004819f105c00240c781ae0012035c06b000903063628004817b29d400240b994c6001205bc547000902c646a8004815b011433840a9808a149a052c6f1000902861f08004813f163400240958a9a0012048c1fd0009023e102800481170ef4002407f808a0ec203cc593000901c61df800480bf152400240518aa20012024c52b000900f62f5800480470ed400240218772001200bc575000900262f78004800f005c2258719000e1c3401080090e0a012c00b80070e1a1c64011825f000a14a42f782fb014217a430084430d960242011c0050e1a008400487050a5217bc564870b014218043658497032a1d5c00581ff045a165c4b1840680430014386844b0042012c13687048043001438686f9024614a42f7802100a2012438786010d021c143f083ef0082079c122854f04120e7c53a83e709b20252010c0050e1a1be409185290bde16f4385805f01421c141e186010f460fbc0f3854f111617344d340078e32005c01e80070642125c0e480230042002c11689fd0781001e1908081000e029424b81c9033e1d242c84007800a17bc00383210a52125c0e48051004600841ea800b03fe0bf4116807904f613cc2b6403d81021c1401e80d300e101de2e0859d04322492038c005007a14a4038870b0432075403b84070b2e01fc43085ca80ff027c43080a880ef08641594071800a17bc17d80a10b9a01fc2f4403d800a1be404087050a52181401e82cd14721704385859d05f6022c387836d041201dc038403d8df2020438280510e1e00f4385809f10c202a405785cb011e1f6a054c0050bde)))) (q (q (ReplayFast.packedGroup 6 0x169c46884eb0e2600ac122801109c6021401b87ac8077005c0018039859a1d8201ac71109362b0c11580dc800f001424d800702ca0864302800302ca086419081c30b4a239c1c984e3057616442e180f70846049c0cb81690a1d001e3848003000a005c11b80010b3a00d410c81c3000e00340d384ea806b0434001401780d2070c00185a50e961c9a002c719000a005c019c003059a1d8403b401787b6004c0e186f90e22009400f81770e1612cc0a7860b0afa19b400b8219034e0af200bc003116e239c438820d031200cc3b480bb0cbe005c156403389ca1fdc05d873a804b000c11b87090656043418b40138012008424a822b0326118c2d68460800b000c1bf8705002600143888025060a0cf4302876111ce21c43da82d1058206241bc84b50976098c3b5402580061c14002871100260f6c38481b10c0a278c2d287610cda16fc1ba837705a21f72002c22b000a05142e5401380061c141bf8013006a1c244f185a506ea0ddc1fa401b83760c841c982df0466164200bc6bb00fd004e00b82e3031e0c7c12b822503f60be2003c0030e12021c3824005828a0084004812f08d2023c4d3400380060014003870d058e0d6c01c8032800b06ac001c0130006001c38887190e1a12fc16c861e8007009400180050026010c003871102160c1438c870d0e0a1f8400d82f7007a1c3c480813102a60114389401b80861f843b9870502160c1400d870f007a25dc2bb803a807b0e2453389a90d16155c0bd865107fe1a2434d803f0351006e02187e107b6240409881530e2601144bb801b04b600f2022c38f071226a4345855702f61b2431b86bf0685009600980248087067c02b812a8077053c0064013800a000c0098719000e1c4425f836b0e16183c0e240138006001419083170be2004c00281bb00060c8408e80070e221c64382870f0c0a19b401d871300860b342e08a3912c2238c2d4870b10ae210c4474043864206ec1c9816503760c8408e82df05ce164446480fd0e920bf40058507031500ee07d84911206051a009c00500060c840dd803b0e7e004a01dc4930135004e00380550e21001600380270e32004c002800700631c4437c84bf014e08643fb802391a21c4a002c0050027004c00388e10e1a000c011803b0386001c38c8081006101062f888bf02a2022447a86548077001c39e871105f60cbc47085f1060a1c6437c87050e1e1814020801f06da19b4104831d01b21f6c08b80b3017623d416687b50d6225844a18918803f0a0c0e180d30aee101c26d806d003e05cc0b7829d005204f406a40238006070c0408023000e1c64018c7050d2a05da011c0d70e32181414182fb0102039c1ed81c30df21c1401e866d006228543da8407096612d4011842b083e272c0b98713059a238c05787df0ca2013c3b840318be21814141803d0cda020438280e707b6040c0188435119a13a402181e7059a00ec495824080870a0c07380ef00a21c84011808b110e04f44278406807b15dc069840709b6008c215812c8063039c0818713063221f406d86390b3a18c427180ff0016022c02881910502221a001c003006200ba01cc03d145100be1ad802e80670af40ea838c8063001c2bf81ab000500be01e86230c4a1324058402d8c9600f426e86248033192c0b3400380061c2438c8019005a20ac386402d8432001c38884bf0c1e02640e582a88033000c009c719000e1eac38840038006001c3888719000a1c3414780610ee61cdc385800d0996136c0698111080d00362e684d1031613ea002c2190475000e00180070afd000e0068005000e249c38887090e321c3c38286050026042c001866d059a1ed407988e303d212d43f683ff0d921b1c05486bf072a154c274803307a20062015c92d03d1000e00387110c0a0dfc336800306de1ea444d80cb06e6090c105833901520ffc16988a3074e02fa001c0030f0a0d5435686a9005a00bc015865901d20c340798922805f181433683a705a603cc083865a805b0bcc10586b912460c2a001c6050f0a0d5435586a70d7e19d41e880190066000c2a980ad07fa00b2015c2f305ea196200cc3a70071004e00287190e0a003438780070e22181438486f9008200644ab866d114a0b343da87df11c612d400940198e121c1437c80070e220104187837f124e060c00c80e50d66208408b84e90176011432a401981460104187878506aa1aac35486bf07a204fc36883a7084e12bc32b400d804a00340e180e7000a001c49381030e221c64382801909360b343da84b30b8217142ce842310fa0d5c28787130792138c4ca40198e32181438480070e220dfc07383db000a249c37c803100321c4c0558078801b0014006810b124e001c38887090e321c14302802b0e160dbc44d830304161ea43b680cb0e2619b4075824309ca024a015c6050e0a001c388837f07b6249c19780df0e2619b43c283550d561ab435786bf079e265427284e90d9e120c471400d86fe001407383db124e001c38887090e321be401886050032037c3894005800a00ac02d8075000e1c4407c84030e1a0a3c38487190e1e063c39b870b001a006c0e3847b0d0a018c41b829d0846034c04a8391099605042ef84b0801b1cdc38586770aae1a2c54589a90d921b1c37585ab0106003438983231316225c3b5400d8cca1afc0c7810b046e) (ReplayFast.packedGroup 5 0x1c3c38983cb04b201cc00b801992ee0d1200bc011024608ac11040078df2001c00b84a50021005e00180070df200440d1824d1326073438c811b06d2278a003c0030b4a001c5828010800f000401380030002056438c8605002e0cb447384e300260f5c38780070eb21c5c3894017800600040ac87190c0a08ac43880111632019438481ad0b9606e2008c70d0003004400b82350001001624b81da8003005c008800304320014387870900361c1410980010b3a234400c871280370c940e4814a8033000c1c385d50db213aa00bc0290006001400885f307ae1c3c37c8019002e0d4c30784670c32292438885d107f208e438940178032004400b801b0e0a000c37c80050e1e17cc10c83d7003a1c441fc87130796096410886d1084e109428480e2803708641718105063e0e6a00cc01700220cf4382803305c1005e0018005002217cc10c83d70e1e1be43848017003a1c441fc8713079603940c285590fdd005e008802500d1004601480030032005c01c8237000a1c3c00383210ce61c2c008834b00061c5c0114011846e004400340198006005c00d85a511a6006438c401b8006005c00286050036239c27284e9000617cc38786f9079620043688259042219bc21286c68037000c00b82370c0a239c27189e3000a15e4106861507ae0dfc38787130df2006c00380210eb2070c388801f0e1605dc1b884b309b6053c31d88b7009202840ab80c70bc20102014c1ab0e31005e00b870503920c943988002802f005c00185a5000a1c3c38286f90fde0394384831f0e2d008e00186050b4a17cc23e88e7136226a4524818905d9005e00b81ab0037006c38c4017802e1c4c010c00300321c64302800507ae239c3d584e30eb21c4200bc02d0e32005c00dc0030c0a1d8443888e70f6a0b0416881890942198441d4017805a1c6430281c300061c142d2837f10e2239c0c482f90e120dd41fa40118036000a002c1ab0e32004400b8021000a1c4425f860f0269008624d844b043200840b88005078e183a010c00301e21c1200bc0110392001400b809d030e001c2c7834e802f112c24d8005013a05c2008c017002200c4002401d84321be43708022802f1ed40088005097e1c42008c00300220f640998005002e007425984d3080e1504307870b037a1b3433f401d843212540998021000a056c06e85e30886034400e802907e60294215883d1249005e001801107b2001434a8495026600840ad80dd0886034400e83f30856101c04e81bc80231e7434a80b8800f000c382810d0e11001638c8005000e00ec01a801700220c8418b401180060b3410c85f303861c2400082130b3a)) (q (ReplayFast.packedGroup 4 0x240aa401f8022008400f800700362b0c00881cd059e0d340038011071e1d9c0cc800586b60012010c00700362b0c008801d85b21c64208801e8037000c003849700120a2c00d82370046106c26a81c1003a01ac3d384630a8a1e4c010835b0af2002c03880bd0162017c0ef81dd0b1613dc03d807d03c20c74218811f0525008e00d80230006004416a85f304560b641c4838f02f61a44259871908220654007861a8047004400d82370896008c012c04b0e31008600083270041006e00d87050006001c26a80090516125c23180bd03820d6c2328545016201c420d806b00161e9c0088091043e014c27b885d04ea09fc167871d00dd008e003800300120a2c24b801d0eae01ac3c9857902be002a00dc01b003e004200dc011000e1c6400d873710561c2c115877309a10086003849700121d5c3d38058803f0ba4003401d800e126406e401b8002001c2008704802f042c003401382f6158a007c0030b9e182c0e7837c800f0004013800f000e00bc38c400f8022003c2258142801f001c007871906b6092a007c6f9000600440098351001217cc0d1838f059626c4151826514b226a4524811b0d9219441948383031206043328669001e02bc02e804702c6038c25987a70e25004e37c8003002217cc0ac8719000e004c1eb83f90896) (q (ReplayFast.packedGroup 3 0xbdc3fe801315b1001e00380110ee61f8438280090e260064006814f031a002a00cc005002e000c008801512ee1c2c2ab868b139a26a453382c302fa0d742da866b15aa1554122400f8006001400087050e3200442f9801505b220ac3aa8a490abe1a44533819d001d002600280070022124400a8295108a0024259814f0032002e0bf85cd036e04a2004c00700221dcc006825e800300040038719002208dc200801d031e1cdc3b9870b001a17340a78129031a06da002c711000e0024008801f00362b0c0e6834d0ffa06640028b1b00050026003801b018a0334005801f00222b0c2258719004a20ac0ae870901ea) (ReplayFast.packedGroup 1 0x22000c01780008007005400240018006005c008871900021c143f0800f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479467 : (runProg 6 (evenMask 217) (s2479467,get4 s2479467 0) p2479467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  intro h26 h28 h44 h48 h52 h54 h58 h60 h64 h90 h94 h95 h120 h123 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u112 := (R (R (R Z4027 u26 26) u48 48) u90 90)
  have u56 := (R (R (R Z4030 u26 26) u90 90) u120 120)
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
  have good : Claims4 f s2479467 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z902,(R u101 Z1891 101),(R u57 Z3014 57)⟩,⟨Z334,(R Z1072 u69 69),(R Z2219 u123 123),Z3430⟩,⟨Z538,(R u121 Z1279 121),(R u112 Z2467 112),Z3972⟩,⟨(R u7 Z719 7),Z1608,(R (R Z2722 u54 54) u181 181),(R u7 Z719 7)⟩⟩,⟨⟨(R u65 Z65 65),Z945,Z1957,(R Z3205 u125 125)⟩,⟨(R u1 Z389 1),(R u7 Z1135 7),(R u37 Z2278 37),Z3522⟩,⟨Z586,Z1426,(R u57 Z2499 57),Z4070⟩,⟨Z769,Z1724,(R u56 Z2808 56),Z769⟩⟩,⟨⟨Z161,(R (R (R Z992 u28 28) u52 52) u148 148),(R u121 Z2096 121),(R (R Z3261 u95 95) u125 125)⟩,⟨(R Z465 u26 26),(R u56 Z1186 56),Z2349,Z3649⟩,⟨Z635,(R (R Z1498 u94 94) u125 125),Z2573,Z635⟩,⟨(R u112 Z799 112),Z1758,(R (R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64) u184 184),(R u112 Z799 112)⟩⟩,⟨⟨Z285,Z1023,Z2164,Z3328⟩,⟨Z499,Z1213,Z2374,Z3754⟩,⟨(R Z673 u142 142),Z1558,Z2630,(R Z673 u142 142)⟩,⟨(R u65 Z845 65),Z1825,(R u121 Z2934 121),(R u65 Z845 65)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z917,Z1905,(R u57 Z3111 57)⟩,⟨(R u7 Z342 7),(R (R Z1102 u54 54) u150 150),(R u112 Z2250 112),Z3469⟩,⟨(R Z545 u67 67),(R (R Z1362 u28 28) u155 155),(R u112 Z2475 112),(R (R Z4017 u26 26) u90 90)⟩,⟨(R u7 Z725 7),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u101 Z2742 101),(R u7 Z725 7)⟩⟩,⟨⟨(R u65 Z69 65),Z952,(R (R Z2033 u39 39) u48 48),(R (R Z3209 u94 94) u125 125)⟩,⟨(R u65 Z418 65),(R u7 Z1146 7),(R Z2299 u173 173),Z3599⟩,⟨Z596,(R (R Z1443 u90 90) u124 124),(R u121 Z2516 121),Z4138⟩,⟨(R Z780 u48 48),Z1728,(R u56 Z2815 56),(R Z780 u48 48)⟩⟩,⟨⟨Z178,Z997,(R u121 Z2109 121),(R u112 Z3300 112)⟩,⟨Z477,Z1193,(R u112 Z2358 112),Z3665⟩,⟨(R Z646 u69 69),Z1509,Z2589,(R Z646 u69 69)⟩,⟨(R u112 Z803 112),Z1765,(R u57 Z2920 57),(R u112 Z803 112)⟩⟩,⟨⟨Z291,(R Z1046 u5 5),Z2168,Z3372⟩,⟨Z509,Z1225,Z2401,Z3773⟩,⟨Z685,Z1563,(R Z2644 u123 123),Z685⟩,⟨Z865,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R u121 Z2945 121) u123 123) u125 125),Z865⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z924,(R u37 Z1912 37),(R u57 Z3118 57)⟩,⟨(R u71 Z364 71),Z1112,(R u112 Z2256 112),Z3489⟩,⟨Z557,(R (R Z1366 u28 28) u155 155),(R u112 Z2484 112),(R (R Z4025 u26 26) u90 90)⟩,⟨(R u71 Z742 71),Z1650,Z2788,(R u71 Z742 71)⟩⟩,⟨⟨Z141,(R Z964 u67 67),(R (R Z2060 u103 103) u120 120),(R (R Z3232 u64 64) u191 191)⟩,⟨Z441,(R u71 Z1165 71),(R Z2325 u125 125),Z3610⟩,⟨Z605,Z1449,(R u121 Z2529 121),Z605⟩,⟨(R u112 Z788 112),(R Z1735 u33 33),Z2847,(R u112 Z788 112)⟩⟩,⟨⟨Z183,Z1011,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3318⟩,⟨(R Z487 u90 90),(R u56 Z1198 56),Z2365,Z3689⟩,⟨Z656,Z1516,Z2593,Z656⟩,⟨(R u1 Z817 1),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z2924 57),(R u1 Z817 1)⟩⟩,⟨⟨(R Z297 u69 69),Z1053,(R (R Z2191 u44 44) u171 171),Z3385⟩,⟨(R Z519 u3 3),(R u57 Z1248 57),(R u112 Z2411 112),Z3854⟩,⟨(R Z703 u94 94),Z1568,Z2677,(R Z703 u94 94)⟩,⟨Z877,Z1865,(R u60 (R u57 Z3000 57) 60),Z877⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z935,(R u101 Z1937 101),(R (R (R (R Z3180 u54 54) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z368 71),(R Z1126 u94 94),Z2264,Z3501⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1391 u123 123),Z2488,(R (R Z4032 u26 26) u90 90)⟩,⟨Z758,(R (R Z1656 u94 94) u95 95),Z2799,Z758⟩⟩,⟨⟨Z157,Z971,(R u57 Z2074 57),(R (R Z3236 u64 64) u191 191)⟩,⟨Z453,(R Z1177 u95 95),Z2339,Z3635⟩,⟨Z626,Z1490,(R (R (R (R Z2562 u52 52) u54 54) u58 58) u178 178),Z626⟩,⟨Z795,Z1752,(R (R Z2856 u103 103) u120 120),Z795⟩⟩,⟨⟨(R Z190 u67 67),Z1019,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3323⟩,⟨Z493,(R u56 Z1202 56),(R u112 Z2369 112),Z3742⟩,⟨Z665,Z1554,(R (R Z2616 u52 52) u179 179),Z665⟩,⟨(R u1 Z830 1),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2928 57),(R u1 Z830 1)⟩⟩,⟨⟨(R u71 Z320 71),Z1060,Z2201,Z3412⟩,⟨Z526,(R u57 Z1254 57),(R Z2434 u103 103),(R (R Z3942 u26 26) u90 90)⟩,⟨(R u7 Z710 7),Z1574,(R (R Z2698 u120 120) u124 124),(R u7 Z710 7)⟩,⟨(R Z889 u26 26),Z1869,(R u57 Z3010 57),(R Z889 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z903,(R u101 Z1892 101),(R u57 Z3015 57)⟩,⟨(R u7 Z339 7),Z1076,(R Z2220 u123 123),Z3443⟩,⟨(R Z540 u67 67),(R u121 Z1280 121),(R u112 Z2468 112),Z3978⟩,⟨(R u7 Z720 7),Z1609,(R u101 Z2729 101),(R u7 Z720 7)⟩⟩,⟨⟨(R u65 Z66 65),Z947,Z2011,(R (R Z3206 u94 94) u125 125)⟩,⟨(R u1 Z398 1),(R u7 Z1137 7),(R u37 Z2284 37),Z3524⟩,⟨Z593,Z1428,(R u57 Z2503 57),Z4071⟩,⟨Z770,Z1725,(R u56 Z2810 56),Z770⟩⟩,⟨⟨(R Z162 u3 3),(R (R (R Z994 u28 28) u52 52) u148 148),(R u121 Z2100 121),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z467,Z1187,(R Z2351 u48 48),Z3651⟩,⟨Z637,Z1502,Z2578,Z637⟩,⟨(R u112 Z800 112),(R Z1760 u97 97),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R u112 Z800 112)⟩⟩,⟨⟨Z287,Z1032,Z2165,Z3351⟩,⟨Z500,Z1219,Z2382,Z3756⟩,⟨(R Z676 u142 142),Z1559,Z2639,(R Z676 u142 142)⟩,⟨(R u65 Z849 65),Z1831,(R u121 Z2942 121),(R u65 Z849 65)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z919,(R u37 Z1906 37),(R u57 Z3112 57)⟩,⟨(R u7 Z343 7),Z1103,Z2251,Z3470⟩,⟨Z546,(R (R Z1363 u28 28) u155 155),(R u112 Z2480 112),(R (R Z4018 u26 26) u90 90)⟩,⟨(R Z728 u143 143),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2748 u125 125),(R Z728 u143 143)⟩⟩,⟨⟨(R u65 Z70 65),Z954,(R u112 Z2048 112),Z3211⟩,⟨(R u65 Z421 65),(R u7 Z1148 7),(R u101 Z2311 101),Z3601⟩,⟨Z597,(R (R Z1444 u90 90) u124 124),(R u121 Z2519 121),Z4156⟩,⟨(R Z782 u48 48),Z1729,(R Z2832 u39 39),(R Z782 u48 48)⟩⟩,⟨⟨Z179,Z998,Z2117,(R u112 Z3306 112)⟩,⟨Z479,Z1194,(R u112 Z2359 112),Z3666⟩,⟨(R Z647 u69 69),Z1510,Z2590,(R Z647 u69 69)⟩,⟨(R u112 Z804 112),Z1773,(R u57 Z2921 57),(R u112 Z804 112)⟩⟩,⟨⟨Z292,(R Z1047 u5 5),Z2169,Z3373⟩,⟨Z512,(R Z1231 u120 120),(R (R Z2404 u39 39) u48 48),Z3820⟩,⟨(R Z699 u94 94),Z1564,(R Z2645 u123 123),(R Z699 u94 94)⟩,⟨Z868,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u121 Z2977 121),Z868⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z926,(R u101 Z1932 101),(R u57 Z3123 57)⟩,⟨(R u71 Z365 71),Z1115,Z2258,Z3491⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1367 u155 155),(R u112 Z2485 112),(R (R Z4026 u26 26) u90 90)⟩,⟨(R u71 Z746 71),(R (R Z1653 u94 94) u95 95),Z2796,(R u71 Z746 71)⟩⟩,⟨⟨Z153,(R Z966 u67 67),Z2064,(R (R Z3233 u64 64) u191 191)⟩,⟨Z444,(R u71 Z1167 71),Z2329,Z3613⟩,⟨Z609,(R Z1469 u157 157),(R u121 Z2532 121),Z609⟩,⟨Z790,Z1749,Z2850,Z790⟩⟩,⟨⟨Z184,Z1016,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3319⟩,⟨(R Z489 u90 90),Z1199,(R u112 Z2366 112),Z3690⟩,⟨Z659,Z1520,Z2594,Z659⟩,⟨(R u1 Z821 1),Z1799,(R u57 Z2925 57),(R u1 Z821 1)⟩⟩,⟨⟨(R u7 Z305 7),Z1054,(R (R Z2193 u44 44) u171 171),Z3386⟩,⟨Z522,(R u57 Z1250 57),(R u112 Z2414 112),Z3866⟩,⟨(R Z704 u94 94),Z1569,Z2683,(R Z704 u94 94)⟩,⟨Z880,Z1866,(R u60 (R u57 Z3001 57) 60),Z880⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z940 u3 3),(R u101 Z1938 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z370 71),(R Z1127 u94 94),(R u112 Z2267 112),Z3505⟩,⟨Z573,(R (R Z1392 u95 95) u123 123),(R u57 Z2490 57),(R (R Z4033 u26 26) u90 90)⟩,⟨Z759,(R Z1657 u95 95),(R Z2802 u120 120),Z759⟩⟩,⟨⟨Z158,Z973,(R u57 Z2076 57),(R (R Z3258 u123 123) u125 125)⟩,⟨Z455,Z1182,Z2346,Z3641⟩,⟨Z628,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R (R Z2563 u52 52) u54 54) u58 58) u178 178),Z628⟩,⟨Z796,Z1753,(R (R Z2857 u103 103) u120 120),Z796⟩⟩,⟨⟨Z247,Z1020,Z2145,Z3324⟩,⟨Z494,Z1203,(R u112 Z2370 112),Z3746⟩,⟨Z667,Z1555,(R (R Z2618 u52 52) u179 179),Z667⟩,⟨(R Z833 u145 145),Z1818,(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z833 u145 145)⟩⟩,⟨⟨(R u71 Z321 71),Z1062,Z2203,Z3417⟩,⟨Z529,(R u121 Z1274 121),(R u112 Z2462 112),Z3959⟩,⟨(R u7 Z713 7),Z1577,(R (R Z2699 u120 120) u124 124),(R u7 Z713 7)⟩,⟨Z891,Z1870,(R u57 Z3011 57),Z891⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z906,(R u101 Z1901 101),(R u57 Z3106 57)⟩,⟨(R u7 Z340 7),Z1087,(R Z2221 u123 123),Z3445⟩,⟨(R Z541 u67 67),Z1341,(R u112 Z2469 112),(R (R Z3981 u26 26) u90 90)⟩,⟨(R u7 Z722 7),Z1614,(R u101 Z2732 101),(R u7 Z722 7)⟩⟩,⟨⟨(R u65 Z67 65),Z948,(R u56 Z2023 56),(R (R Z3207 u94 94) u125 125)⟩,⟨(R Z410 u137 137),(R u7 Z1139 7),(R u37 Z2290 37),Z3545⟩,⟨Z594,Z1437,(R u57 Z2506 57),Z4077⟩,⟨Z772,Z1726,(R u56 Z2811 56),Z772⟩⟩,⟨⟨(R Z163 u3 3),(R (R (R Z995 u28 28) u52 52) u148 148),(R u121 Z2102 121),(R u112 Z3293 112)⟩,⟨Z470,(R u56 Z1189 56),(R Z2353 u48 48),Z3661⟩,⟨Z641,Z1503,Z2579,Z641⟩,⟨Z801,(R Z1761 u97 97),(R (R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64) u184 184),Z801⟩⟩,⟨⟨Z288,Z1041,Z2166,Z3353⟩,⟨Z503,Z1220,Z2394,Z3757⟩,⟨(R Z677 u142 142),Z1560,(R Z2641 u123 123),(R Z677 u142 142)⟩,⟨Z859,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u121 Z2943 121),Z859⟩⟩⟩,⟨⟨⟨Z35,Z921,(R u37 Z1907 37),(R u57 Z3116 57)⟩,⟨(R u7 Z344 7),Z1105,Z2253,Z3475⟩,⟨Z547,(R (R Z1364 u28 28) u155 155),(R u112 Z2482 112),(R (R Z4019 u26 26) u90 90)⟩,⟨(R u71 Z733 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2784,(R u71 Z733 71)⟩⟩,⟨⟨(R u65 Z71 65),Z958,(R u112 Z2052 112),Z3227⟩,⟨(R u65 Z424 65),(R u7 Z1149 7),(R u101 Z2317 101),Z3602⟩,⟨Z598,(R (R Z1446 u90 90) u124 124),(R u121 Z2523 121),Z598⟩,⟨Z785,Z1732,Z2843,Z785⟩⟩,⟨⟨Z181,Z1001,Z2124,(R (R Z3312 u120 120) u124 124)⟩,⟨Z481,(R u56 Z1195 56),Z2361,Z3668⟩,⟨(R Z651 u69 69),Z1514,Z2591,(R Z651 u69 69)⟩,⟨Z811,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z2922 57),Z811⟩⟩,⟨⟨Z293,Z1050,Z2170,Z3382⟩,⟨(R Z514 u3 3),(R Z1233 u120 120),(R (R Z2406 u39 39) u48 48),Z3823⟩,⟨(R Z701 u94 94),Z1565,(R Z2646 u123 123),(R Z701 u94 94)⟩,⟨Z871,Z1852,(R u121 Z2978 121),Z871⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z928,(R u101 Z1934 101),Z3158⟩,⟨(R u71 Z366 71),(R Z1123 u94 94),(R u112 Z2260 112),Z3495⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1389 u95 95) u123 123),(R u112 Z2486 112),(R (R Z4028 u26 26) u90 90)⟩,⟨(R u71 Z749 71),(R (R Z1654 u94 94) u95 95),Z2797,(R u71 Z749 71)⟩⟩,⟨⟨Z155,(R Z967 u67 67),(R u57 Z2067 57),(R (R Z3234 u64 64) u191 191)⟩,⟨Z447,(R u71 Z1171 71),Z2335,Z3632⟩,⟨(R Z621 u5 5),(R Z1470 u157 157),Z2541,(R Z621 u5 5)⟩,⟨(R u112 Z791 112),Z1750,(R (R Z2853 u103 103) u120 120),(R u112 Z791 112)⟩⟩,⟨⟨Z185,Z1017,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3321⟩,⟨(R Z490 u90 90),(R u56 Z1200 56),(R u112 Z2367 112),Z3691⟩,⟨Z662,(R Z1521 u26 26),Z2613,Z662⟩,⟨(R u1 Z823 1),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2926 57),(R u1 Z823 1)⟩⟩,⟨⟨(R u7 Z314 7),Z1056,(R (R Z2194 u44 44) u171 171),Z3388⟩,⟨Z523,(R u57 Z1251 57),(R u112 Z2415 112),Z3868⟩,⟨Z705,Z1571,Z2689,Z705⟩,⟨Z883,Z1867,(R u60 (R u57 Z3002 57) 60),Z883⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z943 u3 3),(R u101 Z1939 101),(R (R (R Z3183 u54 54) u58 58) u190 190)⟩,⟨Z386,(R Z1128 u94 94),(R Z2273 u124 124),Z3506⟩,⟨Z577,(R (R Z1393 u95 95) u123 123),(R u57 Z2493 57),Z4034⟩,⟨Z761,(R Z1658 u94 94),Z2806,Z761⟩⟩,⟨⟨Z159,Z976,(R u57 Z2080 57),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z458,Z1183,Z2347,Z3644⟩,⟨Z631,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z2565 u52 52) u58 58) u178 178),Z631⟩,⟨(R u112 Z797 112),Z1754,(R u56 Z2869 56),(R u112 Z797 112)⟩⟩,⟨⟨(R Z270 u5 5),Z1021,Z2148,Z3325⟩,⟨Z496,Z1209,(R u112 Z2371 112),Z3750⟩,⟨Z668,Z1556,(R (R Z2619 u52 52) u179 179),Z668⟩,⟨(R u65 Z840 65),Z1819,(R u121 Z2932 121),(R u65 Z840 65)⟩⟩,⟨⟨(R u71 Z330 71),Z1064,Z2214,Z3425⟩,⟨Z531,(R u121 Z1276 121),(R u112 Z2464 112),(R (R Z3962 u26 26) u90 90)⟩,⟨(R u7 Z714 7),Z1579,Z2700,(R u7 Z714 7)⟩,⟨Z894,(R u37 Z1885 37),(R u57 Z3012 57),Z894⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z909,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3110 57)⟩,⟨(R u7 Z341 7),(R (R Z1099 u54 54) u150 150),(R Z2222 u123 123),Z3446⟩,⟨(R Z544 u67 67),Z1358,(R u112 Z2473 112),(R (R Z3999 u26 26) u90 90)⟩,⟨(R u7 Z723 7),Z1620,(R u101 Z2736 101),(R u7 Z723 7)⟩⟩,⟨⟨(R u65 Z68 65),Z950,(R u56 Z2030 56),(R (R Z3208 u94 94) u125 125)⟩,⟨(R u65 Z415 65),(R u7 Z1145 7),(R u37 Z2291 37),Z3598⟩,⟨Z595,(R (R Z1442 u90 90) u124 124),(R Z2511 u33 33),Z4112⟩,⟨Z775,Z1727,(R u56 Z2813 56),Z775⟩⟩,⟨⟨(R Z164 u3 3),(R (R (R Z996 u28 28) u52 52) u148 148),(R u121 Z2106 121),Z3294⟩,⟨Z473,(R u56 Z1191 56),(R u112 Z2356 112),Z3663⟩,⟨Z644,Z1504,Z2588,Z644⟩,⟨(R u112 Z802 112),(R Z1763 u97 97),(R u57 Z2919 57),(R u112 Z802 112)⟩⟩,⟨⟨Z290,(R Z1044 u5 5),Z2167,Z3359⟩,⟨Z505,Z1222,Z2398,Z3769⟩,⟨Z679,Z1562,(R Z2642 u123 123),Z679⟩,⟨Z864,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u121 Z2944 121),Z864⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z922,(R u37 Z1910 37),(R u57 Z3117 57)⟩,⟨(R u71 Z361 71),Z1106,(R u112 Z2254 112),Z3488⟩,⟨Z548,(R (R Z1365 u28 28) u155 155),(R u112 Z2483 112),(R (R Z4022 u26 26) u90 90)⟩,⟨(R u71 Z736 71),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2786,(R u71 Z736 71)⟩⟩,⟨⟨Z87,Z961,(R u112 Z2055 112),Z3231⟩,⟨Z440,(R u71 Z1161 71),(R u101 Z2320 101),Z3604⟩,⟨Z599,Z1447,(R u121 Z2525 121),Z599⟩,⟨Z787,(R Z1734 u33 33),Z2845,Z787⟩⟩,⟨⟨Z182,Z1003,Z2135,Z3317⟩,⟨Z484,(R u56 Z1197 56),Z2362,Z3670⟩,⟨Z652,Z1515,Z2592,Z652⟩,⟨(R u1 Z814 1),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z2923 57),(R u1 Z814 1)⟩⟩,⟨⟨(R Z296 u69 69),Z1051,Z2188,Z3384⟩,⟨(R Z515 u3 3),Z1235,(R u112 Z2409 112),Z3824⟩,⟨(R Z702 u94 94),Z1566,Z2676,(R Z702 u94 94)⟩,⟨Z876,Z1857,(R u121 Z2980 121),Z876⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z932,(R u101 Z1935 101),(R (R (R (R Z3179 u54 54) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z367 71),(R Z1124 u94 94),(R u112 Z2262 112),Z3500⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1390 u95 95) u123 123),(R u112 Z2487 112),(R (R Z4029 u26 26) u90 90)⟩,⟨(R Z754 u95 95),(R (R Z1655 u94 94) u95 95),Z2798,(R Z754 u95 95)⟩⟩,⟨⟨Z156,Z970,(R u57 Z2070 57),(R (R Z3235 u64 64) u191 191)⟩,⟨Z451,(R u71 Z1174 71),Z2336,Z3633⟩,⟨(R Z623 u5 5),(R Z1473 u157 157),Z2551,(R Z623 u5 5)⟩,⟨(R u112 Z794 112),Z1751,(R (R Z2855 u103 103) u120 120),(R u112 Z794 112)⟩⟩,⟨⟨Z187,Z1018,(R (R Z2142 u58 58) u170 170),Z3322⟩,⟨(R Z492 u90 90),(R u56 Z1201 56),(R u112 Z2368 112),Z3696⟩,⟨Z664,(R Z1525 u26 26),(R (R Z2615 u52 52) u179 179),Z664⟩,⟨(R u1 Z827 1),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2927 57),(R u1 Z827 1)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1058,(R (R Z2195 u44 44) u171 171),Z3390⟩,⟨Z525,(R u57 Z1253 57),(R u112 Z2418 112),Z3939⟩,⟨(R u7 Z707 7),Z1572,(R (R Z2694 u120 120) u124 124),(R u7 Z707 7)⟩,⟨(R Z885 u26 26),Z1868,(R u60 (R u57 Z3003 57) 60),(R Z885 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z944,(R u101 Z1941 101),(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190)⟩,⟨Z387,Z1129,Z2276,Z3521⟩,⟨Z578,Z1425,(R u57 Z2497 57),Z4042⟩,⟨Z764,Z1712,(R u56 Z2807 56),Z764⟩⟩,⟨⟨Z160,Z982,(R u121 Z2093 121),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨(R Z461 u26 26),Z1184,Z2348,Z3645⟩,⟨Z632,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R (R Z2567 u52 52) u54 54) u58 58) u178 178),Z632⟩,⟨Z798,Z1755,(R (R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64) u184 184),Z798⟩⟩,⟨⟨Z284,Z1022,Z2152,Z3327⟩,⟨Z497,Z1210,Z2372,Z3752⟩,⟨Z671,Z1557,Z2626,Z671⟩,⟨(R u65 Z843 65),Z1822,(R u121 Z2933 121),(R u65 Z843 65)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1067,(R Z2217 u123 123),Z3427⟩,⟨Z535,(R u121 Z1277 121),(R u112 Z2465 112),Z3971⟩,⟨(R u7 Z716 7),Z1606,(R u37 Z2716 37),(R u7 Z716 7)⟩,⟨Z897,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3013 57),Z897⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479467 ok2479467)
