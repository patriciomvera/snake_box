import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2295020 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15436447846) (lf 155653) (lf 155653)) (lf 106113677910173) (lf 1646665) (lf 140203907735787)) (node (node (lf 86321394720901) (lf 13422461000) (lf 86321394720901) (lf 86321394720901)) (lf 6715398561535624495238) (lf 101553310987325458780586000) (lf 141303419248833)) (node (lf 86321931657363) (lf 1450033) (lf 69825364451415) (lf 3350935)) (node (lf 120407060603027) (lf 4362575931) (lf 1071984270166769830) (lf 17046683655))) (node (node (node (lf 2483200005) (lf 12214796342) (lf 2483200005) (lf 2483200005)) (lf 8265006124671624773776) (lf 8560262142083443769540) (lf 508966138500743216)) (node (node (lf 647215) (lf 16107823216) (lf 647215) (lf 647215)) (lf 8560081976655523119240) (lf 5704925204) (lf 3211529)) (node (lf 47832447049751) (lf 132504104607919) (lf 9371954918371161129118) (lf 3342673)) (node (lf 86322065875085) (lf 17114292399) (lf 7047028777) (lf 126454038577176))) (node (node (node (lf 188423) (lf 13087801408) (lf 188423) (lf 188423)) (lf 2751766533) (lf 1053962173398220994) (lf 1007667)) (node (node (lf 3288604689) (lf 126458870415456) (lf 3288604689) (lf 3288604689)) (lf 102816082649251) (lf 118761685827734) (lf 3211543)) (node (lf 7896026205551422750854) (lf 3691405347) (lf 141302345441441) (lf 10469212167)) (node (lf 6375596055) (lf 35737886392352) (lf 4501501009324950700074) (lf 123155772080156))) (node (node (node (lf 84122371432581) (lf 688195) (lf 84122371432581) (lf 84122371432581)) (lf 56628540153895) (lf 663631) (lf 8188166204)) (node (lf 3422724115) (lf 1062946280693858444) (lf 14832853147) (lf 3211559)) (node (lf 720660063086346376) (lf 35737953558553) (lf 59380608024644) (lf 13422878792)) (node (lf 53328528793625) (lf 4899512325) (lf 131957302050988) (lf 123156577386536)))) (node (node (node (node (lf 1335429) (lf 102266795671606) (lf 1335429) (lf 1335429)) (lf 123708011454623) (lf 468418346611163204) (lf 140203907735727)) (node (node (lf 112711552868493) (lf 131954818023496) (lf 112711552868493) (lf 112711552868493)) (lf 1384489) (lf 132505178579089) (lf 141303352131776)) (node (lf 10537345173) (lf 35737416572945) (lf 105784551419033653416149022) (lf 3260743)) (node (lf 120409073868947) (lf 12953542839) (lf 8121032807) (lf 11543969816))) (node (node (node (lf 10000343173) (lf 13087752250) (lf 10000343173) (lf 10000343173)) (lf 2885984291) (lf 8560262142083443769480) (lf 132507192107185)) (node (node (lf 1433745) (lf 17047347326) (lf 1433745) (lf 1433745)) (lf 1400875) (lf 52232641470487) (lf 3178765)) (node (lf 87421443301523) (lf 106114751766673) (lf 6510329936) (lf 3318163)) (node (lf 121506572181645) (lf 864793395251757214) (lf 132506789404873) (lf 92369446043676))) (node (node (node (lf 1237127) (lf 12885590080) (lf 1237127) (lf 1237127)) (lf 11611185315) (lf 14027432133) (lf 67076786634802)) (node (node (lf 10805715085) (lf 131956831289446) (lf 10805715085) (lf 10805715085)) (lf 97318390292645) (lf 123709622509721) (lf 3195163)) (node (lf 18143619768329) (lf 11289668611578869858322) (lf 9445746397716005126304) (lf 1409031)) (node (lf 1319071) (lf 140750441808032) (lf 130857723322538) (lf 139648446742556))) (node (node (node (lf 110511187370117) (lf 15033172035) (lf 110511187370117) (lf 110511187370117)) (lf 88858040197222780681601030) (lf 1712335) (lf 2089087)) (node (lf 10403094675) (lf 7449485359) (lf 123709890863261) (lf 3309867)) (node (lf 972865490711134344) (lf 66524279136281) (lf 1892455) (lf 688135)) (node (lf 53328528777241) (lf 112163609419970) (lf 62129856929895) (lf 139649252048936)))) (node (node (node (node (lf 1335443) (lf 109963377180726) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 119310502125765) (lf 1974385)) (node (node (lf 112711552966797) (lf 1695828) (lf 112711552966797) (lf 112711552966797)) (lf 26940786647049) (lf 132506252353681) (lf 3227907)) (node (lf 1237015) (lf 11215908654132681310224) (lf 123710025195735) (lf 3244363)) (node (lf 1286173) (lf 12953510063) (lf 66527500755017) (lf 10201096216))) (node (node (node (lf 11074117765) (lf 12482936890) (lf 11074117765) (lf 11074117765)) (lf 3422904355) (lf 1679555) (lf 9445818464107210014928)) (node (node (lf 1433759) (lf 16107044948) (lf 1433759) (lf 1433759)) (lf 1342130966965370923) (lf 47834259308566) (lf 3244303)) (node (lf 118208171548823) (lf 132504104607913) (lf 123710025212121) (lf 3285391)) (node (lf 990878240020267148) (lf 1144019870683611294) (lf 131957033582792) (lf 105563585773596))) (node (node (node (lf 22541666164741) (lf 131954281152576) (lf 22541666164741) (lf 22541666164741)) (lf 11611185285) (lf 14832738501) (lf 1007675)) (node (node (lf 11879456905) (lf 139654083887216) (lf 11879456905) (lf 11879456905)) (lf 130303739125901) (lf 123159866687640) (lf 3178785)) (node (lf 252219172996694024) (lf 30239992635415) (lf 876643) (lf 12482723847)) (node (lf 1302679) (lf 680003) (lf 893035) (lf 105564391079976))) (node (node (node (lf 110512261177481) (lf 16107044931) (lf 110512261177481) (lf 110512261177481)) (lf 127004935774371) (lf 1712209) (lf 8523726942)) (node (lf 15944596496403) (lf 11879702695) (lf 123160135041180) (lf 3309873)) (node (lf 10404224882845128286226) (lf 66524279021593) (lf 468430992672604198) (lf 15033171975)) (node (lf 35736342700049) (lf 56630687899719) (lf 69826438324327) (lf 1409091)))) (node (node (node (node (lf 1089541) (lf 117659958689846) (lf 1089541) (lf 1089541)) (lf 123705863905425) (lf 119310502125705) (lf 62129722499121)) (node (node (lf 385041) (lf 15034081376) (lf 385041) (lf 385041)) (lf 3837174995301750325256) (lf 5704933395) (lf 3293443)) (node (lf 30238650343447) (lf 106114751783085) (lf 140202833862815) (lf 3178833)) (node (lf 270233571774595084) (lf 17114341535) (lf 7584161865) (lf 13892780056))) (node (node (node (lf 13221798021) (lf 131953878499386) (lf 13221798021) (lf 13221798021)) (lf 11476983971) (lf 1925327) (lf 9445818464106941382832)) (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 129204361732267) (lf 122609976533143) (lf 3178773)) (node (lf 118209782210711) (lf 8855301943827497320616) (lf 141302345474265) (lf 3187075)) (node (lf 2214846487) (lf 292766964886405152) (lf 7315742763) (lf 10469629980))) (node (node (node (lf 40134926016521) (lf 13423370312) (lf 40134926016521) (lf 40134926016521)) (lf 30239321546787) (lf 14832738445) (lf 8255266875)) (node (lf 14027202705) (lf 792728653582860428) (lf 6376087635) (lf 3326241)) (node (lf 119307817394327) (lf 30790016876566) (lf 7315677253) (lf 1597447)) (node (lf 18144022470681) (lf 1613893) (lf 893005) (lf 11274936360))) (node (node (node (lf 7379454313395251101828) (lf 17046683715) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 100617059360931) (lf 62128917192777) (lf 140754603065566)) (node (lf 46731190542357) (lf 16040452267) (lf 53332690034719) (lf 3244349)) (node (lf 87421711769747) (lf 549471593488007194) (lf 130857454854342) (lf 16107044871)) (node (lf 87045020344130017658339344) (lf 127008023060679) (lf 110620845065368920025317422) (lf 1695916))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107536496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954589) (lf 44535120453701) (lf 132507192090799)) (node (node (lf 95117487743109) (lf 117661166649416) (lf 95117487743109) (lf 95117487743109)) (lf 8486285992611741450374) (lf 101553901283135817486237712) (lf 141304291786976)) (node (lf 10268876947) (lf 35737416622121) (lf 52232909938719) (lf 3227973)) (node (lf 120409073885339) (lf 4094124061) (lf 130857387475110) (lf 17046757502))) (node (node (node (lf 4630683653) (lf 139650191573046) (lf 4630683653) (lf 4630683653)) (lf 8265006124671624741008) (lf 7969930299079227113608) (lf 132507192107241)) (node (node (lf 9961593105864873607174) (lf 983119) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044928033423917192) (lf 46734747664404) (lf 3227913)) (node (lf 84022336846697872777953286) (lf 106114751766697) (lf 9371950412022486253726) (lf 3211615)) (node (lf 121506572230805) (lf 17114292383) (lf 66528037642313) (lf 131951596797976))) (node (node (node (lf 319495) (lf 109964048269376) (lf 319495) (lf 319495)) (lf 1315073083908046852) (lf 5436448837) (lf 811091)) (node (node (lf 5436088337) (lf 131956428636256) (lf 5436088337) (lf 5436088337)) (lf 129205167022243) (lf 999917878962077846) (lf 3227927)) (node (lf 1253401) (lf 3691405331) (lf 9445746397716005191888) (lf 10470088732)) (node (lf 423355959239458838) (lf 292766964886405152) (lf 16040960235) (lf 126454307012636))) (node (node (node (lf 92918464454789) (lf 1597524) (lf 92918464454789) (lf 92918464454789)) (lf 30239724199971) (lf 647239) (lf 999484)) (node (lf 1812127763) (lf 1433647) (lf 14967070875) (lf 3227943)) (node (lf 7969714099905612644488) (lf 66524816023607) (lf 59380608024612) (lf 1695751)) (node (lf 53330676293663) (lf 5704884293) (lf 130307833036972) (lf 126455112319016)))) (node (node (node (node (lf 1597573) (lf 105565330604086) (lf 1597573) (lf 1597573)) (lf 88521223381137) (lf 468414498119122952) (lf 140203773485287)) (node (node (lf 95118293049477) (lf 13422755912) (lf 95118293049477) (lf 95118293049477)) (lf 22542605918217) (lf 132506252353737) (lf 3162371)) (node (lf 10268876933) (lf 62126769446953) (lf 105785658228184424664121374) (lf 3342663)) (node (lf 981871590655615122) (lf 12953542831) (lf 7047274569) (lf 100065759117336))) (node (node (node (lf 11074084997) (lf 109963645616186) (lf 11074084997) (lf 11074084997)) (lf 2886000675) (lf 8560262142083443753096) (lf 141303419347177)) (node (node (lf 1695889) (lf 14362001492) (lf 1695889) (lf 1695889)) (lf 32438747488291) (lf 52232641372183) (lf 3195149)) (node (lf 100615582834835) (lf 132504104607917) (lf 6510329888) (lf 3342687)) (node (lf 720662262378037388) (lf 1144019870952112302) (lf 132506789404841) (lf 11544002588))) (node (node (node (lf 1368199) (lf 117660629778496) (lf 1368199) (lf 1368199)) (lf 11611218085) (lf 14832771277) (lf 1040507)) (node (node (lf 11879456909) (lf 15436021862) (lf 11879456909) (lf 11879456909)) (lf 130304007577771) (lf 119311441666201) (lf 3244315)) (node (lf 18143619751945) (lf 1351829) (lf 9445746397715736690848) (lf 1409159)) (node (lf 10671579287) (lf 1597507) (lf 1941613) (lf 11544100904))) (node (node (node (lf 110512261111941) (lf 15033983072) (lf 110512261111941) (lf 110512261111941)) (lf 88859811120685952352403462) (lf 1695943) (lf 69827176546398)) (node (lf 10403111059) (lf 7449468971) (lf 123160135155916) (lf 3326251)) (node (lf 972865490711117960) (lf 35737953443865) (lf 61029808136231) (lf 1106004)) (node (lf 35736342732817) (lf 109964384813188) (lf 69826572574827) (lf 12215222326)))) (node (node (node (node (lf 1597587) (lf 12214460470) (lf 1597587) (lf 1597587)) (lf 123705863938193) (lf 128106595147973) (lf 62129856946257)) (node (node (lf 918820095555379332) (lf 14362001487) (lf 918820095555379332) (lf 918820095555379332)) (lf 3837174995301750325284) (lf 8265082710607389065360) (lf 3252619)) (node (lf 17044108140563) (lf 11216124826914795094032) (lf 140202833862875) (lf 3260747)) (node (lf 33537051025429) (lf 12953510047) (lf 66527500754985) (lf 13087473688))) (node (node (node (lf 13221601413) (lf 117660227125306) (lf 13221601413) (lf 13221601413)) (lf 3615787041520735256611) (lf 1794253) (lf 9445818464107210014896)) (node (node (lf 1695903) (lf 983124) (lf 1695903) (lf 1695903)) (lf 1342130966965346338) (lf 51682885550102) (lf 3260687)) (node (lf 118209782161559) (lf 132503030800529) (lf 123710025212113) (lf 3309935)) (node (lf 990879889489035404) (lf 1144016572148727966) (lf 128108541313192) (lf 10469531676))) (node (node (node (lf 40133852209157) (lf 12885884992) (lf 40133852209157) (lf 40133852209157)) (lf 774711505958748292) (lf 15906480325) (lf 8523833451)) (node (node (lf 14026940553) (lf 17046683768) (lf 14026940553) (lf 14026940553)) (lf 97318390243469) (lf 119311374549144) (lf 3244321)) (node (lf 252219172996677640) (lf 30790016974886) (lf 811043) (lf 12483354682)) (node (lf 14966579351) (lf 811075) (lf 925805) (lf 11274838056))) (node (node (node (lf 110512261243017) (lf 16107724912) (lf 110512261243017) (lf 110512261243017)) (lf 100617059377319) (lf 53331750395977) (lf 17249067247)) (node (lf 46730922074131) (lf 1450159) (lf 1826911) (lf 3326257)) (node (lf 10404368998033204142098) (lf 1531963) (lf 495452590436827174) (lf 15033491552)) (node (lf 53328528744465) (lf 98530627489893313900199942) (lf 69826438324271) (lf 1597612)))) (node (node (node (node (lf 1409359877) (lf 123157516910646) (lf 1409359877) (lf 1409359877)) (lf 123708011454617) (lf 128106595147913) (lf 508967238281003088)) (node (node (lf 385031) (lf 15435874383) (lf 385031) (lf 385031)) (lf 3837174995301750308872) (lf 6107619411) (lf 3326211)) (node (lf 47830836387863) (lf 132503030849709) (lf 140202699612375) (lf 3211601)) (node (lf 88521223397525) (lf 12550856879) (lf 7584161833) (lf 10201235480))) (node (node (node (lf 7231862348606289805445) (lf 12483231802) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 93469629776035) (lf 1794243) (lf 9445818463007429755056)) (node (node (lf 2214731785) (lf 131955757547606) (lf 2214731785) (lf 2214731785)) (lf 102815948431523) (lf 122060287959238) (lf 3195157)) (node (lf 6715326495144419672198) (lf 8855301943827497287824) (lf 141302345474257) (lf 3219847)) (node (lf 6375612447) (lf 35738154893360) (lf 7449960547) (lf 13892812828))) (node (node (node (lf 40134926082057) (lf 1695811) (lf 40134926082057) (lf 40134926082057)) (lf 56627600613411) (lf 15906480269) (lf 8255135803)) (node (lf 7674638256168252833928) (lf 1062946280693907620) (lf 6376087579) (lf 3178789)) (node (lf 119307280507017) (lf 12282290327) (lf 7315677221) (lf 1105987)) (node (lf 35736342749213) (lf 5167980613) (lf 132507057873069) (lf 13892911144))) (node (node (node (lf 7379454317793297612932) (lf 17047249022) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 127005338427555) (lf 53331750363153) (lf 141304358904033)) (node (lf 46730922074117) (lf 1433767) (lf 69825498701911) (lf 3277117)) (node (lf 102815008792731) (lf 12550758555) (lf 130857454854310) (lf 16107233392)) (node (lf 87046200935750735069642768) (lf 7896134315035445444742) (lf 110621361578709332567638062) (lf 1409108))))) (node (node (node (node (node (lf 1106053) (lf 1409144) (lf 1106053) (lf 1106053)) (lf 106113677910169) (lf 57729259986953) (lf 140203907735783)) (node (node (lf 95118293082253) (lf 123158724870216) (lf 95118293082253) (lf 95118293082253)) (lf 8486322024707362447494) (lf 132505178579145) (lf 141304291786944)) (node (lf 10537312403) (lf 62125695688745) (lf 69825364451359) (lf 3211591)) (node (lf 102815008776339) (lf 4362575901) (lf 1908841) (lf 85772107743256))) (node (node (node (lf 4630814725) (lf 105565599039546) (lf 4630814725) (lf 4630814725)) (lf 1335331) (lf 8560226109437932765320) (lf 141303419363565)) (node (node (lf 1187975) (lf 1695864) (lf 1187975) (lf 1187975)) (lf 1044931881915957384) (lf 5704810516) (lf 3293449)) (node (lf 84023517438318590189256710) (lf 97318390276241) (lf 1843297) (lf 3244383)) (node (lf 121506572230797) (lf 17114259631) (lf 66528037642281) (lf 10201530392))) (node (node (node (lf 581639) (lf 12885549120) (lf 581639) (lf 581639)) (lf 95119098552483) (lf 7315529805) (lf 811059)) (node (node (lf 5436219409) (lf 15033368672) (lf 5436219409) (lf 5436219409)) (lf 1053937981860438178) (lf 122060220711062) (lf 3277079)) (node (lf 18143619768341) (lf 3959840803) (lf 8302034753247350751392) (lf 11274616839)) (node (lf 10805829787) (lf 17248559281) (lf 15906726059) (lf 131951865233436))) (node (node (node (lf 110510650499205) (lf 14362001475) (lf 110510650499205) (lf 110510650499205)) (lf 56628540137507) (lf 778319) (lf 8188166204)) (node (lf 3025491222364862709779) (lf 3288719403) (lf 122060556427418) (lf 3195179)) (node (lf 972865490711134356) (lf 31339772715033) (lf 57181181870116) (lf 1105999)) (node (lf 18143888220177) (lf 5704818693) (lf 131957301805228) (lf 131952670539816)))) (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 106113677893785) (lf 468418346611163144) (lf 9372026984762365821102)) (node (node (lf 112710479093893) (lf 139651399532616) (lf 112710479093893) (lf 112710479093893)) (lf 26940786663433) (lf 123709085524113) (lf 3187075)) (node (lf 10537312389) (lf 62125695639569) (lf 105785658228184424395685918) (lf 3162443)) (node (lf 981886983952629915) (lf 12953542815) (lf 7047274537) (lf 102264782405656))) (node (node (node (lf 13221568645) (lf 12482895930) (lf 13221568645) (lf 13221568645)) (lf 3422871587) (lf 12175328519692063703106) (lf 141303419314385)) (node (node (lf 1302663) (lf 15033172052) (lf 1302663) (lf 1302663)) (lf 1342104577880973346) (lf 51682885648454) (lf 3162383)) (node (lf 118207768879251) (lf 132503030833297) (lf 53332622835744) (lf 3211631)) (node (lf 990879889489084564) (lf 1144019870952112286) (lf 128108608430249) (lf 100066027552796))) (node (node (node (lf 1630343) (lf 123158187999296) (lf 1630343) (lf 1630343)) (lf 95119098552453) (lf 15906513101) (lf 1007723)) (node (node (lf 14026940557) (lf 139653412798566) (lf 14026940557) (lf 14026940557)) (lf 95119232770189) (lf 123709622395033) (lf 3277083)) (node (lf 252219172996694036) (lf 1343636) (lf 9445746396616225063072) (lf 12214255623)) (node (lf 1302683) (lf 565315) (lf 7584194667) (lf 100066832859176))) (node (node (node (lf 92919001391241) (lf 15435874371) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196643) (lf 1827023) (lf 8523825262)) (node (lf 84672462880915) (lf 7449468967) (lf 123160135155868) (lf 3178801)) (node (lf 1269787) (lf 66524816023593) (lf 495453140528414790) (lf 14362001415)) (node (lf 53328528777233) (lf 112163408068740) (lf 69826572574823) (lf 12483657786)))) (node (node (node (node (lf 1597603) (lf 13893025846) (lf 1597603) (lf 1597603)) (lf 123708011454621) (lf 119311039013063) (lf 62129856946225)) (node (node (lf 918828891648401540) (lf 14362992726) (lf 918828891648401540) (lf 918828891648401540)) (lf 3837138962656239321096) (lf 5839167571) (lf 3260675)) (node (lf 30238247673875) (lf 11216124835161333678096) (lf 140202833862871) (lf 3293515)) (node (lf 33537319477269) (lf 17114341559) (lf 57731273269289) (lf 109961363914776))) (node (node (node (lf 11074183301) (lf 123157785346106) (lf 11074183301) (lf 11074183301)) (lf 11208532131) (lf 1925325) (lf 8892402629997261095088)) (node (node (lf 1695919) (lf 17046683732) (lf 1695919) (lf 1695919)) (lf 96218878664867) (lf 122610110881991) (lf 3293455)) (node (lf 100615985488019) (lf 132504104607889) (lf 141302345490653) (lf 3342703)) (node (lf 1302559) (lf 1581121) (lf 1925227) (lf 13087506460))) (node (node (node (lf 40134925950981) (lf 139650862661696) (lf 40134925950981) (lf 40134925950981)) (lf 1368103) (lf 13758931085) (lf 8523833435)) (node (lf 11879587985) (lf 130304007577765) (lf 123159866572952) (lf 3277089)) (node (lf 84122774184073) (lf 30790016974870) (lf 7181492323) (lf 12885426183)) (node (lf 1826975) (lf 1614019) (lf 7584194637) (lf 13087604776))) (node (node (node (lf 6198790635083801870468) (lf 983107) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005338443943) (lf 62128917192781) (lf 17249067231)) (node (lf 46731190509587) (lf 11745452199) (lf 53332690034775) (lf 3277107)) (node (lf 10404369013426501156891) (lf 549472143847866410) (lf 128108608413863) (lf 15435874311)) (node (lf 53330676293657) (lf 98531217785703672605851654) (lf 69826438291503) (lf 13423181896)))) (node (node (node (node (lf 2483101701) (lf 126456051843126) (lf 2483101701) (lf 2483101701)) (lf 123708011454609) (lf 119311039013001) (lf 508967238281003056)) (node (node (lf 385055) (lf 15436734566) (lf 385055) (lf 385055)) (lf 792726454291169416) (lf 46734814781461) (lf 3350935)) (node (lf 47832447000599) (lf 106114751783081) (lf 122610245099679) (lf 3244369)) (node (lf 88521223397517) (lf 12550856863) (lf 8121032777) (lf 117657945423896))) (node (node (node (lf 1105927) (lf 139650460008506) (lf 1105927) (lf 1105927)) (lf 1351717) (lf 1925315) (lf 1007715)) (node (node (lf 3288473609) (lf 14362280022) (lf 3288473609) (lf 3288473609)) (lf 129204227498147) (lf 999917878962077846) (lf 3227925)) (node (lf 7895918115861830975622) (lf 8855301943827363070096) (lf 141302345474209) (lf 10200743943)) (node (lf 2080595991) (lf 35738154893344) (lf 7449960491) (lf 10469670940))) (node (node (node (lf 79791760533807327459983364) (lf 1597519) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 30239724216359) (lf 8707854109071898083468) (lf 8255283261)) (node (lf 1204243) (lf 1062946280693907596) (lf 549490837693284378) (lf 3227941)) (node (lf 88520954912905) (lf 12282282134) (lf 7315726405) (lf 1597575)) (node (lf 53328528793629) (lf 5704851525) (lf 132507057627309) (lf 11274977320))) (node (node (node (lf 1155085) (lf 13422420040) (lf 1155085) (lf 1155085)) (lf 127005875298467) (lf 62127843385361) (lf 141304358904001)) (node (lf 46731190509573) (lf 16040452263) (lf 53332690001951) (lf 3309885)) (node (lf 120407194837147) (lf 12550750362) (lf 1071984270166769830) (lf 983047)) (node (lf 87046201075363972919820304) (lf 8486430125394151096454) (lf 110621361574202983892762670) (lf 14362706006))))) (node (node (node (node (node (lf 1204357) (lf 17047060606) (lf 1204357) (lf 1204357)) (lf 123705863954585) (lf 44535120437257) (lf 132507192058031)) (node (node (lf 112710479126669) (lf 126457259802696) (lf 112710479126669) (lf 112710479126669)) (lf 8486322024707295297670) (lf 132506252353741) (lf 141304291655872)) (node (lf 86321931657349) (lf 62126769446959) (lf 69825364418591) (lf 3227975)) (node (lf 120409073901723) (lf 1423172670715281436) (lf 7584161895) (lf 92369177608216))) (node (node (node (lf 9463472261) (lf 12482797626) (lf 9463472261) (lf 9463472261)) (lf 2617548835) (lf 8560262138234951729288) (lf 132507192107217)) (node (node (lf 1302673) (lf 17046683727) (lf 1302673) (lf 1302673)) (lf 1044931881915941000) (lf 1761367) (lf 3326217)) (node (lf 84023517546408279781031942) (lf 132503030833321) (lf 53332689952801) (lf 3277151)) (node (lf 88521223348365) (lf 17114259615) (lf 66527500509225) (lf 139648178307096))) (node (node (node (lf 1122439) (lf 13893107776) (lf 1122439) (lf 1122439)) (lf 11342749859) (lf 7315497029) (lf 679987)) (node (node (lf 9731940489) (lf 139653010145376) (lf 9731940489) (lf 9731940489)) (lf 1053944579064422562) (lf 123709622509769) (lf 3326231)) (node (lf 13745439023113) (lf 3959840787) (lf 9445746397716005191840) (lf 11275395112)) (node (lf 10805829783) (lf 17248559265) (lf 16040943787) (lf 10469965852))) (node (node (node (lf 92919001325701) (lf 14362894422) (lf 92919001325701) (lf 92919001325701)) (lf 56628540203047) (lf 909391) (lf 884796)) (node (lf 10134659219) (lf 3288719399) (lf 123709890977949) (lf 3260715)) (node (lf 972861642219094152) (lf 66524279136297) (lf 59380607778852) (lf 1695879)) (node (lf 35736342732825) (lf 97926090784102505085681668) (lf 1957999) (lf 11275272232)))) (node (node (node (node (lf 1335431) (lf 13087719478) (lf 1335431) (lf 1335431)) (lf 123705863938201) (lf 468418346611146760) (lf 9372022478413690945710)) (node (node (lf 112711552835717) (lf 688207) (lf 112711552835717) (lf 112711552835717)) (lf 57728185999399) (lf 132505178546321) (lf 3195139)) (node (lf 702645114753925252) (lf 62126769446929) (lf 105785658223678075989245982) (lf 3195211)) (node (lf 981886983952621714) (lf 17114341563) (lf 66528037642343) (lf 105563317338136))) (node (node (node (lf 10000375941) (lf 13893058618) (lf 10000375941) (lf 10000375941)) (lf 6644097059) (lf 1695949) (lf 141303419314353)) (node (node (lf 1433735) (lf 15435874388) (lf 1433735) (lf 1433735)) (lf 1342130966160039970) (lf 51682885648406) (lf 3211535)) (node (lf 100615985504407) (lf 106114751733905) (lf 6510215200) (lf 3244399)) (node (lf 990879889489084556) (lf 1144019870952046750) (lf 132506789159081) (lf 102265050841116))) (node (node (node (lf 1122313) (lf 126456722931776) (lf 1122313) (lf 1122313)) (lf 11342749829) (lf 14027432077) (lf 1007707)) (node (node (lf 10805715081) (lf 16107110512) (lf 10805715081) (lf 10805715081)) (lf 130303739125925) (lf 123159866687688) (lf 3326235)) (node (lf 252215324504653832) (lf 1499191) (lf 843875) (lf 12214919222)) (node (lf 14966579355) (lf 581699) (lf 7584194667) (lf 102265856147496))) (node (node (node (lf 110511187435657) (lf 15436636262) (lf 110511187435657) (lf 110511187435657)) (lf 100616656707747) (lf 1958095) (lf 8523825246)) (node (lf 1220629) (lf 495422350444281894) (lf 121510666272924) (lf 3211569)) (node (lf 50031738724379) (lf 66524816023577) (lf 495453140528414758) (lf 14362402902)) (node (lf 53330676293661) (lf 1630279) (lf 69826572574767) (lf 12886310976)))) (node (node (node (node (lf 873787397950718084) (lf 12214501430) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677861009) (lf 128107668906183) (lf 62129856716849)) (node (node (lf 139271) (lf 15033172047) (lf 139271) (lf 139271)) (lf 3837174991453258285064) (lf 6107603027) (lf 3285391)) (node (lf 47830433718291) (lf 97318524526761) (lf 123710025162911) (lf 3342667)) (node (lf 144131132739452940) (lf 17114341551) (lf 8121098345) (lf 10201194520))) (node (node (node (lf 13221666949) (lf 126456320278586) (lf 13221666949) (lf 13221666949)) (lf 11476967587) (lf 1794255) (lf 9445818464107209818288)) (node (node (lf 927837191354318982) (lf 123159664394326) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082665643) (lf 119311441649815) (lf 3326223)) (node (lf 118209782145171) (lf 7084346957107568115856) (lf 123710025212065) (lf 3252619)) (node (lf 2214846491) (lf 35738221944865) (lf 7449976939) (lf 109961632350236))) (node (node (node (lf 22541666230281) (lf 13422362691) (lf 22541666230281) (lf 22541666230281)) (lf 25841275035683) (lf 15906611405) (lf 8523833403)) (node (lf 14027071633) (lf 130303739076749) (lf 1794139) (lf 3293473)) (node (lf 119307280507029) (lf 252231819058266134) (lf 6913024035) (lf 12886007872)) (node (lf 1318945) (lf 1630403) (lf 7584194637) (lf 109962437656616))) (node (node (node (lf 7379382255801213173892) (lf 1597560) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005875314855) (lf 53331750395921) (lf 17114718431)) (node (lf 15944596496389) (lf 1433771) (lf 69825498701915) (lf 3195197)) (node (lf 10404369013426501148690) (lf 549472143847866394) (lf 131407143297191) (lf 15436144742)) (node (lf 53330676293649) (lf 98531217821735768159698950) (lf 110621361578709332567834702) (lf 1409103)))) (node (node (node (node (lf 4630585349) (lf 131953610063926) (lf 4630585349) (lf 4630585349)) (lf 7084274890716363292816) (lf 128107668906121) (lf 508967238012370992)) (node (node (lf 647199) (lf 16107044943) (lf 647199) (lf 647199)) (lf 1044931881915957412) (lf 5704925252) (lf 3178761)) (node (lf 47832446984211) (lf 132503030849705) (lf 140202699612319) (lf 3293521)) (node (lf 121506840682651) (lf 17114292407) (lf 8121032745) (lf 123155503644696))) (node (node (node (lf 73735) (lf 12885450816) (lf 73735) (lf 73735)) (lf 2751766563) (lf 1925339) (lf 1007699)) (node (node (lf 5435957257) (lf 139652339056726) (lf 5435957257) (lf 5435957257)) (lf 129205167038635) (lf 122060287959190) (lf 3277077)) (node (lf 7896026205551489900678) (lf 3959873587) (lf 141302345441489) (lf 10201653272)) (node (lf 6375596059) (lf 35738154827808) (lf 7181459499) (lf 117658213859356))) (node (node (node (lf 79791760605864921497911300) (lf 1695939) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 56628003282983) (lf 1695823) (lf 999532)) (node (lf 1543675923) (lf 1062944631225090188) (lf 14967087323) (lf 3309861)) (node (lf 119307280490633) (lf 35737953558569) (lf 7315431461) (lf 13422362631)) (node (lf 35736342749209) (lf 46734143692805) (lf 131957302051020) (lf 117659019165736))) (node (node (node (lf 1207006482650996740) (lf 13893173320) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 127005875364007) (lf 62128917192721) (lf 141304358772929)) (node (lf 10182728842672787832836) (lf 1958063) (lf 69825498701855) (lf 3326269)) (node (lf 102814874558611) (lf 35738222026781) (lf 127558852591782) (lf 1106040)) (node (lf 88521357631641) (lf 8486466157489704943750) (lf 132507192090855) (lf 15033794656))))))
set_option maxRecDepth 524288 in
private def p2295020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4c386c09547192c50d866d06a60d544d284fb0b6e097409285f90d8e1c0439a468f8d1e000a550c06305392a7e2e582da953b03bc0d64a9b87ba102a54cc0bf05352a5e15e82da952b179c2b7493f81aa24fa549c4cd02c92a46279866e951f0cb418d80b69213180c2e446cb80de2422348c2bd04750eb60b980030d221b2a1d5c3ad01620eaa387c42d0bf21c3c39d872c951b1334245854495170dec16c4a8988ae116416e4a87826612f2517c82f145d2a16039816a8a7718cc29d86349507192c32f4a818896115c31b4a7f810a240a53ec5070a02248a53dca55093d29e633e86050c651b4636880a294ef1dbc27984bc94eb028c0fc86d18d5a1ce43684a738152029c1d94a718c861282261c3f9098529be08881648d671cc435944ab895615c2536c5cb0cbd29ae1958211121129a622b84ea94cf10bc21b84ea94cb20d441e84fb10652426247890894c702140d54a618bba18da488ca1b0f06251441e43ed87aa0fb2414c82912221eba52fc5a90c0a18e252ec19109dd296e30085db0c6d29661fc84ba94af07440764a558c8612742b24a53825a12fa528c12b02c1293e258811102c129362f3866c9497074405b4a4989be12ea523c45108961082522c7d512221ea2521ca430b4e16443f14a438fae164c443431d865e0c72520c3a5074e02da51fc13302d128f603680da947711bc23486389473198c51bc63f093d28d624a84b0946710fc27544f188f21882276c4f1086613b2518c64b0cc528be3a980b6945b0444515c4f3097d28a62e382c4944f091415d82d8944b0aec11d4a2384ea181c2bd4a218666287e03882a4943b18142d4857a8937126c27a84ac9437192c337468b8e721a2c00147038e6e1c0a50cc11d029d285e03982a4942b04442584a13822a053a351c7370d45284642885d310a621242cb84950cbe128431e8a0f81de158c506c23d0699282e30285788e2f1c5c2164a0988f6103249ec35d05f624f2503c651140b0e043314a03897e10642624a0187220e4c05b49e38b96278a4ffc3dd094527f603984268aab15542ab88f493f718fc25049f98232045447d49f7870223ca4fac25506b927261ee89c893e7191c25049f189e613124f7c25b0ae127b612a829893d709bc49049e9823a0d524f3c3f10ae10c661948319016d279618888ef91de028a4f1c2e1100d1abe35780a293c3153c2b649df839e063a4eec0a30e321ce435649db890a18ea4ecc1ef0785275e24a84a093ab03e44dd49d388f214ba4e8c25507de15fa4e7c13706b91c46388842c939b079c1de49cb892a127a4e4c54f0ac1271e09984c0938b0f742cc8566938707d40a649ad81d626b24e0c5650c86128a4dfc3dd127126f61ee84a4937707a44dcc05b02a526de10681b28e2716bc31d4697885a1a5c38949b58a9e26ce12a85709363024417049af85ea08e416349ad8396063a4d5c05b029d26a615f82de921f081c48749a782660d724d2c26106a5268e020804306ad26862b1863d0cc1267e2c68261052526761308595052d266e07484e1031526662e98660932f04c425f499583aa02da4c9c5ff0af126460eb83bc863f0c7c05b498f8c0a26361fc857886430cd419080b69317123c05b470d826612fa346c68d0e1a10b24c4c54f0ac5261e39d868e930b0ffc2d683fa817702f405d83c08b7716dc2dd85609307073c271852093031254257497f881602fc204497d8a9e15ba4bdc6410cdd25e6042897292ef0834107884c82c713340b149758c82198a4b9c39b073a02da4b8c3f9098909b6136823a92df1c3c21645bf8b7e0de24b6c3a1074602da4b5c245053925a615d837c82c7083c0b14945871625124b3c4fb0cdd07160e2895786fa07244ab4965862e02da4b1c26d058208ea4b0c397073202da4afc2a5046a0a9a4aec2bb05b5256e18f82a492b31334107816892af0bdc05b495584960c9c153495384ee0a8a384c7310e1125463288662929f09bc1ae494d8a9e16242b2494b87aa0f5c213494987920e54341494785b20b6c22d8092928b0e3405b49438646250612582a6927f0bcc49ec1c9016d24ee234846b08510c7618e80b6889310a4213844907d924e624a84a2926f0fe42bf49358d821b2639d86c892670c8c125829c926324c4191832710a124c63f7833110051b9639d86e490c7218c00b492f891610a2496c76b112202da473c8590ec2239a495c8290ea6005a373c7310dcd24a6266821b02d1249e26588bc924b0cc431c4923814610b4357873b0e1d24861ae81d10279247e08880ec923b07bc295491b86d60f0248cc1cb01d604ea48bc4fb0a55245613b857e922713940e683a8922313a42738440921f086405b490d8146017c35687390d3d242e04282e08d6f1c2c34ec0a30d3a1ada484c08501b5241e11c8286920b013c06d490385c20b7411b82c6920307d41de48ff8922152247ec1ef077923ee00180a30d1e1cec357469380061a46349869091f304441aa48f787c623d6001842d0d221cdc38848f38ca21982478c491066618e2477c6ad0e721bb2476c24b0b6523ae1bd82dc91d3084c10180b691cf091c127801691cb16ac13b82a491c720ac41888e187ba127a21ec43d002d237e322835291bb047425848db824213f4257864706a9236627a852a91af165c2c488c891ab1d3c3ab83630efd) (ReplayFast.packedGroup 6 0x128a4eec61d0c420bb44ee848090cf224443341e580ae07940a94b85914200540058013002d2e0e24585489703131c4254b7f810a25825bec23f0ac52dee082810d12552de602b81f102a52dde0fc852e96eb0dfc47e4b73849226c400a4b718526007414c4b6f820a04343c94b6d8536052c1e04b6b80b60a5a59ccb39067e20325b4c5570ae12d9e020803f02a12d9627c852a96c7120c297461f88c2119c30f4b61888612925afc30b078116fe2df864896bb1c5c34d8877868a21da5adc46108ca14b25acc44709492d5e23a852896ab1b84391826b0cae27a43378b53964214225a8c3d1079a128a5a7c30307752d3639185089697195c59f8b4102992d2618481f107812d1e0ef8b45838205325a1c49709ee13724c3c987024d2d0632b81c10cdd2cfe0dd866e967b1b440fe4b3b88ce11943354b3987a20f4c3244b33868a2cca59bc657166b13fc3374b33847e154c598ca550c912cbe32b85ef0cd92cb62e6856707c61aea593c7db164d2cae2f3857a965309441a64b27801600540098730964b0e4c1904b238a5a185c33845cd8b9a15442b14b21892e128258fc5eb0b9a187258ec0b1014e0cea58dc08500e9219e00588668d531a343544b1987920e4c18c4ae5908e2b9258bc58311392c5624a8b069597002c5654b13808200fc0a74b1187de179c2bc4b0f89061a3438c413d86ba0744073813c961b0f742074b0b83ea079c3e04b09902a005400580130fa92c1e07c84a0960b0bec1414b038cae259a580c0110012043a57fc65715f52bf61ee856495f717b43364af98d321bd41fa4af784c2163457ac54f0ae12bce2d083dd13812b360058acc958b002c5624af181461acc37486cd055e05cc1bc4aef89ee13fc4914aed80ae07cc0a94aeb86ca054c0a6805713552ba6028829681cb126408a80e495a3002c5684ae789321282572c0150026002c3da4ae3821a04143f94ae1954a20ca54ec16d15392b7e05187330bf12b7623a892295b7168454d4ad987de12f256bc5bd15ab000c37482ae95a706cc0d78105031d2b4600980150e5124d60718173126a0492567c33f06ca2ab45618352959b0054009892a95970054009873890cf00544334ac98cda179c2c14ac384ba2b0a563c4f30a552b1600a80130fe52b0e12c89aa95830f7c25246b788c61adc1fb4abf86be0d843c34abd867e2aee12e83528397167c3f04141839603ac0a04ab9810a0b6255bc869112e1dc447d4ab5860e173c491472b8d3a1caa305c60b0b912ace2ef82e09563123406d4aaf86f60f1416e49f98a8e15142458684930b01bc24780da92df0b44167803a920f018c06d487b8652251243bc5530c9121ce2e987e490df13841be486b91220aec15f800b10cf004c3ac4863871e22a442fc4fb1435217615b82bb0e2a02da42cc6930bb21c420e2c0ad0389005e3bd8016901f1dcc40747938e7e1e4a3f9c77f0fe51f563a787d48f6b1d5c3da47598ed6218a3a1c76f0eb11cee3bb873a8e731d0c39c47378f061cda398c7470e611ca63a587288e3f1d8438f484188d62612220c76708811c1e3b287068e0300f438043d7809a0f5a1e5c75b07951d76025890687ff11ac1ff43fb88d60fea1fec46b07f91c563b3871487ef118c1fb43f588c60fd21f9c46307e50fde1e783f687eb0f3c1fa43f3879e0fca220c75d0881005600a84408017002c22040138026110200bc873002d203e43580168f271e4c00b47f390ee005a3eac80f002d1ed642080168eb3219c00b473b90de005a39cc7b5002d1cde43d80168e631f5400b47298fe6005a38fc859002d1c5642f80168e0f217400b47018eb2005a21dc43b002d0f5e1eb801687970f2c00b44318862005a1eac3d5002d1a6e380869a8dff1c0437f46f38e021bca375c7010dd51b6638086d88d9f1c0436746c78e021b1a353c7010d4d10b6394842c81471ca405140038e52000a36bc7290dad1bde394871e8d4b1ca435246958e621a52371c7370dc51b7639b86dc8d871cdc36146bd8e6e1af237ac7370e0d1aee39d896e8d1f1cec34746b58e761bda358c73b0d751aae39d86aa8d5b1ce4356442d8e2a10b21a4c6f50691028e35a80a28d5b1ab405146998d62028a001c69900051a5634a80028d371a6c00149ab808227e2387c4670e1d15561e9855492970dc44d541c581660712224c94b0891243601f890c944316bc5104a458fb62912414c82f105126262c48988930b0f5c4c24aad867e0d52135c04304d509a602182688247010409145fb88ce17ea241c461090517e623385f88bfb119c2fe45f788ce17da287c4650a1d142623285088a17119428543e7879a0f9a02fc03f00bd017601f805c87ef01141fb43f5808a0fd21f9c04507e5120623084808a1b119428641278082049a092c0410249288e2d58a2280f3011c03c4075808e01d203bc04700ed124e2348492827b012409e41418092050209dc049027504fe024813e920f0bd4483428580960a12141c04b05050a060258280850f012c143452188da14821f4c3d507d10fae1ea83ea8c1b11bc306452388da148a1ffc3d707fd0fee1eb83fa8c1f11bc30743fd87ae0ff203dc04700f528a617c8a289337068c4cd498388da260a48cc04912312aae2f6897c9553131444a4aa793f6198a552c495023a12ba4fec3f913f91ace35980a2930f)) (q (ReplayFast.packedGroup 6 0x174c3318381070621443d887ef0ba2176420684d7092e127c25083dd01de210c0d981ad012205b457284dd09e62e0c42684f710aa2e2e3008678881b1d54422837117521c445f8840d17162cb25edc0c117b52cb602b84a502a6157c379c0c1053510361b88ba9108a1c5c37987110fde1d544918315172a10340798b2c881b2144422837117522d2c42a8bc9081a21325f8cba917e203cc07d869317330d1411f855317312fc65d484a1094a2fa432386430932157c3498b9984ae0aac1194b89820a04343834ad38e22154c3494a5b8e821ecc491440d8eae211c206890908e2122c5cc88429213152452d831b172d103648485490a8e11c424584d31086016c4a5840d02220fbc26249098a261464572809115a516e62dc878d106224245f88b89107219f4518883c9713174c5c44bf197120ed41b885d310721a0433e8835107a197441688270ba2176454e80f913aa07a40f28b21161e14ba54ec82d104e1ebc1c386fb0d2e2c8454e8b42963f19f4541883c855b154458f85eb060a0ab42e0490997e216e4412878d106224241b88bc5105a209c2e985d10bb220e45188663147220f4327867b0d7620d438d81f50b7d24265f885cb0b7220943c6883106e20e143d787ed0ba617442ec883917e603bc0d981ad010a0d34166824917da2fbc0bc8909145d2fd638886f51246141c1f94bf38fda20b4413875116f212842528be90c8e190c24b84990abe1c5c375869b044a2dec5f781b3035a05e40428a2f05c62e7c15881df0466054c14683c097e316e4418878d171320b4413875116fa197c31e863f0c9a193c2b084a100460f8c5c4411383be044a5f7cb7b1256022c0d94be78b522f9a5f6c82f16f606cc0d6808b012224ac0c08acc97cf09f42bd4b5d8cbe18fc326864f093e1284011844301e62d72145c28b06b116e62dc879b17c219443318be706ce1e2c3cc873f07061e243c28bd316de09245da85cb0ba61e8c1958b8097d71a6c5f4c3e5048227025f3c7990f2e1cf439f865117661e8c340867d0f3e1e9c59b8a310cbe0e0c5ea87890f0a17445f280ef03662efc3c5833f155a2a8e06f8aa297cb1e243cc87970e7a1e4439f84a513ae128422384990e2e0f94363869b024a08945568b6f17a61e2a5f1c33f06f12f86503878e97b7049c0a8476b857217222dcc3710ca22ecc2dc88b116aa1a0433e88ad116a2ed4331876b1122218432883830ff61ef433685b70cde13dc5ed809900ae2bb40f980ef0a5e06cc23b80c5177e1c3c14c8261102d2f6e45887fb065616dc3de85cb111e21843b48bdb0bb22bba5efc33f13492f6e447876b1122218417682e916e20a4c567823d102e2e065df82e096ab1944502884893f3174433045b98ca227e43318bb50ca20e0c5c08b5517b603ec07980ef175219442ec8bd10d0222643b888970ee61f043ff81b3035a2ccc5df816d0006206c374833f159e02642dc4bd1913e2f425edc651176a0e0c5c08b5501f603cc1b88bab17b52f76378831497b703bc5d48383076a19442ec8bd10cfa2ccc5e58bd517b31c5c379869b007e010c04b809b17af0c5414c4bd589ee286a5e5cba90f021e0c45487c9100e1a4c0d98711177e125c411849f067e2f2a5e9cbbf03652f460778ba90ef622843bc87c5100606cc5df881f067e2ccc3498711179b125c24f8bcb8ab219225aac37117522c4c25084a50c8e125c24c844716aa2eac57687170d9e2f241f28b370d36248c0b982ab06f12e062e88bb496bb1c445be869296ab0ed41b88b1316a22d74340867f113e234435d8b550e212d761b88b5116260ed444b88c30d761c4433e8b55118d27e63288a0713f2198a5aacb4b16a927e63aa883f108a214432883830fde1ec45da85d10bb22f2c426867b10aa2d7407780f301f62ccc0d6869b02da1c5c24b849f09ba0f74279850110862e044fc4b5d86e21284252849709320f9438b8b5d0d36015c5c880c102a52f2e2e58757108e1d5441f884510a20dc429286870cd22f2407780f301f606cc0d68085011602445e580b705c62f3402b81f30a5e03145c8829b0d36157c38b8bcf892e127a5e6cbc901f603cc1b8865903c214ac29781c109f2054435d805b0e36120a5e5c17d02f22b943da8601057a17225e4c3711642275c57689bd0d761c6c39184830a5e14a40f0850e96ab2d7404c805702a603045c88299172a1a4c1a384990c92153c5aa4b5d8d761c8c38b86d906e22d2c0fe814d02a619bc0288509092a045c5ae4bc78f0221e44914bc586122f0e0f883c297832a0c45a4bbf810a28025dec1e1023205425ddc25d05312ee63e08105021a203a5dbc05b08192ed6328865e976719445d8c5d30cbd2ebe2eb865e975b06dc1bc4bab88c211942944ba987a20f3424f4ba793461d325d2c46108ce186a5bec55316f92e8e1c08ba18ca226625cfcb1316a2248a5cec7f70e921fc449145e98bd215b2592cb2507912b0e1a98ac306a92e6e1f985709733016c5864b978a32144c05b808515a52e56028824105352e4e045803a97230a6c11382988b7f0f8c1ee8b628b730de415785b90aa216fc24e85608cb707a40a646598d3a1a643498553047e2ccc2b286590cb60f8c38b4b8f812211725c6c2af06f12e2e07980fb165b2ccc34945d58b9a2cb42ea86ba971303cc47a411381e6044c0a64b8781e6) (ReplayFast.packedGroup 6 0x92c1c287af0b0a20ec14f834d16f609c42c488368ea7316c2c2883b0b12167c41b87cf066220bc3a98c6518ba20d458f848f12c220f442f898d10652c7e19886390c6a172c58f4c658bce181441e8c638c9619b2630c5cb1505317e0d681ab08b2025262ec681091618e262dc83b0b3a20aa4c5ca5f18aa262a62cc0bd017e188262bc5150cf619e262ac60503aa19e2629c17d09c931464d282610c8a15ba627c3270c65313634b87270a1d2ad618785d7156923ee12e825911f530561b28c14989707d42954c498c8e12c2623c5d1047e23d2622c3f11469310e2e98560988303cc07d868e987f2fac1ab4c3d8886248a61dc64f0cc530e618481f7078530de27e84f5124530d61088a009863309c2b045cf8b9e30c2619c307156a248c618c64d0cc130be2f785eb124530b616c85c5058d30ae0f4852a9853054c0a880f3024d048e06f81229557161c5554c278c7a197a612c6410cbd074e26084bb03a6039c09d46178c2e2b74329866c983b194c60e4c23892a12b2610c97b06a5307e18383c0983b19544914c1b809e0c0414e4add88fe2b7260cc11d13d2191c2574c1785f60ea260ac6471585246e0fa891a98270844608c32f0791303e2228922981b093c21e4c0b8ca22022604c1e30779301e24a84990ae23016347870507e51216242845c980314e4276431f86660c7a5fec3d908452fe61f98bf38dea1c425f8c48b085503de02880f702a52fbe320866c97db1c4428186988237046c08b88fa97d70d041a1868e97cb04741ac4a61865a12245304be18cbe19343278716979b174c5d883dd0c7a1582588c261053119ae2568b110cd529fe17f832b12c2180453f4bc985fa0a025cbc3dd0b422e0e2b08b7f8c86127a0bac7c3021a05d25a0c7ad021a1f52596c36506d6202a58cc1f30a5d2a7624a84fb094212bc0a2852a813f167c04f4909918e223445f848b098e15322dfc88507f222da0bac7c3020a1cea089c1f50a5e127c2218482813f027c3c681750b7e044a476c0f9154d16fe3f68831105e1d4c331863f0c9620f425080ef01f22cb43d745b98652242a089c09f0fda027c3a888310f1a0dc42dc863f11da12840ba8a39004620b4413864f0c9a111c38b80f30d36089407780f90f5e06b40d9868d0e32192c41e8825178a02145f781790ba628bc41c82e30226248c41a81df0b7d23b60ba86668b73198c0bac09f0f1a20c42dc817511da18fc32584a1107a03bc07c87af03661fb43d7882f0ea62dfa476c7ed0f1a0dc4418882d104e20bc3a98b19101223b43d780f903ca12843238be9158523b6418878d076a20bc3a98bb1107220b44138191070e1bec32f85d10bb21a5c4768497106a238c6008b8317b620f2476c3b5032220b4413882f0ea62a745e4883d01de2cb2367c085036505d604f878d106220b4413875102ea18fc326864f0cba128424f80f301f62df447b4175813e2d0441c88250fda0e143d7878d06e220c441787530b722f3441a865f0ba217642e58bf301de06cc0d6808516ba2fb45f78179145e2a3c15c860305b618dc11e848b14aa238a089c6cf013e1ebc412878d06e220c441387510b722e5c40488ed04920d340778113044a2faa089c343022605d407248ed905e1d4c5bd8bed03660d342ed89090c020b4c166848b0c66182c4764bdb89e6286a570c4f30a2a2b825cbc82f0ea62e5c47f8a40972f20bc3a983a5172d2f3641287ed070a1ebc3c68371105e1d4c0fa852f0cbe11c422285cb0ba22fcc07781b3035a02145ae8bed17de05e45178a8f0c0618da5aec24906992d0604f88250f1a20c441688270ea20c2c2e98b5d0c412a8e1e4832912c1027e2dc809f17c2194433187990f2e1cf43cd873f0ca20e0c3c4878516321e2c1b3833f157a2ecc3d18355134a2ed42e88aa30f3e30043d3866f0cda2d0427985f91706151c39787350f2a134c37a869d094e0fdc1ee897e95471e6439f878916321e2c1b3833f06aa19445e88bcd15452f460dc81c10a552a8e3cc873f0f122c643c58367067e0d5455e87970e7a2f443d38aa317c92f463cc87970e7a1e4439f896101722ade2ec8922836f06dc1de409f8b72027c55b8bb317a12f4e372872d0bf12f4645887fb173b0cac1e44ab7813e2d52206c10d020a1d6204fc5b9081a2ed42e9809e868f0d1c32cc4990c91027e4a58651013e03bc32c8b3b08be1d943dc87f7165a229a32cc3711296027c3288bb501de03ec2ec80f30ba22f445998bd3076a2f6424b8b9d093e15642af83dd0c922ff419f866d143613cc28085051796196404b80570d1e0a6c3608bda8cb3196455b8b830ebd2f2e17682e905252e762ec85d10ca2125c5ea849f17f22f2c2ac8649067e1eb43f5874f102a2cb65bf81b292971944050c3830cc5027e5da85d90ba20dc432884a1094a2cb4321849707ba252c2318467013e02845d58b3b0ada2e724a5c3710942125c5968b5116261c445f88b9f16962f244a541b7836e0dda601c2e90e1d30061cb8961172e23fa5cecb9f173a225c44f88a710fa226c195848b14bd2fee2a8856092970dc44a58bfb17ff0cfc08c835492970dc44a581b913712ff6324833f17f72fe440f87ad0fd6208c40d874f102a20441cb8b9717052fe61ca83c9100e0cac4684bd390b61d6c3f887b317a62ce25fbc6430ae1103632885b9176a))) (q (q (ReplayFast.packedGroup 6 0x1645044cff835a06c40648094946710d45194cf9830625a2573c0fb17d11b860798ae684d71a3c370826a9853174c507cc27141e32024cac0ef141908063a78815132a2c7c108894505ee08044104a99856a0b62100c995041a1d3c40a820106421e2c54c83710f9a1fac1258cf8953326543a78815163e080419082151036202461488230cae0b8c0eb87eb153233e61a681a705b12a663a6880d047a092c3e6859f0cbe14ac29785d10bb22bbc53fc0c51531113631c844d0c6526564ca87eb065629fc3a78815128a02140d788eb030617742ed8b08932b1fac1958a7f0e9e20544ca8cf9185229cc0e68d0d016e068467f82f705b126563f58a7f06561d3c40a81af035a00bc0488085020a33fc3ea8a971612322c4ca84e49a1b1d3c40a81b3035a0d34048808b039a0b3412482d7016e1f5417f81810b922c22683c2c306f934062ce8cfb87ba31fa5a1c191020a2d0253fc74f102a33ec53f84e9042a2d0c190832b066a3402605c17b03552d0e53f82150d020f2253fc74f1686208c33e8d07071e302c686865f0b9629fc3f54d0d950213ac26f86789a0f0cac3f54c298cfa32e4681820106412d0e6868b431a261f325a1cd0719f630a468686691042206c40b864b03220ed4409880d05120dc43c5820d168628c432f85d10bb21c5c3f586ff04920e1c3ea837314e6259c50d881909e604b40b08a0300f130a6686881b102e1d3c40a88130e9a203454185d10bb2344c3e68d1103ae083458f852f0a561e2c17184f709fe13ec5778711017e1b0c6144d1384961faa688c813101a3434410881b102e2a0c2e885d919f62d0c3888d07047a192c308874d143619b42cf87eb1796092438787d5129a153c06e83e507ba1a4c687cbf913dd2d0e26b8b4309d605b422c81aa9a1b33ec1a64d0b83e6342602b81509a0f33ec1a682510fd5341605187329a070f2419a89609a0307341a681ab0062025267ec2b905b933ee3f58cfd19f6302c5364cff820a09243ea4cfb821a0cac0d482dd05c208dc67d4cfd821a0cac0d48cff19fa0b7267fc4570bb62c244378cfd857633ee08287d499f3002400381910fd609445a0834c94970fa401d40d1808e0f2417980d1149533de06f812699eb1acc362812699e717643334cf1997e08ec17b83ae8da31b440fd4cef92f62692676c24514492676130805b134a0d644ce829906820904184830313552cae12a8b2a99d70afc2ed85ff0b9133a60c184e499cf01b40b0461788c2185a30fc0430c3d29fe1c78a7e980f0f446034bf5879e2fd2619c59917992fe61e78bf881cb03cc07245e5809601342be45e188d611bc2be433d8bc210d42f24339867202a419e49dd861e30ca30fc61f13b929fe2378a7e980f190c6034bf588ca2fd2561c365158531b62d58c6c998b0f346624c2f88ce30ba56ec46115b930de2328c3691f7010c47d4c1587a2305208dc04102352fb62328bec94fb119453e4aef88ca2bba5fcc46517f1335e0068a00978f229c5e34c9786da2d7a52dc7b914b524f665b893c98b7033c66b49eb801e27aa5e2c5dd18b52de61b58bc495430dac5bc40e5868603924e4c3251541162e2c589c89277325c49d4b438caa2d0a35bc0450d6d071605381c498cf16a46334b6f82122dba568c7f915a12b364178acc958b22945624575809615d2420c04d10810ffe02683fe87fb01341fe4ce5836606b4045817f0e6d334e454800b19a5338e2668bf08bd3125c24c869b0bd1338611c82828bd31c2c38b83f30bd1337e17b83b095fb153c2c58afc99bb03bc0b34cdb857e0df266cc4710a5d335e0e482208cb7047432d4cd5864e18d2669c8a9002a004c39b4ca58312004421f8ca506f90cbe1978c92954309345504cd1898a105c25f49378b5a24da5fcc4fb09ee2fe2667cc131401248665b892087f701341fd4ccd81f226f24f5c01113d5332e09b84c4999311ec0fb852e998f05fc0d849e78a9e279a662c3db07c223d2661c4fb12ce18fc2564cc187e22bd62c58af4997f07441ae4cbd83aa131265dc983098932e61e48397163d32de024804b06b932d61c187b0996707a42974cb1864a018c5fbc24d054d1b8e5fb84b08b8309dc1ae42698bda174c2c3861c8457153c32589230d3217442f885c10dc615cc1158268995f17d43364cad8c962bea655c247049e1cda654c45307d9329e27d85ed0ce1329617b82c482ef136c0bb4ca18ba63282651cb350d5d32862a785870ac5327e2e98a82993b11bc23686789937170c3074c998a9e161c2b74c97885e11a4235802d0841325603982a6992701c41534c918af6105c2c14c8f84fa0d722bac57507f900b601683ec942328444254c8d853e03441514acb8f762b2a2c0c5ad07f21602645c2f705f608ea644c46b08da1312643c04909893216009801507ae1d0c28a84c50976132409d4c8381d2139254bc5db152d32064fd865e93f319344fc4c7f8946190c2b04c7d8c8a158a63dc4f70a5531e623c852895a715445694c77865e280263ac3dd147131ce0ca852e98e304bc0b44c6f82d6071c0b34c6d84ee0a940b58167038e0c7a635c2e905ce15ba634c2e105b2176c1634b1f84222c7a633c5ff13193196198829e98bb17fc2bd4c5b864e26c23a9c83b0ea6165c41c4b1f840202da3a9c83b0ea6167c3e747538ea620943f683270fda) (ReplayFast.packedGroup 6 0x2f6418087f9064e1f6c68b81f70781345e18083c10c96216c3b1845f03ea286c4b3866d09ee149c54185d90ba22bbc3888caf17960bb437a86a307ee09042af8299081201725ecc36d0fb62a7619387f88bc7229445085e30fb616ac2d7889d10fe22441ee8a9d13792cb6126802f05c12aa6125834c953b26544a645e3908e0b2c450846908de2a742f18898953b229459688a1108e345c54e8815087210dc2178aa9159a2f6444a8c8902220d625ecc863108d2cb64528a9d102a09541308b2d11392aa640a8aa9115219f464e4aa988d611b45568b0302222aa254ec8471a321e6468f889917b222541ca88a9153a22425ecc585108e345c68c879908d611b42538ccb11221fe457382cf0cbe17642e88bd901de0d34692c24904a21c525ecc8a10dc2161442d845f164226f42508bd90d7621fc32187050b520fcc4f7889c9a3f228423482cb08de178a68cc2cb114211a42378d190bc71a042f14d1985962284234846f0bc6226433e88a91a32217c44a4d1988d611b468c4d17914211ac236836706e220543cc82cf1a2e19f434088a91132259c44a8d198266131268bc2cb114211a423785e38c6e0cac3fc42d187ba159a165c8a11a32172c45082cb05a210e4234842f08de18e419585e28597229416585cb114211ac63088a91a2e282c44e4d17908e0db432f8641059e269440a494786120efa167c437087210bc328864b159a0e7c45442cb8fb6228416782cb064e172c4a38bb5105d251e1258437016602ac16c8d17128e001c0c5837c9a2f092c1be81a1069928ee0d0837c9277037c1ab42cf887210bc2f142cb887210bc2f18d1f1142172c1658d3314760b3c168c67d1a5d0b3e1658a3b05a20b3c68b82bb0b9624ec45288910a9e172c23584690b12162c2b0887f07b2109403985cb1a4a19ec6974d258f3222442e58437016602ac21c842f14d2088c32f8d250c7e2c1c565493b8fb61634448854f08d602ac234858b0ac221fc1ec893b084a0d340af802900e934ce4508d198b963462690c343022a0d5a68fcd171a3e0e7c63088a89a3f227445085cb1a3e1f6c2d58d211a5f2a0c4544d25835e06cc0bf810d0e2934862358a0a9a3f10e421785e31142345c15d889d0b9602d414482810bc234663158a83193a22a268bc82f0b962ed267cc33f06a5317e2e58660965b11ac2378582963b304c4a24a27997e0e6c05b42f181aa003c00480b702f6317a06ac9651a52347c67682f101aa0b563e887cd06c61f9a06ac2f112ca34a468f80d51a2e0aec5968249069a0b7c08485dd0f460b543c742f192ca34a468f8ced001e0aec68b80d505e20e8c68c8b1d1a4233e440f885104920b6416f823b060224fc22b82551a76289a67cc5d30576345c06a896519da347c17883a31a42092416a8cf89a43003c68c887304920b6416f893f08ae350c0d94b1d801e0aec68b80d5074634644b28ced157e34f400782bb1a2e259467680d5074634642cd8abe85e325946948d1f19da035415d8d1704920b6416f823b0bba0bc458e83b0957f2afc3f24a279a6e1e8a4b2c00f0576345c06a8a27073a259468cca8f0bba0b724b2cd170576289c1ce8965073e03540078d1f04920b6416f83011a32172c22b8d21150622d4469836d0782075c6994d21909e21546568850944f035400782bb1a2e34bc513893f1a4209144b282df02f63492513c2bb144e0b742ee8d389a332a3c68c4d37821206ca697c2891a430aec68b824905b208ec178828481ab0aec68b8d211a2e0aec007824905b221ec12480d50b9633e669b884881b30d9c42940d599f200542ed8d1705760df40bd896501aa1f9406c8d2f119e167c12482d91a6b08ec18082550525036667c80150bb6345c15d837d02f6259406a87e501b234be1b688ce81b3003c67c82bb1a2e08f416c893f002a0df40bd8965076a176c69780d901aa22c42e58d3f073e2344342834d0c96266c69a88c31522152269fc2bb1a2e33e400a837d02f625942ed823d0476095416c830101aa1f9440f834d02121e8c69d8abf8b3e233a06accf9002a176c2e58d1705760df40bd896501aa34e469487cd049208ec12a8abf1a7d350e69887dc957f2afc6a0c109069934fe32f864106a534f62cb87e69a73092415d823b19160a141cf8d1881ab0b5467c80151a2e0aec1be817b12ca176c1da85cb05760df40bd8cf904920b6411d8d2f1916035406c8285073e1a141a6899b1a722a0c45a8d35118d34e62a4854d09e6148c50d84c7116a23342c5888c85ab184468f8ced0576345c12482df1a5e0b5469c4d3b878234ae1ac8149053124162cd824107ca344216ac35f0ba60c2c2cd83c103ae241416a823b04aa30946954d398ba634a440b82491a6f34c41a64d358a4a28cc699c1b31a6303bc6404d2f85b208ec178833a9a5b016c14c4d2b86be0d4a694c2bb04fa092411d4d278fba167c459429585da0ba414a4d2588ae06ba691c49511b9348612482de920b0b7416c85cb047a188414d84711209347e00782bb1a2e21ec12482d899db09c46764965801e289c19289649a3b0b7416c85cb047a158a68dc5d3119d34663f287e9195a1f8a68bc2bb001e33e40488085002a25144b6837d039a25cc1d88c8b05fe0b5c2e44d159a2a16342cd88c89a2b1f942c387e29a23174c2b34d0d91a6231433d88ce9413)) (q (ReplayFast.packedGroup 6 0x2da25ac679096a15e2627c5ab189d34ee40285dd0bb62b1228dc51b0cf134de00987929a5f082c05b4a0180162802692c31f11c925ae4e4832512d61fca365c32d04161b2a681c27d0afd335e65b88e8999f01bc05b4cb98a22334a420c583108215ea64ec5ab0c0a15f2111c5970b3a22220e3c1ad0362071c06482229913131c2a54c858016004c00a874298ef004c0058015101d31b62418528986b03bc0a74be58c0a315a5f0c48b177d29662638a5897b3013c211492184fa24825dfc6050b5218c25c0c11102a12dce2d48a0a931f16a44c74b25802a1c7a58fc049009a130258ec3fd09752c5e302857a9567089400b4007800e2c72513c007144d0bc600382f081ab001c06a4965800e2592068c00701a10c76003831c9547001c65c4a8f800e340a520c007170128ee0038c769403001c64249ad800e335a4c5c007199d25e60038c3492e7001c4c5496d800e31b24b0c007163d255e0038aa2863f001c18f4945800e2dca49fc007177d24f60038b248017001c0054013800e004a18cc007063121ee003887a802b001c00a4911800e2802487c007127d23a60038a409153001c4b648a5800e258244ec007122122560038a8e9123001c49e4321800e0c82431c00712f1216e003890e908f001c4ab482f800e25ca40ac007128902de00380b68ff3001c47447db83920b6415b83b08f7706ac0d984e1031d1d9e4c184be8ec7024416c8a89006a06ca36fc4e719d111be2cd856288d70fbc205445f851a054221cc11106b910de37a83f2885f0da44f4433b8d361c2a003c8951152001c4238be510c50b3e24a88e08593000c36f8242800f26b41648611087210bc2ef800707020e1441787f90f76092c51d834c800f001c3ed40b580ee0a72055c3f10959001e3fc80ab05120b2430880b5059e0cec423845f000e10dc21c842f1a4a11ac1c2838115962b343b3837c88d70b24167884706161d8c1dd42cf816a0a24167885b059634dc1c788a905922054235846f156e2c5a42dcd37000e0df23ccc10d011606c2167c2cf05920a2430880b501561e64423833b1332117c0038437087210bc1c2838115962b343fc837d1a4a1d9a3ccc2c90ba60e546974763914a10dc21c842f06da0dc41b388470f3220543b1810915960e244a5882e8ec7117c1a68d250ff1117e06e8891059222942d2885b0ec6117c2e98b7d120a197c34d863d17c20f8c2b0489986160eea236c5d70ccd001e16485d308da10dc21784391596001c4d68385108e34bc431c439086e10bc1c78acc88db10e421b842f000e2b34452846d06da0d9c4238389102911b6431846d115222563258ab288db0b2421c8437085e001c566889d0c220e7c40a8141193a0e3c236868890c710e421b842f000e2b341bd82c9113a04240bf82890c2202ac64485df112a2f641068863069a05840b288990056133403c4bd985920a2430880b501560cec5ec49ad859202ce2e98666800f2274164843701660dcc0c6818f135a34ec00388470616178e1c083ba800f0834080800705120b2423580ab08de0d340b08165047a01e420f8ca10bc534ee0808011000e2294144846b016a02ac237836d06ce211c40a820d06ba05840b2828300f2107c2bc489d913a34de4178be58ca22ace5d882c88ecf0b243088767016602ac21c842f10ba022c559489d8f320b241448611016a02ac1bd889d108e0cec16488a50c2210dc21c842f0bbe325c0f38acb02fe2f663fc8d2505b52276452879906e20b24235846f07120e3c40a89191152192c57d889d1912160c44a825517c92ade1308aaa9143065429540278356009c03c471589f626022f0c195094111a6351805c859708e414042c98bc211bc23482cb11420b2431a87150ff222643cc830106560c9c423891b0fb51c563fc82cb114211a423782c90c6219ec454871514612a762e886ba8e2b0b2c450846908de0b2431886810e2a211a54dc3f11535178616485e1153a11bc23482cb114218c43408847015618d405a83370cf622a45188715886e10e42178381070a1c5254ec46f08d20b2c4508a9d0c6917862f087f88c5f0d8c1dd45e191420b24165846908de18d4318862f102a2294195884706c60c9c3ed8301086e10e421783bb070a2b2c0848a0d0b3e267c149889d04aa178243fc12b06b918be1678437087210bc3fc86630656211c3438381073e2b322f1c57911390b263fc862f113210e421b842f0bc6229443f881506c62adc1c08acd17b20b22236c46b08da11bc26484bd02220d6412a8261162d2f661c28ab7956e28c4454487f8c5e22642f18437087210bc43f8381070a1fe438acacd05932b2c16588a108d211bc51d834d04a2092438a817f06fa0b241668637035614f40d84a3b8ece02cc0558105021a217438a824914760b7a55bc2cb114211a4237867b0c6e299e18083ba90ff0b3c331462f8596178c2928bd911522284452862f10fe299c3ed836d0cc6199c327864d1812216c3b1845f077a0eec0fb8303156d299e21b8439085e0e041c287f9159a2b2c5338d370492094438a810502fe331c69cc2cd06f934de3b380b301560b8416d808b10ba34ce082834c90ff22842d7887f0ff2092c4488d1f937a3466077834c8c5f18bc64e4bd98a4a178c1da82cb114211a423786690d0e2f6431b4d1784c20d625ecc8a50b0a) (ReplayFast.packedGroup 6 0x1efc325834d115608f432f859f1ada174c4418d7b0ff9365e0bd8d9694e3009c538884d118a37140848d7e9b8b1f8465e88b71b8a20d46b28143112e1dc432b836d070232bc33785071b3d37163258caf069a08f432587730ee221a41ce839b131217642e8866f016e02e453e4a719b8e3714538884b01de275c4244a719b8a371c4298027026613041f7813301de1f442c9835d04aa212453885709b9b04ac3f94dcb923a1f1a6e4cd650f8d371e6e280271b8e042442f8db29b8f04cc3258a2b945619ba6e2c027197a15a442f834d0ffa09441248b0502561d0a65ec1331307059c0b280cf11212596062852c82b30ff44e34027997a009c4b28855130622fc45a84951b72259465e815902563706655834c82b3259465e802710aa260c267807302c232f44b2802710aa260c26788b500e605643e483ff1122035c1c28dc1084a370e1ec8a389b8316bc05988d09b7f091414e8317064a02da4c1c8c70266132c1fe89830f9236b64f8891c997b259465e8dad0256055c6de834c9b5b32f44b28dad020636ee085894f101d36b665e802712ca21346dd807302c236b43e083851b7e092c3ff4dbf8ee6243c3258999054e16bc4614dbd848e093c4074dad80e636b26ddc3fd099e253c6dd81030216203a6ddcd53101e36de127834c9b53153c6354da5820e04044074cbd9b5232f40888133109613ec6d28848997b36a44b28cbd1096133c42484951b6e36e607784a09b6f01cc27d816103ae14aa65ec027099621241fe8843197a23826d4c9651b520444099812b02ae1c566d88715069a36d6123824f0eb136c61a68daf848e093c3a14dab9ab228c26d4cdab12ca36a46d884fb00e636bc6d9cd650f7d36c60398daf10be24743df4daf821236b66aa81609b57133c6d4c0271b4f132c1fe89f11435260e08489829b4b26044254d85895a18fc3374d8180ce041c6ad816103fe02da6adc06d04160582697c1ff1a5d32f631f8a91098929963368caf0be22bba4c1c133196e0d740ac82fb02c201b465e80b692cb259445a89650fd2234c42a88c706da260c45f8495094203bc5328d4f9b261f22532cd4f0cc619445324d4f870229961a6883d100e356c6a7496592ca2134325898312ce212a4b2ca65004e28c43ff8381070a20d43e089651b01299642f8a649307009c4c14ce194620e146ac87c694cb28c4013898307020e1450d8a650f7e1ff408489651ab636141a649838266132c1ae83fd05f63384262898303aa0df41d74da3912a0b82582cb0506b9368615f85c89b3f0eec1de83090da1365e0ff81aa9ad31c543fe44b3808201142594d5f88c6125427d86710bea14ac0f181f70d6612843628122999f011c6674d25801a05fc53180b6981f021c00a4c0d8f7607340d54027996e009c13b835d197e04cc095815b1a4a210417f860d181e091c6064c0f84ee0d740ad81331ad113f617f8840804f357c27e884d10aa009c3d887d1129620946078d6f90be212a607ccb70266132c647884910860e742d38d6f069a08f46b64a118206042c3da44fd804e13f43e08d65118d13f650880271abe365c3f488bf0f9207bc1b688a710f21e0446c83850a560f0c33186670a5e13f418483030c9a303a6cecd650f51366e51883850f7a1c543df4d97804e28442b48d969b33040c0858d650e71365e6318467099e28c420083851af21ef45f987be9423009c6af8a11118e1fa43e48d9586da364e0f78d91870a0ef2508c13306ba09fc64784cb004e357c5088d7f9aca1f02508c1331afe0ebc6c8836d1422359c1a64d918f9e252c3d44d7f82660d7412a8cb7073a35bc1a6823d1afe1f743eb87a91b1f0e1463a4d7f86da167c14b804f02c2075c1de83850f7a35b43db4d6f8206042c1eb843b1add2846081810b0e722dd449540279afe2154013884d109613ec3258849099e125450885a90cd5363641a8d8b870228c26c0c109069a356c40782510ffd35fe6bf827d1b02360c084834d1ab6362639b8251100d36066bf80271b0228126c3c111130128163258a1b140a29926c0c27d06b636026c2c74304a21ff2013cd7f04fa056408481330996009c6c0c1590212058465b882f1ab6031c03081b3086210ec2754d7f9afe36026c1ca07107936061ae812b021235441a64d7f86ba04cc2678c630bce324221cc84b09f609dc4b3863f087212ba6bec4fb18452be62318af89af7035445d86cb105e003400287429af30f3c66188649aef01040228a350ed92fce27d89671986272c29486530caa0fd42218bf29aeb26f46b680f501fa35ce11f86929ae3022c3ac402786ba058413f80269adf14842624d6d87ba29ec4de43df87be127a6b5c1e30a551ae607f8b330d171a2c35c4027875e029c0e680269ad3254c2d684ce9abf357c3e388531aca234a6b3c0a70392058401580789acb192c6b1c3850cc53586081810b0fe535660848d589abf234c325810910a6198c6acc381069a201441d82511ab1357613b85ab0afd05660ac8d549ab704ac6a44d598efe035441787f3041602146abc17f0355355610588909aa704dc0768983199535464038d4f8492094439b4d4d848e093c3f94767826e1d9c0764d4b84ee091c6784921802224826a4c17f01d9351e04381b29a6f002c00a8d369a8b139c2748c849a871b2c4174d3f88a213aa69ec217040a)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc443488c50c9619b42f38109069a08f44a981cb099622dc2558bc9118209546484953918a22b444284b38b4e0f7453d8af285ab009c25982d501b3254c06c880a92a70d7c1b688208967009c25987d112a6133c518838102121f3c3e5834d0a4e0354128873092a71f7420084cb0fbe254c5f944b38966214c42481431b62210c2658d6e9b6306443aa883f1933169c6c244b3804e12cc64c885f124d3266084834d099e192c33183811076201412880d50fe6149e0968d488967149c26584b314df217c45544b38a4e132c2008109028612cc40c8c99069912ce2598bf28a4f04242678527102e192c3fd834d04a209243ac812d1a9203b4418816d067e0e041bb4527828636c40848143069a08f4293875f10ae21f462d864b0cbe286c1848303194617442ec84f70d75149e084834d047a050c0c8859f14de09441248527079636d2293c109025a10e41f78527143536d63808d849b63064440885a7101a1d346c24daf86760fd26d5c64b175e30ba6ccc1c9076136161ee8d6d137a127c11f82410932357e34a86bf01fd00066648bd10d5e1a6453886c30002049269fc3e313952f261a9897b06a6237c149864118fa159418483030cda16dc1f18a7c8af315fc2bc8235179112ae130859319de345c46f84aa99bb08f42b244fd84c226946778d1718a20d041a181c10bea049436086c509fa1a3a4b2c0c112c9330e24f87110042126465dc6bd01fd329e1a98355023e23ea5f9c4a71af235f42318bf295bf19bc4bd86710ca62e9c2338ade9933167c432876d112608f462d830906061ff450d8251049213fc3a186990d5e0374361812506aa19145f58c7987ca159262dc59f07820a4c14d81e303ee097434c86a300ba006c5f4452787ba1024205852707820a446b64a9b811606cc0d5803b09c234fa538cba90d1e2fac24c835501be1282537c59f1ada1fd24f3c3dd0fe9254e27d87cd0fba1c56337864106a635f42b58670896713ec2598967198625ec31f89a5095e357c40b45e98b2617a2386c3dd129917a613089a51a2e314446f8571068625ec02084670bea0f3c27f81250d821b145f584fd8d660c245b84439997603b2013c439004e22d2091c41b07f9009e21c8855118e1e0c01385e902461f240f7871500ce01b40398c5b111a13f429584f30e1a22fc24a83f1094228d40778a6e8e2b10e42f480271af631e445f84951b7210e42f480271af63702091c783069e050c0c88109197a22fc38a806700da01cc446812309fb233413b8a2706ba352c27e4123892a0fc425884ad0942127c0e080df0046048c07f86b10d811c5608487831af605ac6378cab041602dc139890f053917a621c88d3118e215401387e906da1c546d588bf092a12844e580ef0bd2013c6a7836d0b3e254a2f4c3d902ce05ac08881d7096214bc1f784030bd11c5646387e906da353c3f488cd0b26231c1b68109197a22fc1ff849513960f6438a804f12a704241a6823d1aa20a5c09589f48e2b059c0b5811103ae12c429783f10bd311c4211888c89fb04ac39b443989fa213453880270bd236ac21c45e989fa21345388027109e17a4039884307fa372c4e3884a8bd3009c5388d7b09fa213c426875718f20ffc42584fb1b0a210c66e8ca710a113f653880270bd2011c03687151b5609dc65f84fd016d1c5653885e900da009c38a8103025622440b24715804e29c42f4807307fa271c0278715118a23044568885116e162454d471580e601b4033804712a61c5439d826f144e2c0c41b471589f6361438f89e70e2a253a4a9c0670e86253c0aa8db08bd329c40138d7b0bd232dc64c85ad122a254c123824f07ad326613b8d7b1b5632644568885116e36f414e890f02d603bc4df4c9984ee36ac1ae81111af6374445588831b5e0a74487816b12bf03bc4de45e992be009c5388d7b196e31e41ff8cdd0bd2230c4608dbd0bda326457f8255106a0a7451383250ffd17a642f85e899bb16bc66e8449049e0a9a2f4c3ff080235ec45e88930eda219445c88ab0a9e16246e98db10f7e03bc08581ef08921d0c25285af044a1284297844307ca17a445d4c79826632f44e3894f1b31279e0848db492bf0ff40138a711af6271c4af88c1115a221445b83f1146a04446dd816692bf009c53883fd138e32dc4af8dd509f6279c4438c791191279e6e58ca71111257e6bd89e719ba0a9c4af824f1b5e1cec6e5871e9af7040c095816699bb0c7c199812f112231c24f3c9e7117222bc44384fb07ba260449c811119b9279e2c28dd509f635ec4f38db5923a1eda4f3cdd70206279c0978cc1063e36d24f3c35d04aa279a6ebcc6f02ce0c7c0958cc11b6b095414e823d15fa36d26bdc1091af6059c38ac1110e2937566d98dd3821235ec6d84d8587e236126e8c4fb095e18fc4b34dcf808e059a6aac5af1aa9372e1f88cc29af704ac08081669aab123c2144a71804e29c44268d7f02121ffc1a682510492203c0958d5502c929c653880271af6213c6b78dab826632f42608c8f1b37040c6ccc10b07ad35ee53880271af6232c6cc88bd09f636ac6e54d99826632f46478d609af735ec5388027020604240858dd11b9e366c0888c8f1b3137466b287c29b9f04cc2608c8f07ad35ee0138d7b197a371e42f87de9af735ec0138cbd140937161b68c389af7009c6b28cbd10be) (ReplayFast.packedGroup 6 0x10566a9876709aa105c20a86349ad7093c12380169abf32fc18f829c99df04146774d1385520de2677c10d002d337e3d487cb01aa0414086873099332fac5614c6d8c8e190c1194c5b8dfe1c5a617c5a11ad929c61e0830f14e1307e2528153003e017a532ca650f41306e123824f0f251a9e34e8aef0e4231b2203c5d7185d017e252852f02a602fc5b084070906017c3538720977720bc196890a964701440a948ef91de0c4a538cc1f07822fbc27f8b228c2f185c336494182a6306c1e047db81161e4a013c4f70cdd000600088d300022154013882306c622d43ed87e914e2199c63a85d3111a0eec40388d100e616bc180894094e30e143e48a2d100d1f6e00088c7004e208c42a83631b2600043c08879114e231c42a8027104622d4403859f06c6281c41e81430f92361408480d5111a29c4180886f0e6e0944034808b0fb62a6a47cc2b71b3121be06e817f10de23e40764a718b3e0d8c1e08c5b0e2a078c120823f14e21a84357805d177530865be85530cba19225e4c10302161cda16ac2d51469016602c88fa85ab1c141fa400185aa21345e4800096af0e145ab4bc99aca2d5e3e08b5182122aa43ff4add8f8e0d8c1de42d580020b544248d650f7a14b651687fa85ab000401382d50c962d5c5e488430fde01cc125834d0206042c3da852d104a0e0c4cc88510b5e2552296c2bb06fa322c0e683b085ab359461082d50a5a278656e88048a5b0d8c6bc852d1b6604241a6824b0ff90b5616a8add13c10b562538c210512050c1b18af305162784125834d01de12845a8864705a931e61a1886e9843202c5f9c64b17e6358c3d64bf38212344c1a64bc98fde092c68f4b578f62042456fc34d04961fba56ec7c7145b092c6a049e18f5604241a6824f048e28c461e85270e51254e2c489e08ce316746b642d58e2a1ac41a982d503de31ec1e086710a5d14b627d852d18410b561a982d506a921be32383410942127c1f28d5e8d6313fc6b54617878214bc17486168ce30b9c30b452d85162bcc27d852d0d62236c6be867103ee0fc41768b5715bd1c560fb83c1018a14ba358c4fb0e2a2fca16ac28b05aa128431f8ac10cda1b1417686b285ab0a2c06f81250d821b1435886b301fe0bb40118bc88517119c232867080030004456884d0fc2009c40d835f0ee2225c16a8143118a072c50d828b116e141c6b287c112a6042445b87ff115a03544378a2d101e05fc076837d03a2337a516c10904a2022c034803b07b2272a437c8b7059e221232ac1ab035a0244166886f09d50a2e1af8a1b09e6050c44b88690ee213f446083df110a0f7463c84bb097e19141f781110aca0a2c20544fd86be164c25584fc8ca72534427418b83160df22b5ccef145a345a296c4fb06c619bc320863f0ca619541a988db095a19c429682ed0ad611de56e85f90e1e1cd423b869c98f30d545168a1a987b0e043f64c1d868623ea5f7cc2f183a19b25abc6710cde17bc5ab8c1c9583125424c8124932f01a401d418b839a062a0f6c10b165104c609884bc83bb16846c2419582fe336c009400185aa00043e889971092214c01380d910161d5441f884503ba13cc27b84fb109607b442783df1086192c518865f0cda16dc6ba8195137907b613085931a2e237c63c41dd8cde25ec29585290c7e194c32a835303da077424f825d1879265e00087d105aa265a537c26112f9265e4298849004e03644058755107e050c2cf8a1b09e613ec4258d9d109e0f7c6c2884292bb2fbc1a94617818a028c30b86f1062517a6124895c8003359416a8143158200043e387a90e821ecc3de836d10be286c6d985e909e61f0c1ef8c98800300046e380011582009c0a180d914de265c502c85f1179265e5028a1b09ee13ec6bc876d0bd222e4631859f0c96197c2f387fd1b0a174c2ec85d101aa220c45d870f0b520b8c140857a80030b54000864b1462197c50d83810b9613cc3e787cb0a4e03544398731000a094404589968003042416a8001143613cc5298a31070220ec40280d516521fca6cec54f0b1a098468b8c79822212f41f785708d3f090463c4001804e0364253810915820b540a180010ed2223c34f8d27143613cc1ef8881141a13dc2798d9d15920d526cec6410c8a0d041a18c7d0cda15942db8cc48d3f17a44574001804e036456082d50286129c2f48a1b09e6119427b800108020f7c436864b0cbe167c34f400189ee119425385e90b3e000442b864b0cbe1a7e2e985d90cda1744387868d1806026412e869f053233265b8805c800313fc27984a700020d64564c111097d00065d4800087bf0fe4261811115910006232825d04b22bcc66480010d5e0d545f5864707bd35be176835295930d641aa82550c822b22560c85f004e1eb43a782d5103228c4325865f0702286c2e588090fd613cc29380d50faa174c128808b103e265e17089971129149e080852685ab2b0442682d51afd2b0616a8d6f0fa21ec4424802710160364429864b0cbe28c43aa883f108a217c50d866d109613dc27f85b70996210c5608d7503da178432384991b3935d62d3852f08e635d43884ac181fa2b026cec8fb06a535be16a8d9d05aa37246b281430e821ecc3de885f1b66132c64ccc990f6d2f2651b866c95e70104021835892a720d41c08abd1b3d0b5616a884d004e206c3f0835f115a)) (q (ReplayFast.packedGroup 6 0x75c1e083030612197c2e8870f0bf214146824cad81aa32b26f1c0d51bc534566eb866e995b139c2748dd90cbe005c2e58251011626a4005499d9a36197a2b5c1b301161cc20fdc56914ca101c68a81fb1bda32b43f2889f10e2233c40f899d0956222445d84c70ad537b62b48a650c9632b44018d650f8a28c41c0883901aa33bc1cd82830ece37c41a689cf1bd937c665788710ef21f9445d866d0cde17c45a48a7c83f707ec65687e50ef2227c43888cf09fa207a0fdc40714620e140fd8cad0f461f142648133041e04240b241fb870a0e042038cad11761e8c41c87c5092a04240fd8cb70736216c4444a159ac61f120fdc3f1142a07ea6f7c3dd0b3231fc2b080f301f62b4a4e8c495023a0d644e884b091f3077c47c4ded84a2005a592c01300162c926f5c213108d37a6176870e9bcf0dec0d546d183761b426f2c1b90da1378e0d681b302fe022c00b4de189b61c3a6efc3cd07a615826eec17f1bb206b26edc085108d376627384e90329375e5a783bd0376367a6eac5af063e324c139829e826b04d40bc80ec992716bc18f8c93016d374e137829e94cb29943304dd19076252c3e34db982220fbc51a4d5d8b323442670c4c907f635720b3c4cd00e624bc0b3813307fd2bd6107810902d519863308af51b7233826e6c81d06c6232a6dcc64b17e60d8c6dc4dcb90220d8c4454ce18cc22dfe3c583630f492bd633089f5876a03644ac83630f99256606c87e68d6301b40b541fb93ea2bd204cc09903f51986358840712b22dfc3308d5919c209dc4208dc98bce318a670c4070512221c26680731af6192c6b187c3082a350260dc58307de12c2330c6b112b22dfc203864b0cc20db43eb87e3196e306c42d839b05e60bfc3e7838113321f9424585a918be18d260dc1091ac61ea2330c64b0d6225645bf8407119632dc670888b10b609fc1cd82ff107615ec1c085a9183619826cdc25104921fca42dc4cd10b605940b5812f199d33860848dc896ff33845bf84071ab2192c6c68277149a21026c6c64b1ac61f0c66eca2d10012dfe2ce83dd0c96358c5bf8cdc9ad709fc1d74d1187ba34426acc4c9026632f46ac894f1b35356626489c692b31ac46568d591b1a192c2b484071ac636ec26680731af635ac49783ff026632f44a7895902161ce26b5c7c51ad635026ddc7b7145a1fd2497c5af125d36362b4840107fa3564144864b0d620d3c2038dbb0b220a2c50d8caf1ac613cc6c68d77045637061ee894d1b7b08f46a0422b8f661efc1ee858b07e2140428385d912fe08aa6ddcd590c961ac46dccd6313c135663588d590b1216343f34d598c96101c6ac8d631b720db43eb87a9099a083c0848d4102ca04ac20a4db9911620143e384cd041e04246a0816504a209246e6494783d6251a6dac133150e0d744d9c3ef136535662a7864b1ac633743e38d590cc533761ee836d0f5233746a04d8d89922a1a60dcd1b06da21ca055c49501551ac63d28d990f0e1ac43d08277196e32fc60d87a30b56335618f829f04961e2260dc27706ba04445e687950b5a24541f783f9146a1e725e6c5a317992eee1ee8b828d631e946cc8787080e32b43d18cb719aa1ac43ca85af183609bc1398bbb12aa1e225ddc4c700d601c46c687928d6319a41da83dd0b1625342e5823d0f121ac46c787848d6332dc5dd834d0d622dba66ac40713d61e241258db50f2a16bc245895519aa01ac1c28793069a04143c24db5859e1e7260dccbf139e0c7c60d829e9b1b02dc28b85d699ab192c33686610bce172c66a87889a9b35343f34bf1805200dc5f84415882a35fe1258247049e1ca220ac7cb04a209243984407880e363420384150fc21ffc1258d651afe03546d9cbb9069923e60f886ae882b101c3ff83b50cd20004203864b1afe359450d866d1b1a19a41da80d517722a0c20a834d04a2203c0bf865511f20df263bc5db18ed10564628289039603542f3879f06d621a43b887730cd2172c2ec85d30b6e230c5dd823d04a22f2c407817f0caa075c1e083010612105453e88b6965733e4595866c9b6304446a44d9d88be0d626ccc36b06da1e926c2cae30f8d330e66184a49af3201462787c6880f192c2038d75847a197c2af8d190949101e33483b5080d33d60208cf4964703ec59145d7826e12fa203c4070bae29961b0836f06d620845328cd99b1620ea532c8050fce092c1a680ef14c9313e06a8ae294cb1dfc5538c81070a172c68d8bbb0f8d175e34380010f4a1e241b683630f0e1e2c12585d703de1e141a68b6f01aa1ac61378cf08baf1e1c3c4824b069a03bc66c864b190219c433685cb0ba61e542f387a30b5e18c2203c0010d0e101c2eb4617869a03545b744078512101c0fa8b670c9619bc27b84651752185a203c7910e7a1e24325865f0b96286c336871517aa1ac42f384070f46313c2ec8a649aa7016c2d3829a8fb3174432f47678bb2197a2ebc0010d0e1d9c0fa8b670bae1f4c3ec864b0cde13dc30b45d78bae246c18081f50c9619b42f38d751aa621c26bac66f0cda246c181830903ea2d9c32f85b715de11142974d538cbe172c538ccd90c6d175e0fa8b671aa61f4c3ec864b0cbe19bc2eb84f714e1354e185891a8ecf1e5c3c8873d0f4a1e1c325865f17aa19b438a86b1080e16dc2cf86710bb22f2c35346178d62185a17cc2f91205) (ReplayFast.packedGroup 6 0x1b5404c83c089fb218c27e83cf15ed1f6e579828b169e0ef459f8d9e8c2f35943d6864b1462083c33687eb0702179c404810901aa37743ea808b0366139c274865f1612172c6d045c18f1617043308d651c2a28c41c0878d0f121e1c12587a3064e192c30b865e8f2f2d3404e870e8c2f1e1406a8b6f0f221cf42e582e110de1f6a2e0c6610f2e1cf466c85250c96358c68a87890f0a0e043c680d516de352c1a682510f2637740bf8dea82cf35946ac8a2702cd08ae17486d082cf07ec1a78cd90456059c33483b50c2e216c5f88cb712da1054107812b06ba05942e082fb099a359c1d74a279aca35641a78cd902ce0d3c1158a2703f535666f98d650f0a192c0fd8cd90f1203545b7839b073a352c44a87f9016e02140d58a6d11d5352e00680050f25289e513861699b319a41da8001080e1e6a115c1670455320e0398954969b2cec35d8b4d0cdd27be1a9835504ce09944d548639166101c43188b293c30fcc4f7486390c619a46b287c7076a362c402883b189e320a431ce15119e27846b28cd9100a1f1c245877f10c635e406a882f04260cb406d8ddd00ca1fca694c55f1795338600b824910052a2e19f89e893c3278420388b293c333644f0864b1ac637d24f0ca8b100a0ed43348d290fce222c4f0880500b6359467087c71af204441a68d491b352a2e54588b3100a1dfc70a8d65119e1f1c6bc839d0736384c44a87f9016e366c0428d439bce2ae2545c88b13c21f9c02d8669076a22f45458821023a20146708d29870a1f1c6bc8c83869a366c6ec8c8299c327841b5880519c20ef43e38d7903ae375c1a64a8b9166192c3bf81fb1ac61f1c6bc8805073a0e6c44a80b70ff202146eb8a8b035533c647880b69893047462489e899c3079c1b58150971f121c2ee8b8e99ab035420643c386120f0a646c03907a9016627384e90015015602a8058867b0cf42e449e193c222ca5f8c3b50cd2216c1a6496d8f5233842e0896d00ce352c7064a27876a19a442d8cb717e2338413b896d00da289a42dc1090206042c3d487390b5609dc6a58247191a289a30bcd8d0fc508ae0fd822b1aca101c2928a6510b6192c33483b5149a33546788d291a8209241288617025604d46b5835c8c2f192c59d87010c2e24aa694c64b16761d0430b87ae99e32cec61e87491a293356084810302161eac39c827d049233c2526c83707022d3c707485b9aca101c66a8d2910b6132465e485b9a5232dc3258289080e216c107834d149a03546ee8d4304a21c7c1678742949b0d343fe84951ab2094c647827d0222293460d4d59869a00ac57a84cd13ce127a42dc4070f7e12541cd885b11c21eda694c1090206042c3d58d290e71335640087c31a820354084820f04a2377439d4a9382061cea115c1fb0f4232dc11587870b5609dc65f8cd4845732dc2038a651aca1e1432587970e7a14943c4822b0f1a185e1c08d14845703545b7834d04a20e74417839b0f26084c692416793c2185c6da8a93080e07ec3258d650ad237046ac83ff02ce16246e08b3b195e36ec6bb822a9b83362c3e74db593c2185c54981fb0c9635944f084070ad232bc59d8bf11ab20ffc6bb81671b761644115cdc10f7e08ac0554bf18f520424107834d0f96377420a416782ce13342d78bf11c152a4e70f864b0b260e142038db507021ebc3f68109041e35041288249047a24ac386812b152620aa6daccaf080e32dc1cd839d0cda19bc05b85f1017213cc2a787671a3a36d47118109069a216c11e870d1106215c53e4e238f6629f43df4db5899236d270fc64b1aca299459d8593080e14942a78d151a3b011402185708c2f27840fd8d1d0f0e28c41c283810c2e1e3268ec64b080e164c6b1878514620e043c68789196e0e741cd886301aa153c44a87f91a3a2dbc6f349e19c3e2782710c4e71589387e3d284071aca1f1c084820f069a20146ebcddd1b3527863d28d6513c220ec32b8d650702101c532866f0fce228c3be85251bad38762ec856099071dfc0bf837d05ee0afc3fc83b1035e37740ea809119062b12261c4c70985386e26383fc9c331fe43674e17846a0d7270ac61103f5384e09b8d489c23333c2114b3f83722cfc32083548bdf17bc12e895c837f06fc0de897b06a9137624b84dc9c1f0a2c3ba88370cae1b443374e0d82561ce2368c3bd0776030436844ab86ce12aa705c073089127f62d689fc8d4f2eac3534bef85162fba23bc46708ed357e65b8d5e9b7f0dac5764bf5808a2fd2656c385195933862668ce095a70f4c5694d6783a2359a513ccb7144d339606a8ce49b0300146c04a6f8b1a29ba6aac00f1b7d27f626589fc951f19f45474af9808a2be2673c0711aa92f8633d8be085eb085c67342cb85ea0b2a704c06d0539381e2a983dd0ac218642074e05807e010c3a2830b1c07169414c4139809204e405b43c383d60f0a700cbeb06a937b62668dec83f7327c0fd8d650f8a28c41c08803107237fe12580d519de0d326fec2db13620adc15f84410ff137ee1a089aa9bf32d1c5908b9e9bef07c418783c0978727745e14df5900a35e45544cad870232b26f9cd8b0f1937c61258ced1ac20d326f6c07315e932b63d78a2d1879185e3c287890496185a0fdc1fb193e1f945328d650f8a21c444f87790c96101c3b388030cda19bc5188381107203546778cad1bc6))) (q (q (ReplayFast.packedGroup 6 0x2b2a047c0050106023c05b8187159513be3d4832704960b6c15b82e10c96101c27784fd001a14f404480b714ae03bc33685e7013226f43db453d801a092c04980a719260d344af87b689df1ea4193824b165a0d3210fc86306de110432587670e821ecc3dc81fb080e050c2cf8ae70bca170430b800d01ba03ac0c28189105e22541ec83dd0f6e122c10f82e105ba08f415b82bf016e2b2c05c845d0cbe174450d866d09e6179c5e58a810c6a388c29e85390b52036c09184bc843f122c006889510c60ed427784590112087c05b839b05fe286c3d6863509e616a42a287c3098e12ac3df44ef8916192c3a08093159613bc05c80c90b6a33ac3e18a1b195e13cc71184c70a89170632587670f66101c292800504a217041708895036a1e5c59446178e72003c2f481cd11291796431836f0b3e2b9c32587670e821ecc3dc84070bca121c3ed84fd01ba185c41783d907ba11743db865f0ba2157c50d866d09e6179c5e583df16da0c04184853b0c6e388c2d485390bae1f0c3d68d1701de247a417cbcf15a6159462385608c2f050c3dc87b30e8217943ed84fd01ba00344318407090e0dbc2cf8ae70512192c3b38455011201d441780ef01ce286c336852d09e6179c30b87c307ba1edc2d489710c6a10943df889507de0e7462487ac905f34e41a647db880e192c3b38525000a094404782e1112a06d41a6879781de197c4eb84a10ba2125c5a645e599b6218c1b7859f15ce192c3b387410f661ee470a8acb09ae286c33685e509fa0374569861707ba197c2e8855f0e222f2c34983df0e1e096c5b6857106122fd22f2c86306de192c66d8acb0cda135c2cf8ae70ece1d043d987b9000a09442e082e106022254370865f078206d430b85d103e234a452d45c184a200bc1a644fd92d21ce2220cc6103f6101c2208dd90b82105427e81a3069913f620384fd080e376420a80d50e620c9c17081a906991706431836f0dc22ea42038dd909d203543258a83167617040bd856b07da1c041eb859f15ce1d9c2e88a1b0cda13cc2f386170abe0f745e5871f07be122c5b6830106120edc31b8a7d0a721d0c21184bd009e2e022e0c4070b8213f6086808b09fa15aa2e0c86306de192c59d8a8305121b845d484071bb213a406a814307da1c041eb859f15ce1d9c50d866d0bce185c2af83dd17961c7c1ef848b01de2db418086370a7a14e40d58b1b0845110606a81fb0b8217940c1817b02fe15ac20a8731178a0c9c16d890b057e110442e45e58c9603542038799143619b427985e70cc2105439885e5064e03bc0d68ce91bf919860068105198e376c6ee45e58e620c9c04c89bd0e3d1706325886306de101c0a18a1b0cda13cc2f38661162614b42e08ce90bca041436accc7012206522f2c79901aa1cec67585e50f320a2436a837d010a03541eb82b7105e0a042c146d5835e084c101885d112a0b722e0c64b0cda179c06a8407030605ec0bf856b0e7633ac2e085e5888217945c785a907d517060bd856b02fe060c325866d0bce286c2798289112a17040cd81a105ba217424880db0c6a151420f807a8cc3286c2798ce901f603cc077886306de192c33685e716760a2406a8407028619840d88799035a024404281d7032a0fb403a8b6707820f5c1e583010b3e1d9c30b83dd0e3e122c21185410c6d198606a817b02fe15ac380886306de192c0bf80d502f615ac3b3859f07960f5c07d80f301de19b450d8b3b080e050c2e080470c2e0f641ee871f1506122c21185d10abe131c5e5874314fa015c184829a8c2f2f3c2dd8ad30e2235cc2b245c181aa05fc0bd856b07ae218c325866d0bce286c2798895086210f42e082dd010a02dc41782fb161204ec2c184c50e7612ac64245c1856e386442e456b800a022c1288da28a5b192c50d8caf07bd13f610181aa87bf218c1b7864b1676101c2928aa1168e1acc39389d716a508ae02c822b0fba35943de852d0f3508ae431805906da33643cd8d650f7a083c3b4888f0a4a192c68a87fb070220c408480d51bba1d641288d4082cf16bc6414099891616bc31a405987be059c04c85c119b23594115886303f60e0427e85890b3a016433087cb0fc61f3c3d48ceb19be083c06a8a451bba15aa27ec22b0702192c0fd85250516286c33684f30bce13f436a80590c2e198603985af1bda25543d544fd8bce218c32587670702153c2f884fd0c2e36ec26685af00e624bc67183ef07b215c44a68255047a0a8a30bc7cb0fae1f3c3d484cd0916083c2a2885b148913f61ee870d179e2ea4661422b8a4a19843258af30516286c336822b07750f7e0b380990b822fcc3e640998b8233640fd8d650c2e218c330859f05162bcc27e85250fb6286c1c084f30daa01642668099079a21b41ef89cb10c9026629288630cc2167c3ed828b15e613f41c086d500b21334325866d0bce286c27987670f2e21bc1ef80990f7e20cc1078ceb1a8a2a3204cc5250cc20a2c57984fd1436192c33687670fb20262437c5250f862934107810901aa3774546873b09ce13a4005885b8bb636823cbc4cd09e6198429287ab1002083c1ef8a8d0ffa139c27480990b6a2b4202cc7b710561fd4443820f021203546ee8ceb0e3e022c02c81b28dab192c336876714360f742dd8bcf175219b470a879701330a2c3308e150a02141c34b8c030e1e) (ReplayFast.packedGroup 6 0x31d43db479792022302389c48f0e25198633084c48ed7131466883fc8e57131c25f46619c3612fa30bcb151179180e03884248be719ec245851519110f7e1de81df0776222c43e875f11120c1c1ef45e5823a27a446d83591a1630722e7c17f1bb219822e4c3bd0776077c0f888ee89df0c042778637158a176c40245c78b5e23c2285c4a71aee04746248aa506b2118c28582e70e5515ce1de83bb03be15ca2e0c7f911fe139c26e8601140115ce2368c3b13b9150623f852e8a7b13cc4c0453b8ee207d45b3452d88ca121a202c5730ade10141f944ef860218dc2ee880489bb1fe427488fe8957092c6d9448788c6106e6118892880711c40a184d11066125408e89cb11ba05441ec840307de013c211882a87bf0dbc61d85cf08da2f0c49143ab940e20ea1b0c1910fce0d841258d3282f30c7c0bc43618fce35344f582f39b0a0d32169c89703ea2d6a160c2c1058600543fc80b709d2351a15cc5dd0ad509b63278648833f0dbc1b0882082fb142c0be8726813330ec4fc80991245067632784dc833713cc5524189987625d411988f482fb30ec331866714722ea432684470d2d02661f18a38812b1f243e087c50f862f943df408d900e1ffc40187fd1452315a03aca31070a023403a808f87021eba03ac08d187a07ec20383810ea601d4047824b064e02540078a97105202640ce81888133092c5e28327152e00540be809901de068417082d90b960ad467d8a2f105612440bcc07101b50266007824b0366021405b82b504d902560468c3d011e092c04c408f80ea0e040468c3d10c607ec20381430f9e05e40078249011e027c101819d012905e604683810ea61f3c57380750c961d9c4138751167630f40fd8407033608f4128892b001a0374075818102f2225441783d90572067c0ce87f9171e2b342ed8cfc8573218c20381fb070202341b7864b1676209c3a887670ea62b9c41783dd1056122c03a8c3d0286027c41481a50b6a176c16e82b90b8e286c3368a2f0a7618dc2798bcb0172036c29c8a7d083612f4419419b811a02661c08b7b0699023e431836f011a0e043a98ae700ea192c3b388270ea22cec61e81fb080e20a40d286e10cbe176c41782e10abe0c0450d866d16da2f2c1ef407590c60dbc04683810ea6192c59d8c3d03f6101c03a800f0492023c1938a9710520d3404c81a703132a643fc4099987a09240fd83270cd20ed40a181af010a02641d5418593e60d5204cc00904de0a7414f85af00ed023e124800f02861f3c5ae808f013e080c0d380958ff2225454c408f95ce1d9c413875110521b8432f82bd152e20bc2af8d3480eb0e040468c3d16f62aa4046838116f6192c3b388270ea61d4459d8c3d03f6101c33483b502861f3c573808f1256003406e882f07b20f74415834d012a084c1018075112a286c33684f30bce197c2e583ab091618d431b85a90a82108c2eb83fe812b218c20381fb0702192c59d88270ea21d9c3e7875315ce037441783dd1056122c1ec8c3d0286027c0d582d7010a0b4c03a8a1b0cda13cc2f3853b0c6e16a429c883708460fbc1ff8af70bae2022047c00501161e640d588290ff2176c301876a811b023c3d5808f03f602540bf817b10c60dbc203864b011a03bc086899b033613f4394848b001e06143e58415063e16bc6ea87eb0cde19b427985e70a8a026465484ee830b218c203836f09fa122c200864b0ece1fc43a485251542286c336852d09e62d1c59085e7100215145f384c70fd61ff40c28af9189102360bf8183080e02340c48ad109d206cc1798729080e121c325834d007229b422e42f383ae05b42038143001e1fe417182c107360bec3f5891901ca12ac431836f07820bcc2e88a82888319242ac865e8313192c33685e706f60622179c8630c9619b42f38a1b09e61d9c3f887490f96167c184844114fa12fc3fe418998c21722046c17f030605b420381a5033a0624243845b010e023439482f105820bcc1cd82fb05fe286c31a87eb09e616140728545088212ae123823a88831fac431864b0ece1fc43a48b3b080e1f2c573882f13ce3244263880109561ff20c4cad10312192c39482c30cda179c53685c8830b19b417685f306b204745a6409598c2023c0fd81850f9602540868db6812b023c0fd81850f96192c2038095088203bc08284fd0e52003c683866d0bce026448781af09ce13a45684441836206ac27384e904262b446838847001a1ca204ac08f10c607ec0c287cb0c960dbc20383b5012a03bc08281a703521ca40078d07143619b427985e70882121c22a854509fa02642d784ef063e0e743f544ef898e1ff4277804f143113f64f384a489df131c21287fd07de3122220c4e5002902563e58669069a1054006866d0bce110404a84e9108e06b2220c0a9014e0ccc1d880991c260cde4f389cb0ff906162038185000a043410f8deb0355087e086818980620d320c2c40703120414394800f1a0e061410f8c8b0ff206bc27384e90029087e0c481a9020a1ca4683800f10c603bc550859f15ce1d243258b3b080e0ed450d866d0a5a13cc2f388011916087c04384e515a1087e1448095016e0cdc243839d0c6a1fac2d48c1513ce128a0c4c289069a094c0c2c23706f9023e630844103f6087c3d4824b064e0b8416d82b7057e13bc0478617001a06140c480b70112)) (q (ReplayFast.packedGroup 6 0x50c62589cb09e61ff425f84ef09a901ee046807b073e173c06a84dd07420a04043834d047a094420a87d50e0e0f2c2cf8ae7169230545618645068231f42b285d307ba128400b871f16da2874181873b1356345a043c19109ba03bc5a08cdf1712167c5738b490b8101ee1cf850b011a13740a187eb0fb60e843fc83a311520b041a6823d0672094c0088225046e04ec1be816d0306039404384e9034a00542da8ba901722bcc0a187cb0fee167c573869305863054027807b1406127c14d87fd07c60c0c5f68aa4810f06cc04380cd002a152433d867306790ce61a6823d0fd60064018802b058702e43e587f7182a167c250849f16da279c1808ab08583142c0a183b511520e8c1d087f90fd60d2c08681050e5204ec29682c104760df412a828503420d6408e87fd098a12fc2618be50aea15dc03d8339096a14fc06d42c186f60b0c160452d89d2139c29642c1835e33a4607408d873e023412582c10699187e28a86608583092c2e780d501de04341d083a30582011c025829d064e186467742f18c3e0f94240835317d61c6a160c0d5087602dc160832515710b0615f82b701aa10c442e8a01064a26fc485871f1926177a046c39f0a4a01d40a187eb05820044082817f01da0df41d18111027e0d5425386410cbe174c04642c18a161fac3ed83a10ff2050c6bf876d10b60bc4053813b0dbe1ff408e835904aa08ec1bd82c109ce06c236fc6df0cc20b04138823a90b735fc285872907421fe41d188a90276020403181b3007613a41ec83e9139613bc3fe47db89e6145455287fc8edb35fc077850b09fa0e841d18c93100618662e98c808be70d641aa8e0105ce1904377865f0c320c4a2e4c52f094a32040a9801f0c32017a2e3cae70b833054250457394660b120d8c1b1019206b2296c10d020a068c3948d070029142e0068005001e1ca2277c4bf0822131226ec139070a1f1c402838110760e7c4108c4f09ba1f9c1a68d9b09de05fc2e78d4906fa231408882cb03ea142c5af88ce8a17222c50e8d17119513be11e8c2e89bb04e41c283811bea20ea0bec063049a00ea09cc075027205f41dcc36f11a505f603a813910f2229c3c0817d0ae623420bec13900ea0ee43f4817d07bf201c0778aa882fb01d409c83b90fd205f443c88a70f0221bc46689cd0f922404463880704962f144eb88bf18ea223452c8c6719710ee603a813910f2229c3c087da82fb01d4469813982720dbc0cf839f12a220ea0a4c4d5163904e60a481391202125403a83bd03be14b40be898106c30514250417d987605f20a4c1390eda224c43281490ae622ea0a4c13910ca0524449876d10de22e448088b70ede0d8433d88e918ea12444418bbf073e172c479883286c304e41b08901116e21a444b8771103604741de81df03e202641ac82e707750d860a48139120201d41de81df03e214b46bb83bb18760d84285874f101a02642b9886f05c60c0c40f881d0f9a19ec3028c550b5633c21b0c14907760c0409c876f10ca15cc4378099117622e463a82e30cf625cc441411795a61c4408b82238dea066e1fa8a34829317040a48139119e22f424a8b0703361f1c09c88bd0efe208454588051076313c45483bb042602141808dd71a85066e5d0839f107505262e0867b0272050c3bf819b104223a424881490c0a19e428983b901f21f1c1b085850b52088c1fd888b09de160c02d89ec8773052409c88bd06c216a44df888a86c3066c410867b029218141cf883b0ca21dfc474849118be18c20a4c77f0336208447480a90cf6052407c87c706c22e2c26e4361829204e43bf819b104223a424888bd0cf613cc289867709de0ee412fc1451301088e1b08804829304e43bf819b104223a405488bd0cf605245c584dd162a1f1a0a4c677027222f446584f3137e222c289877f033620844748491017221d4451867b0b8e1f9c2778981077205242c6893907ca2e4414c825f0235066e09c88bd162a2a2c3e3883b03361dfc33d8b8b0cf2182426e88a8827304e4111890110b5088e09c85150b9217cc46e8a590446235c4cc85d30c7a377c2b083dd07bd2376464889b0eea21b42b945f38a9e16241de81df1a3a0eec61d85f30ba611b45d28ddf13b917ce2c4854f1a3a21c444f886e8b9317cc09cc4a7027217244808869112e1dc443788c118ea22142df8b7290df153c2c483bd03be07c41dd8c6b0131172609c85c19202231209cc5c10a2a2f94330867b073e315c3048515171604e44e683bd03ae23fc4a8882889bb1dfc3fc84dd1c4223fa2e0c9010b82172442dc869112e1dc42b988c28b9314542e085c914b2216c111886f11af31d4444485b8efa228c43a8d1b119e222c61d846d1bdd17262e0885b11ae172444c881f10e2227c4648c51134a345c1dd8b7915ce0ba46fd45c991ae1724437c9990ba619045d28ddf174e15ca2e4c3bb0ef2227c4648da90b91216e2e085f38efa228c43a8573119d170648085f30b821f8443488970ee21f6e1de81df03e21e5e5a780988be7184448084a7051217042f985ab0c0a282c2bd83ef0b7e09543cb45c197ca27342e04797918a206c2ce83dd077a0d640a4840a8be724043cb88c5112e1dc42a78589077631ac2e445c198ae18242e084c70be62c7c0eb87f915ba1eb22e0c6090a2a19ec25383fd098a01240e880b70b82) (ReplayFast.packedGroup 6 0x37e461b82f105860542043c1f5192e167c03a801f10f21e04640865f16fa2e5c31f8c410e36044a040c10d020a1cda03dc01f00ea201c43c88a7104605c446381f5010e2c8c040834100f5021e03a801f1046050c4038171118e312c279871503ea14bc1e080d5032221e43c087e9010e172412580fb0be6044408e88bf097e352426284d50e6e104420c8b9282e303542e7873704a204341a6413f80ea234c00fc139003e0dbc0cf839f070220ea072c903010a02da04ac51f18a5018e19f842e803f04e4031801f011f0e14047401f80c60e7c26e8139070a1eac3a087b302861eb404a82890496007c58587c10782312c18085c90e2a14bc27980fb0be6044408e87bf098a12fc1f784d5140625c466887c3054216244da40958f5a1ee43d981390f522d242cf8ae700f60d0c1a0808103be0edc47d8d2a81032d241e083031356367200fc52509ba04e41c287ad0f721d043d980750512007c04080f301f60514700835906aa23e413380950ba6165c07240958f861f1404a85ab13a1020609c83850f5a007c040818502720edc0f881df070a149426e87410f66044408e87bf0a2a04fc2e982c081031eb40c287c502e21eb200fc139070a0a2426e87b90e821ecc1b983c1003e03cc07d8253061e0c1c2e9859701ca10bc1aa89ef0f7e04440a389ab0f861454703808084a70f043a087b30f8a05c41ac81511c020b9c05d86ef062505c6088811d0f7e2f9430f401f89ba04e41c283c1051214943dc87410f6601d40a9814d0176044408c8115023a1efc28a801f060e1acc39386cd0a1a05c40ce8ab504a6014c39587b684a71ee41448d01121904fe2c785a30f86020626187b6803f1ee43a087b3012a23bc17482e711be0d4c20286470e0a128c00f8bea80c704e4031813f069e30f426e83810ea2209c416875305a61f3c1298b49106a07d448d8c9716461b84181825f05e205445e882c30d5a12544e5871901010bc618186e103ea325c625829100b62954089849f0e3a1c6c38c83e30d261ab45be84f915390b0e5e88cf484bf04e41c0891b06061b846258b49105a270c4eb8b4719e9094e09c838100c6137461e813f0ea60b4c3e781910286094c0eb83b7013e20a42da82f10ba620e433d82c3171620cc279825f13ad0bc6370882d104e1d44640865f01f6052c31f864f172223dc24f42d384960d340778b7b04de253c65f81111aaa013c0a7425389ba04e403183810ea620b44138751027e30f40a183c10602094c3e78c9716920c0c41c867b058620cc24a89d701e60b4c5be85531842172c11688e309162f8431b8a95106d0b4e591868f02361c143578151130228d4281828d00b613cc1fa8d3f0cf2155454a42c38cf6064428a8c57171618241d38829145e084c04f425384960d340778b7b04de250209fc13900c630f426e8139070220243a88827105a1d4c09f87cf16922b9c64c807b182a1c6c320834306821d9c41783dd10560b0c64b8253022620d2161c07b06862d2460a81df11f60d841ac4253969220b44138c97078220e418083030cf6122c4d58a5f1a2e20da09fc139070220243a988270ea2050c144824b027e20d40fa8c4b07821c5429784f30602172420180fb0be6044425f84c509aa0fbc1fc8417083220dc4da82a0827f04e41c084dd0ea60ed409f81df03e20edc4048ae10a4a092c14488270ea2094c41c85d3058203cc07d814501ca0d52160c6211a0231fc5b082f0827f137409c838110120f04570824b05121d4c41683b504a620e46fb83070ba604fc6808c7f029a054c00f81191219094e0c8867b178a2e2c33c8acd10521824489413f81f603cc14484dd02720e043a9882d104e1d446fb83070ba60394217835306aa27bc4198255028e26ac41b89371c0e20aa072c341059231f203dcb491585018e1cf807b00c6039406a84dd02860e841d1828104a6206c3a787cd168607d405b8c970b3e0d3405c881f047a094433887d5102205fc076891b143a044409f881d13860544253854f14aa0a340898571086e1c72129c0d5032214ec1698253069a094416081f518960f045d487150a5e13cc161817f01da04441ac89c302a203ec14685f2858707d40a1813b082a0f5c59184c50bca1d0a160c0d50fc2203c6d88d2506b2075c22f83c084a703bc5dc8cdf094236fc0fa8b2318290396031807b07460e8412580d501ca206c3a7880d102602dc05c832512162ae42e585c506f62d0c0d88a6908ae135c2ef86110cbe18fc326849f07c60f743468719022503961d183a104960a2406a81910a760b4c04380e503ea312c1e08715175214bc27983010b9203ec2f98111023a08dc05b808512162ae42e5837b0cbe06c4076863f14d2127c21d83d902f908de02681c7898a1dba072c3a3074221a43b980b701720c944858ab90b9617141bd81b108ae320432f85df01f619044f7835311820954046c6050b5615ea043c0ef177207d42e483c080c7137403d87ff0a161fac29d82d300c622a405c81f50f961fc464b8b231932305438d849f01030f74089406389ba01ec3ff87eb05a614ec285828907420e8c45480b900c608940fa83c10b921fc429786e101f631042f989ab05921c6c18382e70ce2044c323835280c70ed40a18063020a05fc076837d0ae6071a031c1431afe04ec394810d0102018c01d83d90ffe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21b4334864b0d0618442da87e31aea16422e0c0ef094916d62da87c30c960f143d0865f0cc6172c1c18801106e2aa42f4810b152516d629286690d061844465811b103a1e844368d41047a164466e87e28b23192c1b3859f0cbe17642e88a1b0cda13dc2a84577929620da27cc8c10d0219fc4668c9f11910efe0ba832b100105d65d888c882b30f94349411b877e046c1c48836829328ec1e4411b823605240ac85910fc505660a488cb05120dc43d088010aca147a0a4c17502b205244658d410f420dc44f587e28237046c0a488b9069a22bc07789d682eb252c0ba4189943619b405c85010a0e36aa08dc23d0ca2232c0a488b9077e0ed444d886d0eea198c1c188010f86147c125810509f21f8c45788c10b3e1d9c24a85650cbe35b424f88770f42259c19c85d307ca156425f81890235130e087834c82eb05d41a64149898605241a6415992961f0a0a4c3bf072a23341c488370ca20564548814882b303bc1df8389106e0e0c2bb41498eee0efc1c985b50fc60c74261891102b21f0c0ba898b04de0a7c14e807102921a042d845b58986232c1df8389106e19440ac87a1115e226c43687750b3e2b9c4a58767069a03bc0ba8b21044a1b842d1c33911e9130e46583bf072a23341c488370ca21ddc48880b902b21e84457889b10da1dd411e834b0b221f8c1b8859f15ce19b44a5876717961f0c54186e10672174c25a84c3100213e44604577954e22ba2a8cbcb0e1d05661df8395119a04cc6d383bf0eee244410b813302d201bc0ac43bf909e0efc4608551115e007c3d085770266187a2bbc84f115e007c3d083bf118222e424a85770b46133447088868aef213c46588af003e1e843f1856503d61f0c08485768b4722bc427801f0f4215441df88c119ae01b42d18af5110e363c3e145a3803e1e8403683ff1bda12343e18423070a370a2cac10314a11546466884f115e016600f8058877f213c29283bf080e22ba1dfc8cd109e14ec1df87c3021215442b285778ae60d322a8c1090aa20d321dfc84f0aee1f8c1df8591849620021dfc3bf02060d321dfc84f03de0e142bb87e3077e1cec085834c877f155418083be8aef07ac465457586de364a2b9c51f10011596008812b160915460848551048e093c39d455584de382466b45518256356c66b453f821214ee457801f0f4114b618c80b7010a30b42dc451f84a2092439d450d867e192c2cf8cf904b22ab45ff83790cda04542de82af15aa1ba43728b9501461cb418685f88a0709645e982ae89f308543bb8393071224441c8808503561eec075801115520a0c1ae44af8e0a0fdc56d41eb893607ac0ed88af070a0db444d886d0eea1e5a24dc38506da0ef2234c5d30b32158208dc11b186e12ba0eec06f02c106ee0dd81dd176a20920eec84903760644422883f06e6197c31f864d0c9e127c33383e318b60e1a0ddc7ef10921d54422883f0376169c0ee878f18ea2b9c32e86e1096907760c8814303b906ee2e985d108d217640dd44698b3e21241f2836184820b9653d89c084af03ec4e041bb90a2210c27c866910921d5412b81430d96167c1b0880b01b206ec2d482e5109d0d863ab88e885cb29bc13082e5047e157c603849e85cb09844cf8bcb052e17ec05e84690e5d06ee42488430b3e14942e582e50d96050c27c81910eaa1d5c422883f0a061ed406e882f0abe23a4405836103760a4c4cf825504b2213c2be88f507de0fe424d884a83770c04422883f06c218d423885290a5e06ec06088fb03f20a5c23486d28a0709246a042e5821201a4128856b03fe2a6a12bc4f90cd2212414481910eaa211441f878f036e167c370882f0ab2157c25f818904ae0c5414d82e509062c3c38c8b210d5a052c5b242e58a5e078428142578dda1bc435686f703c22d8a0c4c4bf0dc2027412b82e505ce0a5c28184830e3a1c6c34986b504660d141c381888a0714a4297814b1642275c6264257897e1b84149829b04ae23d43498b210e3a052c5b144f9909214941448755108a20fc42a864b00021e3c0db86e10b3e2b9c3b383390ba612d4417855f097e130c26ecbcb0cd9130e3538aef03c214aa25fc1f300ae14bc062829a896b1d9c1ee882e8963098446f813e88ab309c2b142a380e616b415141178aa2153c08b43ed89c6277a019c03308aa0fb2256c12d0981117e1e48217102910de10b83c8883311b41834417929a2002208c6570cd910161fa811f1469100e328864887730fbc5ec43b78b2a34b21b0c5e70c0a29bc427433d89f62a92182c30d060a248a19cc64d0fb10c4e20687bc861f123c31c430798760eec1de81db13b90bc61c5896085a7288447442c581f2196a161c10302c10b0624a82c10a021c4447a86f5023e0fd425842c1892a2604256811f1b5d0a861378d5481c30384324407b82fe01ea12fc0491b9d094e61e87ee83e3198c32887ec83bf10ac21185a907fd06de0db87d106e21e3a0dbc36f06da1e1a0c2c65106ea06dc1dd82e511dd05c610c8d3d000104fe1f885910ae104e62338d050bf5044e13b8c9c810f30ec388407b87420b141be40759166007e03a801f0772007c09c807500f60e0441e407b803e04e403a807b070a1f2203dc13f00ea007c43c88a70f02201c06a807b069e05c446381f501022aa43f4859f15ce246c5a486e118960c0c04385d10bb2) (ReplayFast.packedGroup 6 0x16062c0811a8c0f25cc08d4605931a046a2ffcc67023516fe62e811a8b67315408d45b18cd6046a2d6c5bf023516ae53c811a8b532f9c08d45838c16046a2bfca23023515f62b48a428af7245408d4573943a046a13dc27b023509fe13f811a84eb09d408d427184e2046a13ec27d02350fe61fc811a8a17181c08d44bd8bfe046a13bc27702350ffe2d5811a87fb16b408d42878ad216ca142c5a902350a0e2b4875c846f15a414241c78ad20a0a0b1c569050d02be2c1811a815b15f408d40a58af6046a026c57f0235012e302811a809315a41ff40478ad2183a01ec5690b61003e2b483fc801b239408d4005815e02b4052892d00960134024803d0ede001400f873f099212f4279851514361e0a002c03d0ede012c05280490eae011c334800506e608dc279889c800b003c002800d1256171c27986b4808f1dbc00780050092003439b8515046d00f60078005001a071c3da801f0e7e15cc1a788d5007a1ce45b780470092012c1078160807b012c01e8d8f0ec100f600f873f009a011c3ad8765007a003c002800d099a058c39c8175070a1dec51c848b17f9058e39f8047001e01245b7816284431bec1c341c78ae60ed40e3800f000a003439c86a71a960da437089d701f60882268c5d304bf283422a42218c3e15ca0e3cb150e7e012c02380490436058449480ef137e1d82025c5730096011c0e3822106ce196c3a34221801e0014006875909a2097c11080ef13ae1dbc26589bd0ec108860078005001a203c26886ad07b21d642858143009a011c3ad8765009205841a681d7047a14bc295833908e2110c27983dd07ca08dc3b089d709ea109407a87110b0a198420a41c789a2003c00680050eb2203c28587b5123a13cc0e384a101de02b40c880a50442011c02481608d6b013464341c7809a012424a81c68d5b003c00680050eb2203c285804d00921ab43da89cb1b5a1dba356c00f001a00143ac8a37001e003400287590a16012c023875b0eca00f439489330e8e167c3b384a501ea03f4417450b801e003400284d10e721a9c2b9834f11aa003c002800d101e1ed43ac84d102861c5435a835506a6142c5e886df00461bb2285c6ad001e001400687590e72134412f89cb0ede142c2658a2d0ec230bc3a346ed87ca129236fc005001a003c39c85730eb61d9437684a109321b7a376c005001a003c39c85730eb61d9406f86df91f61d1c516850a8d6b15cc3ad803d18f11ab6002800d001e1ce46de84d08d4f083402380490212058205ec293017a0a5a330c5730eb600f4351869304b20a4c14b80bd00b9134605680a5015e15cc330833f145e003c002800d09a21cdc6a58759003e0e3c3ab44d18cc21904337804909a213cc11b4661801e0014006880f0cc213443b7804d009227c42954661801e352c2b98005001a203c0fa875703e61d6c3b287590cc21d1c2cf867395ce2b0a330c0470096196e499874a89a3097c25384d084bf097c58f876e84bf02bc05680a504be24b232ac92b12961ce212fc00f04be352c002800d101e15cc1b482c513ae007c07980fb0c3f27a42b9875b007a0d0419f89750bf71a4c37c83868bcb174c30d425f801e00340028759101e011c024816904be075c077804d0092275c53b852a8ae732dc3a742c7802a0b1a23fc64f0e210c3623f830d0c4114fe19189488a77083403984cb02d5147e1c88d3c8833132c51f440790f60f221dfc2f103d70f2419a8814828f123c05485af0c72326c389411b83d61f0c0a3884f0a7e0d342f28147109e14ec08d88c103d61f0c107853f0ae6377440041eb9196051c42783bf03d61f8a1dfc147109e0e1445783bf154d05d61c284188237051c427877510da226c08d881d1b9a232c20388c90a3e1f8c18588af0b4a174c482833902ea2df464085cf0c42190423a88f50be7037c1aa453b828e14ec427451f9002092c20388c9069a22bc0778618880f14942f28147109e1ddc2f983850f86200429f834d115e147c203801f02fe23343d083a11a5e19522f9c8010be6232c0a3884f0236373444d886d0eea22bc00f86630f4219343278a3918ea0f8c4438c0902ce1f8c6e28303124517ce0a3884f023637341dd45e5828e213c50388368b9f193c32f45c98056036a2e3c6570cdd11de2fc873509ee13fc23b852f03e61a722d1c11903b205322c8c70f0cd915de1c18a30828f232c4578591028e167c3f184f9077f03bc5548800828f046c40e83bf06d215dc3e185a301de0d3411e8a550b8e0d641a98111028e0cfc14b88371a9210522e3c49f0b4603ec2c8886d0eea171c4668a830cda0ce42e9855905da17e43248beb0e59171e2c88777072e258454781748b470da4370859110da1ddc4eb84a1094a22e4323849707c60f741f2835506a6221c08882550b461f8c2da88cd0732229418e8c1300e219d43b582a48b6b2a0c33683390ba637a22d1c3690c8e0d4c44d886d0eea09642d14577877e046c40e889b01f216d43f1859f0aee02e42e345b5877e03e408d881d06d215dc25084a50c8e0f741a9888704aa01c4499880089f3197c2ae84a4877f1ddc3d084f90b2216d43e183bf08be028441b45778eee20542bb45b58b2213e43d0820d077e0f222c8c6510c9620dc1c788cc89f313e41e387770b2223341c78a8f106e19440ba45918a4a046c40e88cb115e)) (q (ReplayFast.packedGroup 6 0x206c426807d0f821dcc2b2c8ad0f3e007c25587ff00fa213419587c101661f8404f8a331506172c1c8839301c912ae3ff807d109a0cac3e080d505e22ee42558565035606cc0c184ea8acb1ffc29fc0850e8d12ae3ff80d50bba02444d881ab04a205fc4074199915a1e7c3ff807d003e213419587c10cfa1dfa03ec07d07060e1441a884d10ca1ffc03e8385109a0cac1c18835118a22b4308846b01661f8432581990b26197c2e585e90956050c05081ed1036203c2a7869f04c229bc08185f5069a08f43a3870d133e0a5c05c831500ba1a9437844ab918a02cc3f08593112e21a43b8879f01f22c542528447089f12843218b21094a0ce41ee873b0d760f0e12d87051735066632588ad0c2221a43b3833903321e7c07c8b1516422d3404e859083331ffc03e8385109a0cac1c18835115a231432580b30396197c2e585e90fc2225c434877103da203c06e810307161e0c3a38199110a26f407e84b4833301f41c2884d069a1ffc19580a1115a02cc20082850af20fbc2d68985018e1254527407d90f601f445640cd88d602cc3f0839f134a206a03ec07d0f3e226c20088c508d602cc3f0889710d21dc45538a390cce30ec33180fd01ea111c32686bb11ea072c2af86a1109e21341e1805d052e095412d857280fb1ffc07c801f109a28c419588c70956033411e838f106a194433285cb00fa0b82066c46b01f212ac2c289d7116e28c4463801f109a02cc3f0889710d227041f183e507ba221435381991342079459085d10d5201fa03eca31118e19f43ff832b00fa0664142804b0c6e0334227419988d628c4463867d01661f840cc81d70eca211c40d44ab918a007c4268a31118e19f43ff832b01661f8444b88690ee2072c4eb88b70956012c2d5851b089a31da255c54f094a159422385cb0ba21cec319825b152911ae05987e10ffe23141b8836d06ce1e7c426881b014210e61c9831881432134050851f1291028605988c5109a1ffc0e583950fee231c32580a1069a0924128880f115a04ac3ae83c702c20594027806f110a133c1ee846b0871028608487c10712028441a40b38ffe02cc37687c110b61e7c45288c506d20dbc40d884d04960d3425583230eea0a7c443853f0c561dda452c8c510b61e7c37680b306d2206c13784aa862f0c9418b80b6913b3464553400d8fc60032376c6ed10b71ffc55480ef115a26f444281670c32230a376c0b30f3e1bb440d836911891bb646280b30f3e0dbc4268389129620d2059c0b311861bb43e0885b106a21b61c18ba081671ffc125889d015221b4059884d0cfa216c37687ff0646213c3b684c3019231a244ec86d01661d4c426444f889e124a436c8c710b620d437685770f81216e059884d0ffe0c8c1258aa901de22b41c58747014e21b41e4838f0d061ee442d486d816621343ff832304961d1c06482e10b9621b2376c7ff03221bb441a80d5095712ac3ff46ed8ca22d443cf87ff016621340c888690ee22aa40778bb9115a089444e82a9047224cc0278153029e2c840dc8111129e206c19f811506f21bb41d6489d8ffe092c5548191177208ec12a826f19f2206a443c76f034e2a620d8c1b10e9606b2059c89d1186221c3cf8b5701652276443879f0ffe2d5c0b388ad113731d4442489580da335a449c5af1929221e00f88ac90f728c4463485d8b5e2172437c24704e20ffc632408d84e20232436c65f0c9621961c788c690bb0cbc3a344c380120044261485b937a2212358c2170d61213e3bd82170ea5211e1c78845934a0cfc41a4607872e16cc190860690830a142bc483785ea1d72416c9771b4a0582414c27714421d72413c7c10e8e08440428827105206ac47584e114d120a63e080d51771209e3e08747010a03541088bb9036520761b28bde902b0fe42564813852609546c3835c9003012c33c47f98b0a16242d547f78a3e1d923f1c06d0eb91ade12a835288fb11f435b47db84ee046a3ecc12f016d08161f783f91a4622ea0c5c40708be081418c414980220aec06a818a800b00140a4451f800a147a203c005080d0efe00283be83d700140f5452d800a14b20b8c00502e10bc600282f08f87001469742d3800a0b4a3ddc0051919117e002845e81cb00140724179800a05e23dcc00519251e860028dd48f2f001451d4783800a34f2003c005000d0c76002831c8eff0014551477b800a2a3a3bbc00514811dd6002898a8ee700144bc4607800a181a3b7c00512c11db60028956863f001418f476b800a24fa3b2c00512790c66002831887ab00141ea443b800a10ea21ec00508791d86002887a88630014218475d800a24423adc005121d1d5e00288a88ea70014452474f800a2252190c00506411d2e00288468e8f001440a40b7800a02da39fc3f316d11cee5738b210dc223d239ac5d311611cae0028457011605ec18c88ea808301044c3420190161eb4100881e8c07007c3ac45698b5e123c301456593f61992002c0050efd051e2b48146854715a42b2411b8546046a046c08d0235194e2b48652882f15a420b4727962e046a38ec5690ed5044e089811a8e272cac08d47079326046a37bcdf102351b7e60d811a824715a409145798af2046a35acc8f02351ab6490811a8d4f263c08d466b9a06046a330c9fd0235196e420811a8c3f33ac08d460f92e2046a305cced0235) (ReplayFast.packedGroup 6 0x2cc3684711816633d2378c0b315a51bb60598ca68da702cc53a46bb81662792359c0b319891abe0598ca28d5302cc47d46a581662b0a34ec0b31245175605985d48d3302cc5cf442d816610b2346c0b30d191a5e05986968d1302cc35d468381661c5a33fc0b30d39178e05986b28ac702cc35740a38166028a28ec0b30e2113960598698890f02cc578447381662162233c0b31355119611a81c688c72bec4014439843a1d72201c36717bd0eb632283510ae10b1e246842284f3047468b42398166167c4fd83390ece1cea0d0c0d50eee0e4c3ae808505b20af42ef843308ae06820fec773022f10e41e4409d820a04340848461012a1ed412481170fa2214c0db81bb0139053e28a8800813b03bc3c7859f15ce06443aa883f01aa2094163880b044a053c11c809d03fa095413e854f18d60edc60384a083fb089441f878f0eaa0644077835d022205340fe86d30dc21a4a11cc0b301de1e3c2cf81910eaa20fc06a8825058e202c0a78651047208ec1ae82a90222053459e89f3175908e6059878f0b3e2b9c06a88250ca2089441f8755047209f413c854f068e1a3c35781b5016e021416f85cb1901053e02b814f02a6044406089ed06b90b1e059859f0ca2089419f8ae717fe2af45908aeb167a030402b814f0532045412a83ad1a2608ea0d0c18f035d045e04a810908c2045c16385cb020a04343da82490ba624c44288a97128a0b8416d81a1010a06a415a84e50a3a02da163c117012a04242308105021a1ed406a882501de212c4f5880b067e125425185590805045e08480950f1e1184082810d0f6a03bc429846301aa20943288289044a20fc3aa8597058e214c231859701aa2094112827101661944144883f0eaa2c8463f8cfb0ece0f9442183fd0a1a212c08b83470592158a231c85108c62a0c42a446381aa209432888530512089441f8755011a1624163c54f131231fc1a38025059102560848461012a172c084801f021a04143c980d513ee1e3204ac109003e0434082879301aa1e3404a83810ca20b1c19389990f450b1e00f81090f0e366404a8301021a04143c980d50bc61e3204ac109003e0434082879301aa092411587a705b60b844d882b5057a06a4163809501c911863c4801f0fdd106e246821d00010a2e123826f197e1d7418e8071053902ce14580b311450a2e45184671146223c2318461051611cc43e428b8d12121c5d5828b050a19fc43e428b911e1194231828b07d200b434184c708351a0e447846508c610a41fc841a85171a0c229863100960a2a344cbab0915121e33f887d1756122c142888f08ca121c343c3f9098e108233fc8a30cfe223a341c8a317561a0c233c467113d1a0e2d6828b8516229a059c5890165119e23384610ba6165c30d40b38a9e02ca340c48b0c7519fe231846108e7167423940ad859602b233dc0b70642142c31c418587020612183c385060d19ce1b289e882f3029c0bc446b8b5e11aa317c4cb102905c605481708a4b149434145b58a4a1a1a267c525099d135629284d489d71494275454b8a4a1a22249c52509251486292852089db149427640018a9600022a2c545000115262a480008a8f151c00045438a8600022a6c54d0001086610c8000843b0874000420384060002103c2070001082610480008a23144400044e789ce000210dc21b000113262648000898f131c00044cd899a0002248c4910001123624680008917122c00045378a6e0002299c5330001145e28b80008a33146400045138a26000228ac515000114d629a800089d313a400045ad8cf60002107c20f0001084e10980008a6314c400045918d02000229cc539000115ce33f8000842b0854000450d87f2013225ac5a7176d11ce1ee840888d70cc450b40b388c6119c2b640a188e614ba03ec3810c5d0006462800101661f8446185a5096a1f0400088c30ba622b4050884d003e1e7c3ff807d106a03546d280b30fc2225c43487710cbe18f42378561047a0f641ee83e3110a11ac06e880f0116265a25ac0011186028442684ab8ba611fe1c28666814301f441a80a110c911ae2e98b7d120a0ce432f869308fd066668c8618819b1d8416c40a18002327c461407d80022ecc461400180022134066819900fa1f04000884d0286336446381090ffe03541d183a10eae1f0c692880f04a2018454d40018002066403e87c10ffe0cac1da846b01660424427834d014207b446382491036209c539864b106a0cfc3898355050a044403c882c800323140cc807d0f8222b423580b30fc21ffc00083b5065602844138845103500064268001019b281c41a400181661f842c980010ffe225c4348771073e206c2a7869f0eae03343658641068612d444241cb87760ef41818de4833323142558835033201f4456879f003e21343e0861108d602cc3f088690ee2072c0eb876f05c614344638b230ae611ac05987e1112e21a40a98057159e0e4440d45738ca2167c5998c410e5a0ce42fc866c8acb2c8c4dc80f30969143600f83971099072e45684ab106a1e7c00f884d01661f8444b88690a1a231c1ca8753103602e419f81cb0ce5143625588350ca206643cf846b01661f8444b88690ee2159440d8a83143633e455e85d90b6a136c28644ab915a1e7c00f84aa8333231405987e108d6066446388ad0f3e007c255883517be))) (q (q (ReplayFast.packedGroup 6 0x2344426811b04e22f24637816b02e202da08dc8d30b2e23442c4858500e6046c1528cab063e040c637484d84ea256a422c4cb139622fa41bc8b5106b127c25280ef141a2952417c59d1775205645a83dd100e22d42e08aa88dcb040c0958836826b04ac0808d5b026a02da243c563090e1b9426d8b8c8f33084c05b4771841e05aa2c1c51310010cce3b0852e828f0ccc0a344b5873e20c2219c4f3123a1452001c0030ff50f861b1817486ab0e643a9831d027708741e440558eba08740024003827620c4001805503fa205202ac05510910cee3288d62834f092c13b83ff064e0a7a02ac13b0825000e40b81a30e6a04ec4188b550656000c0d185cb0d022e72001c003116604ec418833f04961f741b389a4800704ec4188a071092000c45981a30b960d9c3b840038346174c09d88310f320e0c3de833f10c2068c503884906a619442e588b1065610cc2ec85d107fe1f7455e825900060de415482af05ba1ba43728091085a1cb426b85f910ce19b42c188b4800704ec418833f116621843b481a3140e21240d383531162172c328832b08660ffc3ee8259157a0a1444085d106aa06f4071805500061ccc2fc866d116a012c42786370f3611c421784b5081e0fdc1f0833a8007028c001824107c20a6c062840e8f3304ec4a88830886718cc2d585e70cda22d20d3c8b30346172c2c28597116210cc0d38d268eef08743a947718fba092c19183c90d030b8416d80c90ad5069e195824b15520b845ce802f0192069c0494575821226da2b5c1c90d010be617c82dc886716746938881064e276a206c277134d079e219843f0bbd07161fc8a48834704ec5da8830827704ec45a8a8303ce1ef40d18849038a062c3cd813b116a172c325832b076219b40f485e714e10ec61c687470cda12442f3884683cf068c42481c5027622d432580d519aa197c2e582f1071a0e2c2b58d250eb1071639a813b1781068e09d88b5034606c639a8a82834704ec45a88630c9608ac0d887bd01aa3354518865f0346172c3ac856b0116071460541b190c60dbc1c289cc82770ec445981b110020e8c3ab838f073e1d3c424881706c604ec3de8385081a1f7412583bd03ae079c0f7879b092201b42a4834d053a266c141837c881b0e141b18975134904ee1c7884907460e7c3ab83a101aa04ec66a877104a21d646928213041620b43cd43b1916622c41d183a10eae0e3c1cf8849102e0d8c1d887bd01aa021409d8cd5077a0eec0eb830106161034692837b082a0b621d8c8b1073e205c1c7884911660d8c3b48861071e05d442441b18eee06c441783b10a2605243ab840d0f7a19dc1cf8817106a1e6442441b1906a21241d8853703621ef41c281d70eee1d2c45982190f360dbc1de43b1906a21243bb81d50aea21140eb837d073e0adc40b88b306c60ec43cd87c31b221ef2423c74f0c6d10362068a62908b20d43bb81d50aea0e7c40b837d05760adc42488b306c60ec43cd81ed0eb2040c6928d930f790ec66c9882d07621ef22bac849116a148443184df036208ac2ba87bc8413082410e80b6906b0e3c417cbdb11691dde2798777143622d23bbc6770eee1d5a237c5d30cbe18f42374777873e205c2718149071e0dec42487770f7a1e6645983630ed221841c281751162364c53381850f311dde0d8817f010a1d6412882df1572115c19284eb0fba1ddc059482d86de24020d1c17f076104ee1f4818302fe04ec0a181090ff603540d88085145a1d643ee825100c200ec059845109d504ee09d81a309df06c43fd43e98ff60ec61f483b101aa103409d8143045622d43ab8085041606aa1f4c3b101aa0e741cf839b116a02dc042840d155206ac3ee81d70426325c45889171156384c3ac8c610ad50ec61c0883082770e043fd883101aa04ec0bf8b290eb104ee1c088310ff603541be82b7027602dc3a581d1035603b46b8413b870220c43fd83b506fa0adc0d880d50f36205c0538085076206ac0eb875b0426033c29584f3105a1d6409d825105c200ec2e5845707d2197c2778641085e22aa416c38110620d8c076811106aa20b432087350cbd20b61b187fb105a172c6128354905b0e843ab879b06c602143a78d2505c2075c1ac83c102a20a3412587dc904f122c214481b8922000240ac94b0f791e6624886368dab0e0c47941858bba176c433407d80fa0ef406081848d030bdc05b44538b5e1a020d8c0d5081a06c440786d50eb209443cc808b02f620543ad82e105b2114c15b896f019e02da40ac86b0eb60b62407c0d5035a06cc0bf8d708d9f084436741b1830606c23ffc50b0c691f86037875c8f83138c2904703842a1d92016c48b050a131c1fc867b0d0e15342148a47005919ee2c8821d041219ea1f3c3e70e0614723cfc5150b5a2e2a3bbc0d5032a180c128877081671e6c27484e70ff636f40598413940e20c2059c867051203540ca886b1166336c1158759034a22d412882df073e0e842e585c30502262405980a5015e104c1f4477181aa10341a640b390ce08ac3cd88b5021227dc41880d5032a336c3ac8757034a018401d40878166021a0e5c0b3039515960598564889f02cc2274477816611da0bac0b302e90b0605982c0860b02cc182476181662c3a0c2c0b303090c1e05983068e7702cc4174717816623d204cc0b30131015605980548da3) (ReplayFast.packedGroup 6 0x77a163c36d113105a605b8ccf04320b1c6dc816886970d6c17d80b7199e17b2152c9a702e20bec667427387ba088c45f85c11979088e68c8938831b234c0c68223099222fc24a8d1913fd088e0ad88d2831b2234266815b86da35046a7415791a61fa42cf836d02ba08f40c6888d081a055c4c485cb02b609cc1a582a482b7013c667841d083e0a6c180830b11a20bfc31a4157911a132c45f84cd02ae088c667815b04fe0d72111c88d047a21e411188d1050a0a94088812b146a0fbc3358d888447167c1b68d3f06161734219881302c213d408882230a391036139840c8867075c64b440d8696260a139c12b1aa1063611e84b311a5055e0ab8e17179105760a1822b074e0e746c1413580e61334413400d8a3e0574265800d001e1032006c51f001a273c13981030269003628f8133098a0754006894f031a1d6421d84330a421ce466b81091ab5063628f81330b0e36040c645878a3e09cc4d3418d8a3e04cc262800d000a063400186750b690636219851f031a161c02c87c90c5b0e7c4a887ae8867063428f805902661314219811a82bb147c4e386550a3e18b40998cbd02ba253c6bd83d68cab147c0858cbc8c5b147c099816900e601b44d3827304ee195405b400d8a3e04cc26489a704e609dc3168891016e003432ac1d5001e2a1a316c06d0bdb08640b4418d8a3e161c099894f000a284465e8849099631d44214135997a1324099813501da332c0e684e30f820e7c0c645878266253c002858714222b7a2c3c1430456046c1cf8cac8af70f642c3854f1885147e3fe851f145a1efc1cf894b106505f6085808302f915a61fd857a8a3f00144258121117d121e00288430286121c28f80051086050c115888d19ae04ac0078d7b020605840eb8219099e2b1c665451f8a3e239c2b4888d112a00f415387f50bcb0e9c18b4569800a210c28f88891c2a220228fc8e70a3e0d34085871f04de357a28fc0051086050c243c06d19ae08ac446443d80ce2fda002c6e51afe00121f8c289000a1b946a64155924e222a006c073099a05a2002c00d0a3e0012006c00d0bca121c13985ed04de0e545e4400d801a179424382730bda09543168655022204bc0aa831d054e161421e83f10dc510f624382730caa04bc05b85e50bda04ac316826f04aa003408584a700920f5421e843b08621c7c2b48aab170919562f2848704e61e0c32d462d8cd2121c13987830bca1954316865b8fc605a232ac5e5090e09cc2f6878304de00343f1816918e204ac09980b70092220c3a18ce7006e108c292848c8c5b003420085e5090e09cc2f6878304de04ac097813302aa0c7405b8743054e00bc483862d007917b63c186b10fb20592243c3c5090d17ae2c888ce8bcb00342f28591099a0f143ae806d007a0a9a2f2c5e50a3e0cc43ae838900da0a74153826f06b618b40b08a3d005e1b946a086548bcb0e5429244a99166275c45e400d84ee1e5c00684878fc60a72006c797001a09dc3ae80a90dca091c12789a7072a10f4306865a840f086410380b6876308642468000820304043ab83a10746082c692422f8916153208fc11f0f0a0da442f87bd003e1eac541811d155a1ec432587af0b96174c3e285910761047e42f811f06c60d9c3d887a9043608bc077810b090e133403981690222217c3de8a3512720fbc1ec8449102a108c2c283fd0f8a11c42f685e4890f03bc3de89bf0f6d0b062668a84845f2aa43d5411f823e1ec4090c1430455047e325874110be086c42d87c510ba0cfc5568cf90b8e104457f8b2f0222048408f84a90f5617ac32481ed045e1ef42438baf01720b040b081651552133403c485d90be086c42d87c50c961ebc3a087b3143619b428385011b5602e43a342c18e821ecc077810b020624e439c8225137e0f94160485b8b222e743d544418b3e192c3b384410e7521662458630837706ec3d840c3818614aa2fcc5b70bf1030e0618528909b0c2458840558b220152422caa90496130c137894f02aa04bc6aa473f8e8e286c3368353017216dc1768aee88cf047408c84e508ce1bd439f483797d638041a9811504b21a3a3b1c339032a1764118c51d0e2e09c4118863d84b20d4a1c6c0fd17d109c634986f1047e0d0412c8232832b0ce45be865f0c7a158434f83e30e2d033606a8271086a10fc15f81950e6e022c12880cc84e30ed4138437b84822ba2138c0d510aa1d1c042838b0ede0e3418c827106f605fc0c187370ec6334a138c0d5010206aa08dc11b0f4e09c43bac01f116909c61388855106e1dd41c4883d0ca221141a6808104de1d741e2829d018e278c32f48458496201a41bc855106e0e24138483787be1f22138c2711169184e4c4899519010f7e4a5883c84e3046c3d383df07ba223400f86130f9209c44038d31155109c642a85cb0ba6201c49888d104960b6c55485af18ca020414182708c27046c3d3801f10aa03e44a58c81107a174c40388d1049621721efc3df094916ee2cb85d318fd102607c84a4838316445ce40ab87e2153c1ee80ab146a33042b6858b12fe10240e082ed0b76184c09c477182121dc240ac5af091610aa08dc8b502360f941f18339102a2aa4403481590f21e040778bc91642128411284990e2d05c620c813302e10a960b0817182e2224208dc815111a22d441b884500e6161446985890b2e)) (q (ReplayFast.packedGroup 6 0x1a92018c14308c216443fe88050b3e1fc43a484a5089e00b44f3401d900a00ac3f58369003a17643f8814308c2201c3a480310fda2ffc55e869d01721d4a018c143071e118200ec807003a174c401401d8f9617643f8851d028611842e58331003a0ffc2d5401d900a050c23087cb06621fe433e801d0b5e13f200ec54f100a00ac3f5814308c21f2c19886dd0dea18cc31d85e708e215bc2b6826500620f74386840f003a090a018c9d707e500ae01587f5100a16740c4803100561fd40cc823d0ff6094c0a387cb00aa34444014147900a051c403825307121fb432b802b0fea19b43c48031072208240cc823d06e2354c18083c90b22200c30a8a82831300c401587fb04e60cda0a3c39504a500c61298031072a201a09bc94b0fd9034e2d3837116d500c601880d3022206643fd8289082a04dc6b440d384a60e243f6865700560d744b387fd0062001413b84d5001e1302018c02b0fea066411e87fb185e1f2a015c1890332094c4028391072600ac018813d0f1207141b887cb082a034c1238147139d0716129839107260624018813d0f12129c1ca880707121fb432b875d01721fec1a7866d0cde2cdc27981c503ae08443d580f9029a1b8408887110bea183a0e2c25307220e4c0c4802b006204f41ca880707121fb432b875d03320f240e2833508c504f63c181c68063094c1ca8807071200c43f6402b8312094c1ca880707121fb4015803196061ff2015c253078e0e5440383890fda195c40281890eba0e4c1c88199038e00ac0e28afb1006123c01882d3027a01c42d78a210a9e00cc4d984248063094c1c488050f120f141e3875d072206643e584650062027c1b889cf06ba036c6008111009e30d460641c58f12094c1ca880707121fb432b88050eba02e411e87fb0fe21d2406987cb06e219b43378b370dc213dc2cf8ae71796139405185630d261ccc2ea85f916f900ae129839107260f1c0e38789072a0e240c488050056034c0e287ca8057094c1e3802b07220e4c0e383c5072a201c1c487ed0cae1d740c48afb1006123c06d80310b5e00cc2154031833200c41298395100e0e243f687fb0f12195c40283910fe21d243e58465013e164c4e784590e5213ac11284d70dc21d9c57382f386721c5a015c25307220e4c0e38789072a201c1c487ed0cae20140c4875d0172066411e87fb0fe21d2401580710f9607141b884650b26273c39482250cda2cdc3708ae70d262f2c27241c7999e10620e2c3f90286027c0e28521097506260cc823d04a60e541c488070fda195c0c4859110062bec069846f0f950626129875d0312131c20d84f304a60e5440383890b8e1fb20a3c253072a201c1c487ed0cae1d741c88afb038e051c40141898ffa094c1c8839304120624401859105ed06261298395100e1fc43a4864b03121d720ccc19904a60e5440383890fda1d7410885770f5506661298393072a201c17983890fda195c3ae80b90fe21d240cc831d07920c84401866f0cda2cdc27b8daa863b094c1ca880707121fb432b875d01721fec3f887490a4a0d340778aa70cbe0e0c2e885d90f5619bc33684a5021a2bbc2f389e70e5217d42d4419984a61fec18e859103310c7612983930ff60f2419081998332200a17bc32107910bce12983890fda0d34082894b0f550b4e2c480d28593164422942c784aa25f413b425384a61fea161c27d050a1432145c4cd0695094e3f78059100e0e7c0f8c25303e109ce0ad89a70992042c081872904fa003c4e3426981721d72111c49509f616c20bcc389107501d613488d3044620ec3f3807504de05e4125880482f305e451842238712088a134c395044505e61c182f2827b1d741e380d1891e05e203ac8b30fce088c03a8d4d139e22f411e80d106ba1d740888c451116288465088ce80eb1f9c03a817d053a09a41a68ae30052043c4e7813c84d3088c3f3807502fa002414e829f051601dc06780c7100a00444228c1305c218ac0d0407582fa1e9403a80d10fce09a41ca88d284d30cc4467830104d1088e0be811380ea1e92068c17d0f4a034403ac07510a5034e13b83fd07261d7418e8a1e81a305f43f38113100a1d74308832304ee02a44e4835d072a088c4e787f312d6091434880cf018e034c30680af097212dc17080d10bbe149422b8544844709dc09e8aa882271f9c46783ff04ee32fc18f829f1a9a273c111885310c6234c08982d307f5088e1ff88290ad104d62d7813482fb05f440241df806e05aa0bec7e703be088c3f9824d04e60a940be88ce854b0c9c449417d83be1fcc12682730fb60fc4429886311a6335c2bd817c84e7222c1268067001a09cc14e8255198209da139c3f110a6218c2f288d284471f9c139800d094e0fc4429886311a6088c66b821900da133c6bd42738fce092c3f383f110a6218c469839f04460e943e187c71166003424a883b094e21fc13b83a701ba1df443a87b9119e153c254865101fa328432483450591088e0ef83f110a6218c46982230256335c03682c283bf0fc4429886311a622540ef422383da1fca0efc01104de25ac66b418d8e4e012c14283fb015d055e0ab88b482b7132465e41578fd2234c0ab815b02ba1fa40ab818d11a609cc44682a5117e088c1ec8169054a0d2c17b839b107a077c034887f04761cda0efc7710f920dfc16388d10916) (ReplayFast.packedGroup 6 0x3012230c67f0e410d562b98354809b0fe4026860504aa179c4ae445984561e3a224c3f90975110624582850cf501f619f8363070201f221dca610039053e2d6814e88670a14302443187463492214c3e3146e1d9a20ec18712c602da20cc62105d2186a1adc48b06b5102e27f8a090cfd02962cf80a486570a2402c8d2685ab19f4303428f823a310416a40a5883a166c467840b11a6218c429801d0b42222c147858504c2095419580a50f4a10a420c40a5973a1e0c28580a488532a2c41d4427944a1fca195c01d11a6218c429818b0f4a187c1958427091618ec2ee8ac5081e1f1c459802d0c2d109e4698255003a218c429818b084e1e9220ec40b11a6166c467886310a6164420e864b10ea09740218a830e8e17442ec80b915de19ba213c8b3067a106220fcd9b069a366c2f482e1005e1fca01ac091006a04146ab4035865626c404880d50fe61eec01a84850e5606aa20ec40b11a6166c46785a11116161443188531076164413082550a1a2c0c45e44198a1a22f220bc4bd1589103e10a84e7030614fc0d7440d802a002c00983d6881709842c282550b361c9c46743fd8f3a007c45543fb8d6e0a7a1f8c3ef15ed0efe218843b09d50dfe6778b29002d0d6e103800082e30e543f08170868b275c4e5802301fd049e283866e8083049c02086c50aae096c3848b9a866f1aa41ac431d8b420f7457382f68603016c2d08b0c85ef017c24f42f58ba613c2169c32b0039077e02d859915b611f420740d78852112421380d703bd0b0637081958b9e0652139c4bf0ec109b624582850d0d098e34182250d35097e20f807683ef078c0fb856284a7080c3cc424f80ea208211cc4c70a2a106c3a941bf83c206fa0f8c4cd043605aa0e7c36915ee0fcc41b8704838f184449885af0c6503160628760838b07dc2a041c39992380a0dfc119037e13fc0e1419b891618da00ec01d0ff506260e787c0828f186c17486ba80a70da42ce885f15de13dc336851d05da17d437a8d2106a60fdc1a086930d66014c205402b8672197c2ec8682803b00740778a0d005501ce326864f0a39017e3218499033100ae402805f0f96167c00e8a55093e201402f87cb0b3e11544f383dd07c60074011880500be1f2c2cf802b0fd6295403985d30ba215644018147031203cc07a80310f121eac325820d0ef6201a0c4c05f0f9600ac3f5825d04b2200c0c487f10e921a4c34d87170e5e1c2c32785f907ea19241a8866d146a201c35387fc828f06244f385d310060a142e583dd003a008c402805f0f96167c01587eb06ce295403983b50fe21d2403d8293052e02f418085ab100e11045188beb028e1a8407c805c831301cc1da880500561fac02f87cb06ce00743f8874904c2164c03d801b0a9e29bc0cc849d07c60624650899f131202f45e585d1062a1bbc3448beb04d9066670e873a831300ac3f5880500be1f2c1b3855f184a269200dc01b00420a5a03dc343127501ce402802b0fd6017c3e583670fde1fc43a4859f00e62f3c24f864309321a7c3b1407380be1f2c03d801f100a00ac3f583670672167c00e80730fe21d2401183e3026e197c5be86410c9e17cc38b4137893a008c2ac865d0062192407f83410d1501ee402802b0fd60d9c2cf801d0fe21d2461d89751472008c2f9876280e7201401587eb06ce00743f88749070a03f407a8c3b0b3e1d8a02fc01d100a00ac3f587f10e9204dc3f7846106c6017c0ba8385100628e41ec89e700e601ec266881480f70d8c47e405f88c21fbc00f828901de1eac1a6822b082a091c127880703e201ec0bf8ca50a4e10d43fe83a119fe272c3e184eb00bd04de00e80ef100a04dc2e981598b2e097a09bc3b505120074077880500561fac4018931026e1eac1a6823d082a05641df83c90fda1dbc19f86510afe153c20b849d0c91056606e87ab076a0074077880500561fac3f887490b2219f4403864b10be1ff433887f50b5e14ec3c4836901f6198c54185d90ba2051c0ac87ed19f21c4c2e3826509ee1c5a0acc64b0e7d051e01587eb0fe21d2419f83410bf504de1da893110060a2400e80ef01f21e240a38807026e117c1a68591082a217c3fe812d05ea1d1a0a3c01d01f21e24427880280bf0b044f3401d9902174c2e8801c80630d0c32c401d828e00743e5880500561fac2cf8be916421fc43a484a109321d8a00ec05f003a00ac3f5814716421fc45ac822b0fde1d2428e803110061e2427e86b708d5051e4028803003a1e2401587eb06ce0d8c3e587ef1262051c2c8821b0791051e402802b0fd60d9c3e5805f003a1e243f8874910be1ff45908b59094a128428e83d907ba0f942ac84990dea15743fa869307e61984132857080bf20144038803003a1e2401587eb0fe21d245908b59094a12844eb851d07b20f741f2855d0ab2191c24c87fd0dea1fd434983f300be0d4c2b883670cc21f2a02fc02b0fd6095412c82650f96012c2c040558b1225f2018c64706820d0c0ac84a2803b1744590814308c2007c2e580310f96174c4018931003a0b2427e401d8bb21fc42e98031100a00ac3f58369003a192c21686fd0d12007c3a484a50942198c1f2849900be1c5c0f481f3070e1abc1318cf88063174c3a487f1100a00ac3f583690bb2147437a880300aa00c44df811d04f2066a02ac59f06d22fa411c8aed0682)))) (q (q (q (ReplayFast.packedGroup 6 0x2b204ec09d0f61077e1ee81de88630e0465a401d88620072213c4270039107e20f801c806b00d400e440f881e007221ec43d00390a96152801c819b033400e4541908e00720c2c18500390406080801c8a7f335400e453b901e007217cc2f9003907f60fe801c8a731b3c00e41a3834600720c5c18b0039069e0d3801c8a6b1a0400e41ed83da00720a4c14900390c5e18b801c822f045c00e452d8c160072293c61f0039101e203801c8a4314b400e42a185420072072c0e50039147e66d801c85730ae400e416782ce0072287cd9b0039141e692801c89fb1b2c00e40d581aa0072278cb2d003912b6672801c893b272400e43f5952e00721f8ccb100390eb6634801c86ff2e7400e43618b7200721aec86b00390c6618c801c866f2abc00e432d95120072194c74f00390c9e535801c864b250c00e432392aa007218dc93300390216042801c8107020c00e42cd859a007215ac2b500390bde196801c85e70c6c00e42bf857e007215ec2bd00390b5e16b801c85770aec00e42e18646007216fc90300390b7616f801c85b70b7400e409181220072044c08900390a3e16d801c84a30b8400e424d91d60072124c5db003909162ee801c8473093400e4231848a00720fdc24900390686128801c828b0c9400e4129864e0072093c3290039046646780179162046400b408b934a345c0888ad90759005e03b87a3024e21440fd88d1000e1f941b688710ef2167c00e8129103e281c41c823902d21f1406a8101028a005c2e5825101160a3c6184169870a0e3455380f518761d8a0a2c20f01aa04040d0801709ce13a4128808b13522e12094c3a70472056c45d89cb07b20f7444484cd02d202a466b41278f4601dc093881f043600740f68389022e20e44a587c5021235043b58ce10aea04ac29c8982824f1e8c09388d10c961d9c00387e50b3e0d9c541801d03da04a41b080070fca21c43bc873b028a03740778ce1069904a62e887a3000e1f94438877907ca0f742ac8889006204a411841f1868218f2094c4cd003a07b410d849716421924077833f069a07c40b2883919c201bc094838b016d049e10d85730eda007203bc12710a21e8c00387e50b3e20d41ee888907ca10a44388779067200740f6807713ae2c8425088bb0a3a126434982f7156501de3d180070fca167c507801d03da20d41ee888907ca21c43bc80ef069a338406e82f711760bcc03b881f18760d9c3b142f7800e1f940b8862f099612b41f8881e80ef127406e80070fca21c43bc82f3103e0d9c09b80770bc22362179c39510be2342093c7a3000e1f94438877903f60db4468812704720074043838507021f1441c80d50202005c00c825101160bdc147c3d907ba00ec0348888810f0ce42148c750cce28e461c8c3b010e1d842af83e50d121a8c29781f700ba0c0c14d423981de04244fd8a14824f001c2cf87e4823322c400f88510232207c09387c5072a007c42888d10aee08e2093c0070fca22c400f88510232207c00e859f15ce21c43bc81fd072a2344292864b0ece049c0778cef1642089437082f2824f214410a864b003a07f400387e50b3e0dc43bc834d0ed608f412481ab03660dfc29c853501d6175c1ae88bb04aa049c05e82930cda0ba40514239871220e2102c5930d121c5c377825b0ade02f41498bcb0629051602f84a2823322c400387e510e21de40a2831d0ef221c400387e506e209842c98d2114de269446f8359068215c408e811907e6118c38282e90d1e007c5918b710182028a0d0c1a11bc505160a280070fca08e446888b106e221c43bc828f1112092c10288bb098e2f6c25d4145847222c40a2828f1111051646881450942191c1fa414590be22ec370864b000e1f941b88b3510e203ec19b8111028a14ac279860e866f342c19b428f800e1f9414788b0897b03cc5094239800e1f94458823911120a3e4388779063908e600f8851000e1f941b888710ef2100412588bb051e08e41fac6e1000e1f941b888710ef2167c573842905821cec2af84bf0d4908e62b98238851f214419f838f1071092e08e8673146a0d041a183f5051e1c1450c80510d1d01de00387e510e21de42cf83e50ec5001e43888cf000e1f1403b824b0f4613c425e88510712207c1b488b101f232042d189d716b22c844fd835511a20ce45a644bd849612f2278c0070f8a233c12587a303d201dc14488b1003e03e44288389103e0da460f44cf82061076262834c849701dc00e824b03da10741a681e70206052400b441d80ee092c0f6834d0206005c15d81490bd20df4192841c898b092c00e43fb8bd2007203bc839000e252c3e2400789721e8c26284cf11a2192c1fd8525000e304c03b875b0ad6007432f824b153d0fee10a80771bfe00720d0c0d519dd01de46784cf076a12e43d18839003a24c4554824b19de04140868c8b03420ecc40f8a7303a207541b4833f13d233e41fd88bb04aa334403b8932899f12e43d188b1003e21441c788390ca21d4c32f85cb003a092c2dc44bd897a1e8a262c851097b007c45844b9945a007225bc6f700390ade15b801c85b30b6400e44a9901600343e843d393ae2c842508ac10d8a1b0c2f187250a1e030a1e7c3cf07a615c2242c49715821b1c341447d843607060e0801c8147028c5ee446b8e0a1c2c347867f00362bb2231c3b716e2) (ReplayFast.packedGroup 6 0xdc41b387b10f0a1eb43ae80a9014e0e543e4864b0fee164405d87b712ce04f43df407b8f8e167c03d87c500461ecc3a080890382075c10d821d08821e143a987b70f92192c2b240898f8e01ec19c84290b3e1f1401187b301121f243258a8317aa20d42af85510cd902ee3e3859f011f0f7441a408980461ecc3a0884f05aa1e1418e87b680f71f1401187b100b21f2402580bb011e149c09284ed00f62b2c3ab8039848a0bdc24480890c6a1174128828500720faa03dc7c50f621f1c01180590f92167c05d808f024a0ce4214801f0f0a03fc3d684310f661d0426b851d085a1a2437a86e90e661c542fb807b07ee04dc0fb8a5b078214bc5e8876106b20a3456d413786060974177829304520aca03dc51d0d7a007c46d89d7068a1a7412e807a824b149c02585ad10021d5c289843b159502ee3e387c5004601643e4804b003e1e143d98741010e16b453383bb06060c2436881cb13021efc28d879f01762a0456540bb8b5a132428a89910a8d021e2cf801f010d0176130836d0b262dc414c836d134a2fac36086a10686345c00f83c1017606e402e84b10249048e094845280471f1c011861281ff04841cf87c880ef057414589a6804701dc3d8801f0f0a1f1c011808f01fe1ea41b680770f62007c3c28023011e03fc3d487c70f661d0402c812302961f22091c5930cba153c34f80310ec6066409b8b2081ff172c091402380ee1ec402c87c9003e1e143d9819b0cc628e432086510c9e193455384470f5e1a5c011839f0d7e174c07f87ad0f8a037c1ab8c7504c21edc0b387a883371f1c1b1862d0f59052e1cf87ac824713141a685d303da040c3e2873902520fea08fc3870dfe1a0a03bc11f150601da08fc11f0ba61f1208fc7c7023e1e1430885cb00ee0ed43d987410b12153c2e885d905a6048c20e834d0f5208f40d081fb06e22b9c38687390f6e0374102864b0cda2f542f385910335048e3e3878500ee16242a78611076a1ecc3a080ef164210b434b86fd0d9a048c11e84c50342095c3d4810f06e20374102412381de0b4c1478251055200bc08780dd0a6a2c8432583b503822a9c59a84a1070e05cc3238378823f172c03b864b0f8e1ecc3a085890a9e17442ec81ed05a6047c0818739044a07ec1fd828f0f5e0ad43c181c1106a0d1c1f280ac823f07b403b87c7083a0d343d4823d03f61ce415187ad0806047c3d787bf0e1a062c09687b7078e07743a3407782461e143e387c90296213c03b858f1851048e3e481f504961ea41a7814305c2131420e84c301de275c64087bf0b960a3c12884f105061ce414e829f01ce048c063825f0981092e3e387c902961ecc3a08593008a1f140fec5d30581052e0a581f5872a1eb20a5c14b06aa1ea20a5c7c70ae6100c3d78777080d034e23d80d31aa60b9c051411d82fe06ac0428746815b2f5438b4045810219f41698045015a1dfc16a867d071e0ed43a983650c2202e40a587b70f5e1d046a98bff157a028a056c67d071e050c11e83990ea60e5c05c80ad0296090408e414b985613cc400411d8f5e1ecc19f86a4815b012c33e843b071e08441b085210492005404f84df1001011616980810cfa0ed43088a6f008a04740568050823b179c130836505121844200805b076e0a1c5de82e9014618e422680b9092502b6022859314de18440564045808a2bda056c3b506ca26941b282611a420f3c32283410ae202b45de829905d211ac05183f3023a342a056c2610c8a15c41a083651a420f3c148827908c501462c98261079e0d945e58297017a0a4c01f8051062a119c61f86ee81030af446980ad010207840f981f510aa07a43e483710b3e21e43c081fd0c9e173c066883d116a2c845e7814b1666157c14b8c4105360b9c2b141fd8b3e215443c8781019a20f432888b515ce1b843b3833900561a6c5cc8bc6815b02043ba885503ae0702048c54d0a921444269408186720204125852f088a110c32f863f093e22d2040c61111a6092c08d87e906e221e43c08081116a2c8c29786e10e2e0dc42cf831d047e09ca040c24b0122208c327852b09b222d400f8b0710aa1f2416981fd078e0202048c8d309ae092c08d87e906e221e43c0864f0b9e14ac2e584f509b2167c04885651169024645f834f11a6046c3f488790f0222340e7828507f217fc45a8cd3003e2c1c42a87c905a6033404880ac839f167c1b881cf04c20dea125c8d302361fa41b888b5003e21542c88b23087e1f243818823089e092c02d8151097a04740f8811b0fd2016c43c87810d1e12ba125c01f10aa164410a844f11a60dc443c8781111a092c48488bf09d2139c2ff8cd2889f234c00f885506e203345ef883c887f046c3f488d306e221e43c080f913ae26e425288bf111a0f64136859307c6113a0f5c747043a07aa19ac45f066a1d1a132c26504b61f3221ac795003e220216dc3950b22161c04042bd82361fa2040c3910eba0e2441e894b0f92197c04285cb05be0b6c21a843f057a13ac04081b28b0f192c32883891079160600387e485bb005416e457f8b12165c0d3801682f7147c0d2817b065209322bdc59f07ba1cea2bac49901ea12822b5c6511296197c33189d7026e272a2b4c7d507ae100c420455d9016205c00f878a84af0f9412b42dd8026002c2ab40cb87f6032c16e45578c061e4a056c2db05f2)) (q (ReplayFast.packedGroup 6 0xe141c18853107604740a482e103ce0fea004c0091ac202340088d1b012a2ed441d4095869a143c04a814b10a602041c2819a812b023468d838f15060202008c0091ac202344678011069a08f44598ba11076062c3a3838f0a4a06246ae888a802300246b0808d1a3600443f384b9096e3742008c08d10a6052c04088cf006a1df443a80d913ee20ec1a6850f02020254011400983f63504011808d001220ec1c186511a361992004c1fb0012004415d842704f605241be818703ce032c05b408d814a07ec6a08023011a214c42782d30102192c4a5883b14da0fea08ec2bb071608dc11d408d814a07ec6a080231166218c040814f0fce059c094808d111604741fd85cb0b15053e4318081014a07ec6a08023076a00d414480d9023a0aec645823b046e364c0a7411d867620ea052c0351ac206340b387e702aa052c4298959010204740c488210eae02940d9cbdf107504760aa814b010206340b388530fce10046b0861110ea0d3428781b30ca2193c326883b0202008c1c28cf30d121c6c08e41b3940e358c41d819b8202008a0aac18d080211f442781ed01021fcc50284a702a906366b0888b083a0d343f3823d03ba35b4459414f8a4e012c0cd87570b0610ec56240a590c602040cd83b5029e16cc60b818c806b06cc41d8035021202920d9c39f0712052c0404189899a062201ac03510a6052c040839f075505f60d98022806b22cc0be875d042e0d3411e850f072a165401a806f1ada222a0c4c06f043205aa08ec1ef0a5e251c24140898b96199a032c12b130500d62c28289010206ec2cf81dd10a622cc2cd858d157e00d43d280890336192c032883b023a088c45e411d85a618bc2198625083d02964a580228113167c0dd88530512166c55f80350f4a0cd441d806580ca008c2bb808080cb167c01a87a50512166c55f858d116606ec42981dd01021614032819b03a2350428785790c5e0fbc6be88bc80cb167c01a87a50376214c10682890b360dfc55f40358512167c2cd8abf0b1a06ec42981dd014a02242938035081e01943a340359a762b14178803480cb06446bc80d5042214e4193811d00ca0efa044c59f051216140dd81dd0b1a166c55f80a501ca20841b2808910a500b62c8802c8113008c41081431166022416288bd07f208141c58188840b2c042bc834c83130a0428640e58712214a052c59f0512166c55f858d0376214c0ee80810b0a20ec0c480a51042252c01187730eca0e4c1c883c5140a1dcc3b285ff0c0a189407240a58b3e20ec052836519f106262cf883b0512166c55f858d0376214c0ee8591088200b445e8189104207f619f8672831316443b240c7818e05820aac155020604b4529818901d907d62638511000107ae2c884390ec907762d0888a83a313f43ae41cb86521ffc05b41bb865602020dcc31b05c226bc16c416f902e206458a878a819b0dd41bb82af02de03320cdc6110b22052c68641958c7618dc143850a826b0054005801305ba2c9c1eb813482eb0c5c11c82d882af055c42941738b021f7461987d682af06ec3e8414b90c6214a0a0c33f0a121c8c364868902e616f41bc411b82361f42029c47b00a504f63ee89f514ca04de0408a07073e1f3a092c94b0f9d046e00f87dc81bb160c04040cd885a1ba205dc20f00450256236830680bf0b9424f824100bd0206469811b0fd20204446859f011e22d2040c09510aa046c05d88b5010203340fd8d41069a008c07789d7117e132c4a5883d05760e2c0a4823b06fa08dc2718448819b02ec41180dd019a008a06ec3df017602040f6873701ba2f241a688b511a6046c3f4859f10f21e041c587830e8e02a4093806f11a205ac0b0898509960504166837c810322d4469811b0fd2167c43c87810f4e02040fe88d081ff085401140bb91a6046c3f480bb11690336469811b0fd20d9c1a788790f02033441e8651067e03fc04087a703da35040fd8569134a22d4317856b117d03fe5d888d0812b234c08d87e90b3e21e43c083b5116a007c3d380ff11a2049401180950ba6281c41e80d508de30c40ca823d07b2037439b821f132d049646980ff11a2046c3f4836d10f21e040ba40ff916a234c08d801f0f4e055c41187e906da167c43c8781140e20f407f812502d2008a092c01f0f4e0ed404a820f095a13a42738cd3049205ea07fc87902361fa4469836d0c221e0445a801f0f4e281c41e83b5010e0e14011809509fa035407f8737043e06846cb8329016e0adc16c40ff82fe1d2c1be80ed056e074428340bb8176234416980810f4e1fdc1e382da8177167c61440a98ba60652011c0230f7902262c881ea80f730ec61c869c8047008c61480230b2e1f1a011c0890f6201643e4807b0f5202243d8801f0f0a008c3e283ff011a04a421e80a88113008c3e2807b0f520ffc19880890f9216ac1c785cb176a1eba044c7c5004601ec3d4886f01121e140f680a9899e1ce2044c0890f5a1f1c32580230f661d041b480a90cbe02ec3d78cf90822171c17685b708ed02ee03d87a90b961f14198802307fe13141918251018e1d1a054c7c501121eb403d87a90662008c1ff8dc9017602a43d740bb8b2218e4248874681531f1c1b480230c961f1403d87a907fe1c4a044c07b0f521f14198802307fe09dc41487b7053e08f433887c680f71f143e3807b06da) (ReplayFast.packedGroup 6 0x12c040413b87e6254a041c08308ae112c2e482508243110c0c240df848e374a02ac015000218dc26f822303190056630800b80aa04740af811d05e2115c00582491909004e10b82d48017092409d82bd0916047422b82cd0b0a0a142d78b270242153c22b800b002600541e587010b960b242668989047e09042b0865f067204fc1f18a5d0c9e275c38b80bb01be14f400042cd802a004c00583d5081a122c31c842105a6133416442bd823a04ec15e85890b3a167c02582cd0fad0af612482bd023a115c02a82f116490af608e82bd07ba000a15ec5cb1706000a0afc0a5010104ee69d8c6109be015416a41218b96164454181dd05de0c8409d40af82de09844f98352811b1034057405580aa07ac04680090225023631285cb00062a0c309804a80ab18a431286230b9602340af812104aa0bf416d8003046e179c541805482bf023431285e70b96057c16d80030aba0c043e88a6f05790c062f3801f00321e1c17aca6f009508de3d2801f10a502362e5808d02bf2a0c0cf408d8c52188c103815f011a0486262829e811b11f404686270b8618942f384570b9608dc00084df16122c9c5728a6f0242012a11bc5e7099213340018a83009615f46bb823714de162c40842378fbe02ac3eb415f8b96057c11b82bd9506012a0afc2070c4e18943118457098a0c8c0af834c80ab0154025415f8212057c15e42f189be0202177c1dd03a202da174c5af0916164449242e5814e2dfc3c742cd87fe020429982cc85b708240e042d5823a0202166c63903aa0c7a164c2dd15c90af615e800085670acc02c85cb0fa2167c162ca0f01650ace00482b2857b137c52e42b385661e9415781b703d61e2a159c2bd02361f9c15782b2857b0dac1b8836510a607ac41042b989160a1421542b386e207ac3e642af86ce0da43c342a791161f9c18087a485430774190429d81fe0f2214cc20d07910a4e142830e85232f34429428d810a06ba13cc4f30222183a0c8c8431342174c4288285091628c40c8427784a602140be41cb8406084c0e54273850a216212fc2bb0292060c1be425d82fe1ed2083c17f0a3d01a6034810702d501c6038848d04af021406d4253821a04143da41c9837a08140e4880b104a000419f84c7085e212a126c2490a81064608e804b0c61043e0c8810e8357064427640938322024a011c1ab004506be0d78022835b06b401142038406008a109c2130045092e27480228473139c01141ff83fe008a042c085004506a60d48022843f087c0114107820e008a086c10d0045084610880228417082c011420d841a008a082c1050045042608480228307060c01141a5834a008a0c0c181004505fe0bf8022846319a4292422b8cd216d2114c669075d089633483b2808f19a402342238cd2148a040c6790101085e28c8080842b15cc040420f87420202102c3a3010107761cc808083a30e5c04041c3874a02020dec3a7010106ee1c7808083470e54040419f8c1202020cdc6010101012e0258080831b19dc040418b873e02020c4c67d0101035e2d281c280df01bc06b418786be21320c2c3cd07cd05ee2cc82f482eb13341ad416387a2121204ac4c50129055619882c8829713341d8413f8b96068a085c75b0a69040602c8e0481ab001c55f40a7833e029a065c59f03b901661b6813c8033016400c40b380322122053c80b06d2214a03dca070f9d01b61758ad680cf094c01140618a26020201ec65709b900661da80190f3622cc01e87dd00c2005c0338023000604242a5820f01662e8c06540679166018400b814b010221843b483e1070a205c5d084b480c322cc01e87dd029602040308023000636542d64061916600f43ee836d00321e6c0a5808110c21da400185ad00c220c44fb83810bb217445a78c0900f50186084810101aa1d643ab83a300c2087c0d084fd0572292a01ec8b300321e6c053803d002e052c04084cf0216205c1b180670972008c0aa814b010204fc036875682ab052c040883100062dd42d6413f825208c4153814b0102008c00185ad0c562dd41fd883080cf005c094875900ce08e414e82fb02c5042e094854f001a05d43ac806704720a741528255027e220201ec0190f3622cc05384cf029602041da861102aa205c0ba87590006042c2a58cd7031200f41f84175846209bc2aa8cbf062d029e45980190f36029c03384cf02e9029e0a58081014e205c0aa801707fe0c8a0bac7590a5a104a0aac8610ed20552053c27719ae21fc053806d093a0a843ac415589720f84011401d837a24d200cc8b302aa005c39a8019174620c200cc003076a152c00b814b010221843b48757073e0e841d180b9102e0f8401184ef0a7e0354109808509ce13a400e865f06ba1d64320817500321a943ee415580060dbc0a580810b5a364c0118155106213bc3ab882d05ee02141f484e1030a09320aac003029602042d683811059054e0a9814f81de10720a5c3b510c619a400186850c2216d40a58d8b1061052e00b80030b5a02043258a6d002e000c2d680810c9608ac0a1814b1ac6008a0a5c4ef09ce13a40bd82dc823b16b404040cb8a7620c2052c5150101025617082d8806b179c5374011919e029c0408d0d0922150431d828700950026004808d119e0044081834d047a3282008c1ed006a0024046850f0fe635040118d1b0cce))) (q (q (ReplayFast.packedGroup 6 0x4c07488510226210c245812302ce005412482450f1e2b9407c806113ae150c263884a82270a241ee80fd08121e3a07ec8530b3a0f744e5883f0eaa12a4417849f094a2f3c2ba85d10c8e03f452a8473044e0d4a074c09d016502c607c8618813b214c044c597185101de02480b280ab02cc0098049813a1072009c05501d201543f387d1002602cc024811d09561602024c38500921f34255858118ea1f5c044807705461f7c20a8d1913ad01261c287450fa60f8463a85810fae133424580b101120ca433385cb022618dc05280610336067c0248b27040e3844228815880ab015400980b3003e04c43d28059027a0154059801f0262004c25587a30f4a0e1463a84350916047405284c70002075c24d413d870a167c00f873d0f22198c328878d02d2062c0b7413180aa04c41b68008826301540098131023a12ac08c41318166015400983850012167c25580170262133424580b10112153c33385cb065215042f3819f040e15b466780b707de108c01989848113012c044827282630e142cf8c750ebe215c3318651105605a40c5881080ab214c2cf8055023a2144054cc290165015605480d910a606dc02a80a50992052a02ac8530b3e02a4059884b185212540db80d900aa04c426688e1108504c642881310a8e070c1034131842e018409888430916056413b820682630b3c425405590a6167c059884b185221440db8755056601542668531108602ac09f405590a6167c059884b185221443aa8055027e044c05588428227122c0588175033e150202ac2170a6614dc19480548153004c054878f016603e430c8851023a275c42580a5107e1d5418e8843098e186442889d7109620fc3aa831d1086122c00081d71592053207ac383104902a60098853107e1d540598113023a21442e98291108602a40988471091a174c429859f107e1d544a58825041e30c432f83390c4202dc1f1864f036a0c12054c59f13ae03d405441319086133442581311016269c0de834a8263212c42184cd10a6167c41f894b104a083c618865f07b20f8c03986f507e62bdc1fc81311c21044e00980b310a620fc3aa813d0226212c4eb80f513960f744218187099a214424581590162150c1408206822702942648547040e044c0cf815e827b004c0598853107e1d5409e884b13ae03d44e583d907ba210c266818710a2005424580b10a82067c02580491c2102c605882ba830f167c054413d814a132409e880b0297269c65e8a87142206f413e834b001d04f605280b302260bd40af411380262144148894b108620940a583268027004c089813d0fa10566266822e8227004c04680590b3e06dc06c8755017607b4084815b065a0d3442580b3099a07ec42187b5066202ac2ca8851009601e416a80850a6205f2046c85300123662009c08d002603a608d878681b7007c0594013811a044c0ac80b3003e061c3d1801301b6075c1018213016e083c3c683810779036e04f825f040a0c9c194808509220a3406d817d01d200a42ab4013803e061c3d1811d0472092c16e819b02be0ff44e583dd086a122c009824c830f007c2e989f70f1a167c0e484010316061c2ae41c98b3e2eec3ca41598226023412b80b3023a1e3c0e481590406084c05b819f041e20940af81c3109607f42ae41c98f1e047411c824b002a0b240cd815f1096272c1ee88430916150410b81c88503018413bc19f049a15041228ae484af044c198885082b3027c12f8277064d04d62cf85d3023f047c3334113811a044a06ec01f0f4902360598355001202ec06e808d099a04d400b887302b104d608e848b0002153410b80610496005409a819b0a81056608481588487165c22a408d81ba1f4c00483550fae0f742148bcf04ae090c2e5808d0f9e0e0451c424387ba167468085670486158212bc3dd179e16743e9801710e6271423485bb04872fec01085530d1a1b6c12140dd86aa002405d8359023a0374266848b0a9a000400a8217065215040cf8ccf04ae02da06ec109141a03742e5808d09660a02046c11d011a0c9c143849105ee18ea140ca07105503764c4808d01ba27dc41540dd8b3e0b42046c04b023a083c12f818b0a4e0c9c14080dd087602321acc00906b2005a0c3c30b0ba6188430e8ddf18620ce432f83e30c82193c6b786890e361cb424085fd18b2061a1acc109141a11ba193c20f064d0d563e8800901760424059833110a204741aa84cd09160cb42a680011016005410b82f50a810d5642183dd0fa2167c41f875500bd0cee32184990d3e0662198c0b30ba60cc433342bd841e081415e43318b3e174c41f811e865b260c0f6834d025607ec3da411f9862197c19c83e30c9e194408f432b85fe0c9e10280b68647062414982ee864307bc3338dc51876198c297864d088a1d8218fc0150a850aee10b8174810702140be8023030605fc275832d01060aec1df431b8792077418c40eb81d60fb42a241af835e05f218ac321086d015602a854c8543062410682a107910c3e17a84910613152400a8636860f014453742f58bce0bd217ec2590e2d0136142804c822f045c108875c8127116c04942f1843a30420d7c0ff020a15241f681ae859b21fc2ca827f199d0af604280b68037164c1b3826100360af41f988df0ae10af63828beb06a504c626482170261091e084834c827f) (ReplayFast.packedGroup 6 0x2cc02e807703d223b407c8383104a307c0c580a680bb02c42e988530b2e20fc08f40598f1e02cc04e8007007713140b381308023004408d801101b600ea02ac5cf0a5e0ce40908c30807700440a18001107e055c42981b7016600e60f4852f067203e44ea80b108522c840f28760802300ec00887d10f0e04dc3e8800113ea281c3e78d9300e10046008805d0072016400f40398022017401d800101660154503812303ae14bc5d4842902ba00e40e180b680e3082c193401181b2004401d81d70166000400f859f00aa04642148ba9140e0ce4297847100e21e342ae873d06020c9c02f8a0f01720bdc1ee85cb0ec210d431a88d91642006c142407183ae167c29784710672281c5d4842900720c9c404875105ea017c0b483dd03fe20ac05b832905c6283c2e58635050a29bc38a8d1717a204e201cc3390172082c1c28c3b18ea1d82008c0010072004201dc03b00ba01c402c807500e200ec02e8059011901c601d805d026e00ec02e80b30002007c02a8a0717520464038873d0f1a021c1c2806080e301542cf8ba9140e057441a83dd00e21d444158087070a07b4084834d03f624ac15182cc80e3046403083850641017600081571296062c412403b807600e44fa803b007200042a5861100f602cc000861100ba1d344068821010e0e141c080611011017600f859f140e2ea403980610ea2017c1f283dd10561d4417a871500e220cc219805d1a2e006c1818bd107a501ce5d4838502d225d45d34039816600043aa883f02ae214c3e8880b0a9606ac2cf80d905ea252c412842900be15d41c6833907ba210c01c89a5010225d201cc20f040a0ca405b848f007201ca040c575134a191c1a084a10bc21c5c46c801a80e7214c2cf883f0eaa149c1428ae50c6a135c2e58b7d0e2d00ee000801113ea0004008803b023201cc03dc7450f9a1f9c03e87cf1b260182039c01f0166281c08c8d9300c220242cf8715175210a457982f500be0f7404084f303aa14ac29483a903c6120c171846080e32bcc46d86ed06820d0c345834480c30c9c12f82f70106041408681090f2500ee00080110166184403087d30e8a05cc43987870f9a1f9c1f085970486042403d823d1706083c193825f07b2081466780850076008c0bf873080c3004405980558616166c61985d3003e10a40808ba90672197c2e781c50c3a01cc34486a301ae0bb40fb8c96802302cc3aa883f02ae214c3e8880b01b2167c4a588250852083c2ba838d0af6061c421801705ea081419480b7091e0a4c31b89a50b963092006c59701a9002e4f488bc800300341778001042a0bc2000c0550022003400580710b020b4c030800d042a06ec0d182ef0f9e1f3410e8491067e15240008309002a012c31d8287085e131c3ef406180c20032038c00d00c2174c10a81bb03460bbc3e787cd067e10bc3ef8003105e1f5c263841a80c313cc05287df03461f341b48c1880170154008800d00e2068c1b88143001a08540dd81dd05de0c6410e800b0132207c2488061061200042a4804b002a18ec001828701f2131c0574061892201840c6843b049a2c2204cc2ef043a02e40ee831903760dc42cf8215076a0264579830f10720cfc5ff8abd01462e5443886a481330dc42cf8af301320cfc3288bff157a028c5ca8b390d49002e006821d042a0ed40428201002e0bd42488541001606ba038c01100aa003410a80710162000a04cc4f3014a306441940718ba6167c6ef800d042a0ed408f800280ab0154006807103461e2a038c099001901560068055037602643c683830ca21e1c4cc87a305ea01c40e8820880e30b4c10a81dd00e20bba04cc21504360c6a038c4910876093418480611a6d004602a87e7001a08540d18821037620ec36a85cb0ba6346c1698011006b122c31d8637006a0a12008c00d05a600441774055801a08540ee83190539004e00988bc803f00243d24013859e222a006c0550166004c055800d00e2007c00384c5037a070c3dc8d1f0869007e00680550166007c00980ab00e2184426281bd03860c5c05b84ab00ce021420e825105b2043408281e70b8a1e4c69b825f0496063c14640718166007c068873d0f220a243c582e5028a001c03e811d0f1a03a40af80b90bce012c2c4854f0ade099c0388385077a076c04c40d181ba02ca006c01300aa02ac004800d023a0344003400d894e003426480a501660a2406880070252052c0b780e9195a31d4408875f00fa20aa0b7c2191035052e245831f08a502ae059801f0156047400380d10f4a174c4fb878d0316051600f873d0f221e2c1f0807081a312ac09e40ab8166007c0a5873d07fa03440b78145000e04a4262857f034e02ac21a87a10b5e122c65f863902eb179c1634145803e174c4fb812383161e32068c0b3003e1cf43c8878b01ba01c41c283e118ea199c00384350b96048a038c01f0e7a1e2c262828900e2001c03e81290f1a0c9c109808501a2094421a85cb105d01c600f85d3140e20bc3c68435064e084c0a280708297052c059416f851201d20a5c13d070a131444e413d898a091a074c32b02bd01560098055098a03a4428813d05ca052c4218159837a1e820a5c0b3027f131468f413d81d2214400989310166131444981319a3e210a049c1ed051e024c16c40558166004c02a811d013a001a02ac0b300aa)) (q (ReplayFast.packedGroup 6 0x15642af84cd0916006c142826d05721084425804f07de125414d8297146a1924173822d06a209aa00dc59f071a15d439d83d90af60004325804714aa064c324801b045a0a5c1dc857080371a5438b8349033a140400d404793ae2c8438b8689078500ce059800108b2006403887d1098a00cc17280891a3e15fc2c0893110862a0c24585af0b9618d40ba829e8067000400c845900e21f4426280b3150615dc2e585d3104a1604498811304a20a3c58a884300660adc15f884b091616bc13680470c6901c6059800101f200643aa883f0b3e02c44eb8a830232212c2e885d915ce0c743708b21094a210c37886890e2e0f6438289e104d901ae2fa8c62808b0dc41b3878a806f0e1407a403182fa06b410f825c805f179c09d40298b02003c05982d30fba0004325814303da133c04387590cc60e0c54188310b960fea007c0010c96160403a80a7001e011404787d700621f34035866f09f61f7c1fc806f07f20b0c14282d3082a1cc41a68029006e00bc21282510c4e10ca037cbdb199501ae3a287d30002192c32f85d10bb22f5433784ff17f2254c2fa82690d3900c6000808f0fae1d143e9858110be0abc018804d0fbd011600780a700ea000404787d7008a1f340b88dc6808b003c000807510be1f7c1a780a70e8a1f4c2c082d30802132c01882850c5e0fe420a806f048e1434165809280630d3c000864b0a9e162432f88350ba2176433783e517f22f54018857104ca1c5a007c13f000201d405380a90c961604022806b102213540d3800f0cde13cc27d807a80d70b4c2d7807100e620a420e84c5064a21bc0778c6500d61f5413a80e713ae029440c40738002192c2a785890cbe172c2e885d91a3a2ea43378bf912a6179c2fa863515de11c458c40718b5e0b4c3c584c5064a037c197806b135a1e4a022c58105a600041a780450f2a10742628369150601cc2e58071021a0414437871e808b160416980010b5e01141b48a830852172c2e88ba90dc202741f2855f083a13140778c65051e2c4c59084a104aa0aa46368716813b053c25240458b5e000442f834f05a61e7420e84c5064a00a4632809d008a09d407380a4813b0004325809c8153029c03a858102ce02a4047c59d011d02a616980010c9613140f684cf048e1c7c32f86630b960e0c1fd882a814f00042c080190fa2131468f8001003208ac42180011506172c6e481c680eb1f9c000864b1762000445980090f4a093c19e88bd0032214c325858100ea0ffc20e84c510de31941928d8504ea00a408780e7014a135451540a58f7207545014075800222cc00487a5049e0cf445e8075014a100400784d503a61072052c58100ea000400c885305c2192c44585af098a319404ec28314da0a3a04ac80b197a212a040c15b134e09f4508407f993e0002034c4cd021202ec0348cbd130605ac4258111025e04ac66784950f6a142c13d86de80f712ec441407381f207a460f40618eaa20fc0778a1100ab2c84131404b82121e6a022c78710de1e4a012c5c704f22ab2010cabd08222f54387401194620002003ca83000300040038011004a00841b8859f009607a407b80450ba602c44e9805480b3167c1b88cb303d214ac4a580f713762bb40a68bd100aa1764241871b0d561b2403f819701c605da022c371008a04640c481a30006203401c404b80420094003804b00b2167c2684059876a167c2e9808d020a04343ac825f176620c2025c00700e600440008021004a001c022c045002d00860088021004a22cc2cd85d30efa21d41604021916600840128011000e233c0d1882106ca00044ea888b00960d940dd81b28043233c0108006804b0044003800100b2018403d858101120ed43b4802480f7062403d81bb024901860008007002201641da8021001a16042e98a0f1bbe173c3b4808118620ce423c817b13a60f6c344841901821bbc1884059800e1f9c20e807b116603bc0c48d1b19010046003809500c200444a581bb0f19004600f859f0022016408c401183120042030c095003e001c030800d0b020166614886d00b101860c4807b00c1025600f8007076a02542cf809d0ba602943c885d3003e167c08f879a814b091c11e8454813b007c04a859f000e04640c482a1037601cc3c8873d0f1a100c0258795000602661ee805e812b007c0038021001a16042e98a0f010d02366ef811e810f1e6c09e87dc804b07a44e980b1004902062e98597023e0092010c18905a6008203ec1270e8d01ee26282e1079206ec177810b0192033c04a85c50371012e02582d3064501de170829880e70ed40d1820080c300443c340058fba001440b4059837620c2010c3c904220bba008c1dd062a0bba003c05901b60164008800100e6007c00380b300c2172c2e885d90042131409f807705ca05643ca407782ce372c24381a6804313140038129140e008403b813d0f1a0af41284077975207bc1c289d90a5e30ec062402197520f7463a8671137a127c5e783850042126465d851c80c3007c05982c50b3a15fc003828900f61e4439e878b00fa199c32f878d070a193c326832700c210a403b407b88fe04f203bc0b903ae0cca039c01f00bb165c05440598022017402c407184a20a3c042821f050602d2012c5d30b9e165c6188455067200940c2805508ea07cc0f081470c41017600080110512) (q (ReplayFast.packedGroup 6 0x1bec37e86970dae13dc63d80c303f1001e00688b3005a003400380130f4a0d940054013801a0022003c00d00120034003800b90420034000864b0032214c0f5899c800f0034000801910a6001c03f85ea800f000400c800d10a6001c07f800b1af2004c1258239158a0afc083851f00fa143c0d282d8802705f40d6821f02fe060c0a487f2801700343d280010032214c00380ff10760cfc00980251a76005424581f500150056006883b0026009469d80150062000400c8853000e03fc04884710065009600680310002006442982d3006a000400c800d10a6001c07f82d300620a241a7803308e218dc31d8025050e092c11c8416804b00040488549004a0754111403385120a9a012c0010032003442982d30a92065428b8224802700c400687a50232004c54580251179004e19f803115762f7c00687a51116004c2538bff03bd00c60008019001a214c00380ff0fce0b841e44007800e003401888210002006400680e4800f00b400687a5000e000400c800d10a6172c2e98d1b0bd60b4c0198035111500ce006877d10ea0c72016c0010c9600343f3802d0cbd00c6006883b0706000432b80310cc90096006801f000220740124031801a21d4000801910a620ec1c180310ba2176468d81eb10420cfc0008657157a33e412c80cc80630e0c0008657001a1f9c332802d8002006400688530b96174c2f580368037097c189817d035a087c0bf8758801b001c00680b30e6a1644001400d801a000400c802d0512012400d803101b2091c08481fb03421ed4095887f054603b40e6827f02fe08a2018c0011506012400080190066006c00681090ba6005c325802d0ece02ec3aa883f00a2097c018824b04722b9429381070a3e2bf432987b5034a210c1ec81a1132d01462cf82410ab6157c19d873b01c2128a019c0490002006441285d10c9600b43b3801b02861d5441f859f001a00cc028824b04722b9402b854f15fa1a7c1a386b9008d015e016859f00020064024883f0eaa192c019803d0036003408485d3002e17443b380571016056c039884b059e210a02bc0010822171c6f0804080a300b42cf800100920064412803d0036003408485d3002e02ec0d6805115fa210c266848b01d60592028c00d003602ec08481ad02da05f4042821f0092174c00b85d1000200b4325828900320104405834d00d207ec03c85950f6901060008cf90822140c5f140338482156c2af83470331006e0008a83000200640248041001a006c03f80170b9600cc405825f0062092c11c82c9020e147c1ce87b5034a0ca40d082508063094c0184033800200b400c8049107e1d5422c842900a2157c1ee807f060e00ca028c59f15ce0cec5c3873a806701240008019005a20fc3aa8459051206dc2cf8ae70852014442185cb001a006c1b9807f002e0f642af826d0322212c1c380330df1014602d84bd0af50106024800d003601fc00b82130082091412482c903061d2a020c00d00ce01240008019005a20fc14481b708b2167c00d807f002e0bcc3aa8ae70852075c0318843056e0a3c032823d0736318c028855c803700040248459005a167c14481b715ce00643aa883f001a209432b842900ba005c00d8071013e092c11c865f06721b8418e82c90e76210c2ac855f007a01cc023806d14aa1c5c349864912f6141428084e50082015c379815080e71d5441f82850bfe16fc383884b04aa0fbc61180bd14f901c60008a830092000400c802d107e1d5422c8289036e167c573842903ae018c421800d00ce0b8c00d805d002e209432b85cb0ba201942a783470e76157c03687170d26125c324897b0a0a140427280411a1101b600086570b3e096c43b8b33017a125c5a5869880cb122c14281ca80c715ec07989b8803700040248459005a167c14481b708520064412865715ce1d5441f800d155a33e4208801b022a0964036405d80020064024883f005a003409a4049801a03fc03f81c1002d00ee084817d010a1d72017c22100021b9c1568696805b000400c802d001a01243e8401b8b8e006c26d8be2805b003407f807f0382160200dc06317fe2ab42e38411022a0502006c001001a006c00185910361003600d8001001a00b42cf807f002e0b4c2c881eb1506172c2ec838d005e1e4439e878b006a1e542ba857a805f00b4000800d003601fc00b81eb008a2a0c2ec85d10c9603e458a8ba916422d3433781d9168900b602e801b001a00b43c3807f007500b602e84010002006c07c8a830b96174c2e885d90b022ea458a8b2105a6164424581550fbe1a2431b802d0e0a00ba02ec00d0036000454185cb0ba616042c880370f0e33343eb403b8b020b6c17f82e8806f1314170810b0791003600d847d002e003461440338dea10140f886928037000400c80b30066006c01d828901b2017401b884b03da275c077834d03f60a8c3da40378166000400c8033003600ec06c815b134e284411a8d1f108601c401b8a3080bb02cc00080190066006c01d80d90102212c24a81ed13ae127c07783dd069a210c0fd84cd00ca1ed201dc0330166000400c87d100ba00ec2c0401b8066000400c80b300361f4426280fd10860a9403f8580803701fc000801700362a0a038c9a7073a0a2a00dc0b30002192c00c859f0cc6252c1c685d90ba200cc3aa883f0aea15ec39d884307b2) (ReplayFast.packedGroup 6 0x2c004800110c2000a000c0190001000e0068009016607b40018001000e217c455800504620b4c4a58a831062172c1fd8759020604b407683c70e8e031c19b400d801a001400480b312960e24418400d801200343cd8369102d003600280070002192c004807f0ed21e6c40b81e9150614bc2e885d9185631ec00680530ec21f7405f8152801b001c00080051462167c03f864b001207a402c80f70a5e2d9c63d8b3501e21c5c11f80d30019001600480b3001221840058001000a001c00480110fba0dc469387690c96003c1a783b5000608c4169865f002a259c2e5801317aa0004003864b0cbe176459a833906e200ac34e86c71a1633dc5764013800200f43ae823d010a0942008c00f000e000408b8231022e0e241708009083a131408681050eb209bc06f875d07ea08ec15a862b010a0b7a007c005000e002c0008009102e217c1b488ab00221f741708017083a1314009800f106233e455685c704aa0444279871d053d005e004800b102e00443ee807f116210744378312802700040d48a830b960942008c009000a050c0038369000206fc42f88ab0ed20ed42cf8013002209840e78a6f076e10042fa80a312ca1354279808a80230ed40048769002d003e004801b04221d1a005c00911650016004879b001608341c48117000200141da8009000e1da4418823105a61d7405c8085130a22040358b3718c6286c36985f101422bba005c0050012001c000879b102e083400f800f156e100c458883105a6012c008400580160d3c004800700021da43cd8005022e08341c4864b1062007c2cf823105a60e443ae8b03010a22ac4c2813311021ad41d6823d14362f54631804b03da00ec0b083bf009e01bc015829507de102a005c0090016021a007c009000e00043ee802900ee1844118400b80121e6c00f800f0012002c40b40178026001c000836715060ce400a85d900410056000864b000e198c5418339070e176437d80270d2d004e003800106ce192c2cf85d3133217bc5d78b7d0b9e0c340178b3717dd002e003800106ce192c106859f0012000c0258231048e1844009823d106200f4208800b1559004e00382d30023020c3a3400f800e217c000400b97aa007402085bd17c500260078289000200640038009001608dc0ab883f08b206dc01c400b8012003c00380111752002c00983710071004e000864b0cc6002c1c1878d0712001c000800f0b3e2a0c5d4873d00be157c04c8575071a192c59a85d90ba2198c5d8804500261e2a005c001001e2ea42cf8a830bb217443258bb10032002c1b88015007e010c04b809b052e2f5c2af86ef179e1a2200ac00f06e2001c0008ba90b3e2a0c2ec85d10c96198c00c805117aa19bc25f802b15de1bfc01e83868017001c000800f0c962cd45d4859f150617642e88bb100321cf45ea809900561a2436c871b001609a42418b768017002c00740118002192c3318011002a0e0c0bc401180121e9400a877d10ea208401180110706005a011c0f90002192c27c4017800203e4214800f0c962b9c02f82c10aea2c1c590833900561bc42af86470e2e1bac12c823305620bac33640158002192c3318023022e21d400380090f4a20840078365004a1df430880150b1a032c00b8000804b003c00487a50efa21d44678d1b0b360b02011c007000208c401280310012003c065858d005a3614011402d85861ab2011c00f01960d34016850f1a760b5c0c089ad0422008a018c007000208c400487a50efa21d40078019011a0c742148ae70dc20ce42e5888b005a03bc02a8d84805b001c007828900020d342878a0505a6273c17d846507121d7421985ff010a0be2012c77d10ea003c01285a10131009643a800700121e94410800f06ca000411886110efa00542c6888b002f0cf445e804d0001005600b80150bb2174400783650002192c00c8ae70dc21284590802b0c8e147438b86ff04e20e1c1558411134a1c3a00bc0150002003c32580170aa608fc1a08b30802f03cc07d85d90ba2001c0568000802b0b040074009801e0a2400380010c9600640a1800902ae20fc3aa88531762167c54186630ba217641c6809900be19bc2ba88430abe2cd427d80611096132c0168094801f000432580071762003a004c143000e000432580091762167c54186630ba217645d48b35002a00941c1838d0aea005c3fb8335011e20d4404855f005b0d9c009c00d002500960a18117001500560008009000e192c3318a830bb217442e5823105a600544b380250706023c1c4883302e220aa012c0070002192c59a8ba91762050c00c875d17aa02e4042802b0d1a094436c8719047a07e43388b62802b001c000864b0b3e198c1698ba9150617642e885cb0286002c1c1838d0aea00541b3808f12ce20d43a6880903da0fec40888190ab219bc5ea87170faa343c3174015800e00040a1864b0b3e198c0058575071a0e0c1698ba9150617642e885cb176200543a6880903da0fec04c805117aa1bc43ea896710220034023862f1031005600380010aea167c1c6864b0cc62cd45d48a830bb217445d88143002603bc1a6808f047a0032009cba916421284323816313460bf41ab400d800e00044508c7309ee29fc3b0400b800e00043258b351752198c54185d90ba22ec400c820106ce002c1c384030041002e00380010032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295020 : (runProg 6 (evenMask 217) (s2295020,get4 s2295020 0) p2295020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h22 h44 h46 h50 h59 h62 h64 h90 h92 h94 h95 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2295020 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4012 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,Z787,Z1818,Z2834⟩,⟨⟨Z284,(R Z4105 u106 106),Z284,Z284⟩,Z964,Z2033,Z3310⟩,⟨Z467,Z1182,Z2394,Z3613⟩,⟨Z632,(R u62 Z1504 62),(R Z2645 u123 123),Z3937⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4047 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,Z808,Z1865,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u7 Z316 7),Z4125,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1019,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3352⟩,⟨Z512,Z1217,Z2432,Z3696⟩,⟨Z683,(R u95 Z1594 95),(R u50 Z2663 50),Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4066,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u50 Z880 50),(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z342 7),Z4148,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1060,(R (R Z2220 u105 105) u123 123),Z3424⟩,⟨Z545,(R u57 Z1250 57),Z2480,Z3897⟩,⟨(R u7 Z723 7),(R (R (R Z1631 u31 31) u64 64) u160 160),(R Z2722 u181 181),Z3973⟩⟩,⟨⟨⟨Z178,(R Z4085 u106 106),Z178,Z178⟩,Z926,(R u37 (R u7 Z1962 7) 37),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z395 1),(R Z1128 u94 94),(R u101 Z2311 101),Z3500⟩,⟨(R Z593 u92 92),Z1400,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3916⟩,⟨Z765,(R u50 Z1728 50),(R (R Z2801 u114 114) u126 126),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4034,(R u65 Z22 65),(R u65 Z22 65)⟩,Z794,(R (R Z1839 u44 44) u164 164),Z2841⟩,⟨⟨Z289,Z4110,Z289,Z289⟩,Z970,Z2053,(R (R Z3316 u124 124) u126 126)⟩,⟨(R u90 Z478 90),Z1199,Z2404,Z3647⟩,⟨Z644,(R u95 Z1580 95),(R u50 Z2649 50),(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4052,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z817 1),Z1869,Z2889⟩,⟨⟨(R u71 Z321 71),Z4131,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1023,Z2183,Z3372⟩,⟨Z520,Z1222,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3756⟩,⟨Z696,(R u95 Z1600 95),Z2679,Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4070 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u90 Z895 90),(R u101 Z1932 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u71 Z362 71),Z4158,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1103,Z2256,Z3443⟩,⟨Z551,(R Z1256 u26 26),Z2485,(R Z3901 u22 22)⟩,⟨(R u95 (R u71 Z739 71) 95),(R (R Z1658 u92 92) u94 94),(R (R Z2748 u113 113) u125 125),Z3979⟩⟩,⟨⟨⟨Z182,Z4089,Z182,Z182⟩,Z938,(R u101 (R u71 Z1988 71) 101),Z3211⟩,⟨(R u65 Z418 65),(R u7 Z1139 7),Z2370,Z3524⟩,⟨(R Z597 u92 92),Z1404,Z2594,(R Z3921 u106 106)⟩,⟨Z771,(R (R Z1759 u106 106) u114 114),Z2807,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,Z798,Z1846,Z2859⟩,⟨⟨Z293,(R Z4115 u106 106),Z293,Z293⟩,Z982,Z2057,Z3321⟩,⟨Z493,(R Z1203 u22 22),Z2409,Z3665⟩,⟨Z652,(R u95 Z1584 95),Z2655,Z3946⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4056 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u1 Z828 1),(R u101 Z1890 101),Z2906⟩,⟨⟨(R u71 Z330 71),(R Z4136 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1047 u5 5) u22 22),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3385⟩,⟨Z526,Z1226,Z2462,Z3823⟩,⟨(R Z703 u94 94),(R u95 Z1604 95),(R (R Z2694 u114 114) u124 124),Z3965⟩⟩,⟨⟨⟨Z155,Z4075,Z155,Z155⟩,(R u90 Z907 90),(R u101 Z1936 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u71 Z366 71),Z4164,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1112,(R (R Z2272 u106 106) u124 124),Z3469⟩,⟨(R (R Z571 u44 44) u140 140),Z1355,(R u57 (R u50 Z2493 50) 57),Z3907⟩,⟨(R u95 (R u71 Z748 71) 95),(R u37 (R u1 Z1677 1) 37),(R u62 (R u50 Z2758 50) 62),Z3984⟩⟩,⟨⟨⟨Z186,Z4095,Z186,Z186⟩,Z947,Z2011,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z441,(R u71 Z1161 71),(R (R Z2381 u106 106) u126 126),Z3550⟩,⟨(R Z620 u5 5),Z1414,(R (R Z2618 u59 59) u179 179),Z3925⟩,⟨Z775,Z1773,Z2817,(R Z4003 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4042,Z35,Z35⟩,Z802,Z1853,Z2875⟩,⟨⟨(R u7 Z305 7),Z4119,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z995 u148 148),(R u57 Z2074 57),Z3325⟩,⟨Z499,Z1210,Z2418,Z3689⟩,⟨(R (R Z678 u46 46) u142 142),(R u95 Z1589 95),(R u50 Z2659 50),Z3950⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4061,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z849 65),(R u101 Z1896 101),Z2910⟩,⟨⟨Z334,Z4142,Z334,Z334⟩,Z1053,Z2214,Z3412⟩,⟨Z538,Z1230,Z2473,Z3866⟩,⟨(R u7 Z710 7),(R (R Z1627 u31 31) u160 160),(R u37 Z2710 37),Z3969⟩⟩,⟨⟨⟨Z160,Z4080,Z160,Z160⟩,Z919,(R u101 Z1940 101),(R u57 Z3123 57)⟩,⟨(R u71 Z370 71),(R Z1123 u94 94),(R u37 Z2287 37),Z3475⟩,⟨Z579,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u50 Z2547 50),Z3912⟩,⟨Z759,Z1712,(R u62 (R u50 Z2770 50) 62),Z3988⟩⟩,⟨⟨⟨Z190,Z4101,Z190,Z190⟩,Z954,Z2028,(R (R Z3258 u123 123) u125 125)⟩,⟨Z453,(R u71 Z1171 71),Z2386,Z3601⟩,⟨Z626,(R (R Z1473 u31 31) u157 157),(R (R Z2641 u113 113) u123 123),Z3931⟩,⟨Z779,Z1799,Z2829,(R Z4007 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4013 u22 22),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z788,Z1819,Z2836⟩,⟨⟨Z285,Z4106,Z285,Z285⟩,Z966,Z2034,(R (R Z3311 u124 124) u126 126)⟩,⟨(R u90 Z469 90),Z1187,Z2395,Z3635⟩,⟨Z635,(R u62 Z1510 62),(R (R Z2646 u113 113) u123 123),Z3938⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4049,(R u1 Z44 1),(R u1 Z44 1)⟩,Z809,Z1866,Z2886⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4126 u124 124),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1020 u92 92),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3353⟩,⟨Z514,Z1219,Z2434,Z3752⟩,⟨Z685,(R u95 Z1595 95),Z2664,Z3956⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4067,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z885 u22 22) u26 26),(R u37 Z1906 37),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z343 7),Z4149,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1067,(R Z2221 u123 123),Z3425⟩,⟨Z546,(R u57 Z1251 57),Z2482,Z3898⟩,⟨(R (R Z728 u31 31) u143 143),(R (R Z1632 u64 64) u160 160),(R u101 Z2729 101),Z3975⟩⟩,⟨⟨⟨Z179,(R Z4086 u106 106),Z179,Z179⟩,Z928,(R u37 (R u7 Z1971 7) 37),(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z398 1),Z1129,(R u101 Z2317 101),Z3501⟩,⟨Z594,Z1401,(R (R (R u50 Z2563 50) u58 58) u178 178),Z3918⟩,⟨Z768,(R u50 Z1729 50),(R (R Z2804 u114 114) u126 126),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4035,(R u65 Z23 65),(R u65 Z23 65)⟩,Z795,(R (R Z1842 u44 44) u164 164),Z2843⟩,⟨⟨Z290,(R Z4111 u124 124),Z290,Z290⟩,Z973,Z2054,Z3317⟩,⟨(R u90 Z480 90),Z1200,Z2406,Z3651⟩,⟨(R Z647 u69 69),(R u95 Z1581 95),(R u50 Z2650 50),Z3943⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4053,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z823 1),Z1870,Z2896⟩,⟨⟨(R u71 Z322 71),(R Z4132 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1034,Z2188,Z3373⟩,⟨Z522,Z1223,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3757⟩,⟨(R Z699 u94 94),(R u95 Z1601 95),Z2680,(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4071,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u90 Z901 90),(R u101 Z1933 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u71 Z363 71),(R Z4159 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1106,Z2258,Z3445⟩,⟨Z557,(R u122 (R u90 Z1334 90) 122),Z2486,(R Z3902 u22 22)⟩,⟨(R u71 Z742 71),Z1659,Z2753,(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z183,Z4090,Z183,Z183⟩,Z943,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z424 65),(R u7 Z1145 7),(R (R Z2376 u106 106) u126 126),Z3525⟩,⟨(R Z598 u92 92),Z1411,Z2613,(R Z3922 u106 106)⟩,⟨Z772,(R (R Z1762 u106 106) u114 114),Z2808,(R Z4000 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,Z799,Z1847,Z2862⟩,⟨⟨(R Z295 u69 69),Z4116,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z992 u148 148),Z2059,Z3322⟩,⟨Z494,(R Z1205 u22 22),Z2411,Z3666⟩,⟨Z658,(R u95 Z1585 95),Z2656,Z3947⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4057,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z833 u145 145),(R u101 Z1891 101),Z2907⟩,⟨⟨(R u71 Z331 71),(R (R Z4137 u106 106) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1048 u5 5) u22 22),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3386⟩,⟨Z529,Z1227,Z2463,Z3824⟩,⟨(R Z704 u94 94),(R u95 Z1605 95),(R (R Z2697 u114 114) u124 124),Z3966⟩⟩,⟨⟨⟨Z156,(R Z4076 u124 124),Z156,Z156⟩,(R Z913 u114 114),(R u101 Z1937 101),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z367 71),(R Z4166 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1114,(R (R Z2273 u106 106) u124 124),Z3471⟩,⟨(R (R Z572 u44 44) u140 140),(R (R (R Z1363 u31 31) u59 59) u155 155),(R u57 (R u50 Z2497 50) 57),Z3908⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1678 1) 37),(R u62 (R u50 Z2764 50) 62),Z3985⟩⟩,⟨⟨⟨Z187,Z4096,Z187,Z187⟩,Z948,Z2022,(R u95 Z3246 95)⟩,⟨Z444,(R u95 (R u71 Z1163 71) 95),Z2382,Z3551⟩,⟨(R Z621 u5 5),Z1447,(R (R Z2620 u59 59) u179 179),Z3926⟩,⟨Z776,Z1787,Z2821,(R Z4004 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4043,(R u1 Z37 1),(R u1 Z37 1)⟩,Z803,Z1854,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u7 Z312 7),Z4122,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z996 u148 148),(R u57 Z2076 57),Z3327⟩,⟨Z500,Z1212,Z2420,Z3690⟩,⟨Z679,(R u95 Z1590 95),(R u50 Z2660 50),(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z87,(R Z4062 u124 124),Z87,Z87⟩,(R (R Z859 u89 89) u113 113),(R u101 Z1898 101),Z2911⟩,⟨⟨(R u7 Z339 7),Z4143,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1054,(R (R Z2217 u105 105) u123 123),Z3413⟩,⟨Z540,Z1233,Z2475,Z3868⟩,⟨(R u7 Z714 7),(R (R (R Z1628 u31 31) u64 64) u160 160),(R u37 Z2712 37),Z3970⟩⟩,⟨⟨⟨Z161,Z4082,Z161,Z161⟩,Z921,(R u101 Z1941 101),(R u57 Z3124 57)⟩,⟨Z386,(R Z1124 u94 94),(R u37 Z2291 37),Z3488⟩,⟨Z581,(R u95 Z1384 95),(R u50 Z2548 50),Z3913⟩,⟨Z761,(R u50 Z1724 50),Z2783,Z3989⟩⟩,⟨⟨⟨Z191,Z4102,Z191,Z191⟩,Z956,Z2029,Z3298⟩,⟨Z455,(R u95 (R u71 Z1172 71) 95),Z2388,Z3602⟩,⟨Z628,(R u95 Z1487 95),(R (R Z2642 u113 113) u123 123),Z3932⟩,⟨Z780,Z1813,Z2830,(R (R Z4008 u22 22) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4014 u22 22) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,Z790,Z1828,Z2837⟩,⟨⟨Z287,Z4107,Z287,Z287⟩,Z968,Z2049,(R (R Z3312 u124 124) u126 126)⟩,⟨(R u90 Z472 90),Z1189,Z2398,Z3644⟩,⟨Z637,(R u62 Z1516 62),Z2647,Z3939⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4050,(R u1 Z45 1),(R u1 Z45 1)⟩,Z811,Z1867,Z2887⟩,⟨⟨(R u71 Z319 71),(R Z4127 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1021 u92 92),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3357⟩,⟨Z515,Z1220,Z2435,Z3753⟩,⟨Z687,(R u95 Z1597 95),Z2665,(R Z3957 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4068,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z891,(R u37 Z1908 37),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z344 7),(R Z4150 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1072 u69 69),(R (R Z2222 u105 105) u123 123),Z3427⟩,⟨Z547,(R u57 Z1253 57),Z2483,Z3899⟩,⟨(R u71 Z733 71),(R u95 Z1641 95),(R u101 Z2736 101),Z3976⟩⟩,⟨⟨⟨Z180,Z4087,Z180,Z180⟩,Z932,(R u37 (R u7 Z1973 7) 37),(R (R u62 (R (R Z3183 u46 46) u58 58) 62) u190 190)⟩,⟨(R Z410 u137 137),(R u7 Z1132 7),(R (R Z2325 u105 105) u125 125),Z3519⟩,⟨(R Z595 u92 92),Z1402,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3919⟩,⟨Z769,(R u50 Z1732 50),(R (R Z2805 u114 114) u126 126),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,Z796,(R (R Z1843 u44 44) u164 164),Z2856⟩,⟨⟨Z291,Z4113,Z291,Z291⟩,Z976,Z2055,Z3318⟩,⟨(R u90 Z483 90),Z1201,Z2407,Z3661⟩,⟨(R Z649 u69 69),(R u95 Z1582 95),(R u50 Z2651 50),Z3944⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4054,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z825 1),(R u37 (R Z1888 u5 5) 37),Z2902⟩,⟨⟨(R u71 Z327 71),(R Z4133 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1044 u5 5) u22 22),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3382⟩,⟨Z523,Z1224,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3820⟩,⟨(R Z701 u94 94),(R u95 Z1602 95),Z2683,Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4072,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z902,(R u101 Z1934 101),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R u71 Z364 71),Z4161,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1108,Z2267,Z3446⟩,⟨(R (R Z569 u44 44) u140 140),(R (R (R u90 (R Z1335 u89 89) 90) u92 92) u94 94),Z2487,Z3905⟩,⟨(R u95 (R u71 Z745 71) 95),(R u37 (R u1 Z1666 1) 37),(R u50 Z2754 50),Z3982⟩⟩,⟨⟨⟨Z184,Z4093,Z184,Z184⟩,Z944,(R u101 (R u71 Z1999 71) 101),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R (R Z436 u89 89) u105 105),(R u7 Z1148 7),(R (R Z2378 u106 106) u126 126),Z3545⟩,⟨Z599,Z1412,(R (R Z2615 u59 59) u179 179),Z3923⟩,⟨Z773,(R (R Z1763 u106 106) u114 114),Z2811,(R Z4001 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4040,(R u65 Z33 65),(R u65 Z33 65)⟩,Z800,Z1849,Z2863⟩,⟨⟨(R Z296 u69 69),Z4117,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z993 u148 148),(R u57 Z2067 57),Z3323⟩,⟨Z496,(R Z1206 u22 22),Z2414,Z3668⟩,⟨Z664,(R u95 Z1586 95),Z2657,Z3948⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4058,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z840 65),(R u101 Z1892 101),Z2908⟩,⟨⟨(R u71 Z332 71),(R Z4139 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1050,Z2201,Z3388⟩,⟨Z531,Z1228,Z2464,Z3825⟩,⟨Z705,Z1606,Z2700,Z3967⟩⟩,⟨⟨⟨Z157,Z4078,Z157,Z157⟩,Z917,(R u101 Z1938 101),(R u57 Z3117 57)⟩,⟨(R u71 Z368 71),Z1115,(R (R Z2275 u106 106) u124 124),Z3472⟩,⟨Z574,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u57 Z2499 57),Z3909⟩,⟨(R u95 (R u71 Z751 71) 95),(R u101 (R u65 Z1692 65) 101),(R u50 Z2765 50),Z3986⟩⟩,⟨⟨⟨Z188,(R Z4097 u124 124),Z188,Z188⟩,Z950,Z2025,(R u95 Z3247 95)⟩,⟨Z447,(R u71 Z1167 71),Z2383,Z3559⟩,⟨(R Z623 u5 5),(R (R Z1469 u31 31) u157 157),Z2630,Z3929⟩,⟨Z777,Z1788,Z2824,(R Z4005 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4045,(R u1 Z38 1),(R u1 Z38 1)⟩,Z804,Z1862,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u7 Z314 7),Z4123,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1017 u92 92),Z2126,Z3328⟩,⟨Z503,Z1213,Z2421,Z3691⟩,⟨Z680,(R u95 Z1591 95),(R u50 Z2661 50),Z3952⟩⟩,⟨⟨⟨Z88,Z4064,Z88,Z88⟩,Z864,(R u101 Z1899 101),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z340 7),(R Z4144 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1056,(R Z2218 u105 105),Z3415⟩,⟨Z541,Z1234,Z2477,Z3895⟩,⟨(R u7 Z716 7),(R (R (R Z1629 u31 31) u64 64) u160 160),(R u37 Z2716 37),(R Z3971 u106 106)⟩⟩,⟨⟨⟨Z163,Z4083,Z163,Z163⟩,Z922,Z1957,(R u62 Z3167 62)⟩,⟨Z387,(R Z1126 u94 94),(R (R Z2299 u46 46) u173 173),Z3491⟩,⟨Z583,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u50 Z2553 50),Z3914⟩,⟨Z762,(R u50 Z1726 50),Z2795,(R Z3990 u106 106)⟩⟩,⟨⟨⟨Z247,Z4103,Z247,Z247⟩,Z958,Z2030,Z3299⟩,⟨Z458,(R u71 Z1174 71),Z2389,Z3603⟩,⟨Z629,(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2643 u113 113),(R Z3933 u124 124)⟩,⟨Z782,Z1814,Z2832,(R Z4009 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4016 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,Z791,Z1831,Z2839⟩,⟨⟨Z288,Z4109,Z288,Z288⟩,Z969,Z2051,(R (R Z3313 u124 124) u126 126)⟩,⟨Z477,Z1191,Z2401,Z3645⟩,⟨Z641,(R (R Z1521 u22 22) u26 26),(R u50 Z2648 50),Z3940⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4051,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z814 1),Z1868,Z2888⟩,⟨⟨(R u71 Z320 71),Z4130,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1022 u92 92),Z2170,Z3359⟩,⟨Z519,Z1221,Z2444,Z3754⟩,⟨Z689,(R u95 Z1598 95),Z2667,Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4069,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u90 Z892 90),(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z361 71),Z4152,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1075 u69 69),Z2254,Z3430⟩,⟨Z548,(R u57 Z1254 57),Z2484,Z3900⟩,⟨(R u71 Z736 71),(R u95 Z1642 95),(R u101 Z2742 101),(R Z3977 u124 124)⟩⟩,⟨⟨⟨Z181,Z4088,Z181,Z181⟩,Z935,(R u37 (R u7 Z1974 7) 37),(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z415 65),(R u7 Z1135 7),Z2359,Z3522⟩,⟨(R Z596 u92 92),Z1403,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3920⟩,⟨Z770,Z1734,Z2806,(R Z3996 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4037,(R u65 Z26 65),(R u65 Z26 65)⟩,Z797,(R (R Z1844 u44 44) u164 164),Z2858⟩,⟨⟨Z292,(R Z4114 u106 106),Z292,Z292⟩,Z979,Z2056,Z3319⟩,⟨(R Z488 u106 106),Z1202,Z2408,Z3663⟩,⟨(R Z651 u69 69),(R u95 Z1583 95),Z2652,Z3945⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4055,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z827 1),(R u101 Z1889 101),Z2903⟩,⟨⟨(R u71 Z328 71),(R Z4135 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1046 u5 5) u22 22),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3384⟩,⟨Z525,Z1225,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3821⟩,⟨(R Z702 u94 94),(R u95 Z1603 95),Z2692,Z3964⟩⟩,⟨⟨⟨Z141,Z4074,Z141,Z141⟩,(R u90 Z904 90),(R u101 Z1935 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u71 Z365 71),(R Z4162 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1109,(R (R Z2270 u106 106) u124 124),Z3449⟩,⟨(R (R Z570 u44 44) u140 140),Z1341,(R u57 (R u50 Z2490 50) 57),Z3906⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1672 1) 37),(R u62 Z2755 62),Z3983⟩⟩,⟨⟨⟨Z185,Z4094,Z185,Z185⟩,Z945,(R u101 (R u71 Z2000 71) 101),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z440,(R (R Z1151 u31 31) u151 151),(R (R Z2380 u106 106) u126 126),Z3546⟩,⟨Z609,Z1413,(R (R Z2616 u59 59) u179 179),Z3924⟩,⟨Z774,Z1765,Z2815,(R Z4002 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4041 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z801,Z1852,Z2869⟩,⟨⟨(R u7 Z303 7),Z4118,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z994 u148 148),(R u57 Z2070 57),Z3324⟩,⟨Z497,Z1209,Z2415,Z3670⟩,⟨(R (R Z674 u46 46) u142 142),(R u95 Z1588 95),(R u50 Z2658 50),Z3949⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4060,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z843 65),(R u101 Z1895 101),Z2909⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4140,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1051,Z2205,Z3390⟩,⟨Z535,Z1229,Z2465,Z3854⟩,⟨(R u7 Z707 7),Z1620,(R u37 Z2703 37),Z3968⟩⟩,⟨⟨⟨Z158,Z4079,Z158,Z158⟩,Z918,(R u101 Z1939 101),(R u57 Z3118 57)⟩,⟨(R u71 Z369 71),Z1121,Z2276,Z3473⟩,⟨Z576,(R (R Z1365 u59 59) u155 155),(R u57 Z2503 57),Z3910⟩,⟨Z758,(R u101 (R u65 Z1698 65) 101),(R u62 Z2767 62),Z3987⟩⟩,⟨⟨⟨Z189,(R Z4098 u124 124),Z189,Z189⟩,Z952,Z2026,(R u95 Z3257 95)⟩,⟨Z451,(R u95 (R u71 Z1169 71) 95),Z2385,Z3599⟩,⟨(R Z625 u5 5),(R (R Z1470 u31 31) u157 157),Z2639,Z3930⟩,⟨Z778,Z1791,Z2827,(R Z4006 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4046,(R u1 Z39 1),(R u1 Z39 1)⟩,Z805,Z1864,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u7 Z315 7),Z4124,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1018 u92 92),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3351⟩,⟨Z509,Z1215,Z2424,Z3694⟩,⟨Z682,(R u95 Z1592 95),(R u50 Z2662 50),Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4065,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u50 Z868 50),(R u101 Z1901 101),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z341 7),Z4146,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1058,(R (R Z2219 u105 105) u123 123),Z3417⟩,⟨Z544,(R u57 Z1248 57),Z2478,Z3896⟩,⟨(R u7 Z720 7),(R (R (R Z1630 u31 31) u64 64) u160 160),(R u37 Z2719 37),Z3972⟩⟩,⟨⟨⟨Z164,Z4084,Z164,Z164⟩,Z924,Z1958,(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z389 1),(R Z1127 u94 94),(R u101 Z2304 101),Z3495⟩,⟨Z587,Z1399,(R u50 Z2560 50),Z3915⟩,⟨Z764,Z1727,(R (R Z2800 u114 114) u126 126),Z3991⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4104,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z961,Z2031,Z3300⟩,⟨(R Z461 u26 26),(R u95 (R u71 Z1175 71) 95),Z2392,Z3604⟩,⟨Z631,Z1503,(R (R Z2644 u113 113) u123 123),(R Z3934 u124 124)⟩,⟨Z785,Z1817,Z2833,(R Z4010 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295020 ok2295020)
