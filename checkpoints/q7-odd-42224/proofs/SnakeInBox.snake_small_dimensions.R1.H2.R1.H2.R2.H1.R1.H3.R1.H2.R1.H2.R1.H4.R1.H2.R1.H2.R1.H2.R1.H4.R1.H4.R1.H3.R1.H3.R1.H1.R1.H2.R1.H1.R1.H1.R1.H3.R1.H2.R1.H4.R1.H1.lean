import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2451689 : Store4 := (node (node (node (node (node (lf 155653) (lf 7449485359) (lf 123709890863261) (lf 3178789)) (node (lf 5435957261) (lf 106115691372719) (lf 130857454854342) (lf 15436144742)) (node (lf 7969822190145161576596) (lf 8560262138234951729288) (lf 139104396091565) (lf 12214460470)) (node (lf 811043) (lf 50583441129540) (lf 7986667575) (lf 139653412798566))) (node (node (lf 565253) (lf 62125695639569) (lf 123710025195679) (lf 3227975)) (node (lf 14027202705) (lf 1153027620231119024) (lf 57731273269289) (lf 126454038577176)) (node (lf 990879889489084564) (lf 7315497029) (lf 69826438291503) (lf 15436611686)) (node (lf 56628540153895) (lf 999917878962077846) (lf 141304358887647) (lf 56628540153895))) (node (node (lf 9740205152083120300036) (lf 132504104607913) (lf 53332555735073) (lf 3244383)) (node (lf 47830433718291) (lf 11953940561512800755716) (lf 128108474212521) (lf 2064540)) (node (lf 10671579287) (lf 1695943) (lf 62129856946257) (lf 16913072200)) (node (lf 1384489) (lf 794713) (lf 1157564759124345056) (lf 1384489))) (node (node (lf 918828891648401540) (lf 106115288719529) (lf 13060772241828668530722) (lf 3342703)) (node (lf 118209782210711) (lf 44535120453641) (lf 15906726059) (lf 12215222326)) (node (lf 123705863954585) (lf 123709085556881) (lf 974931) (lf 125358687682646)) (node (lf 1342130966160039970) (lf 123159866572952) (lf 3162383) (lf 1342130966160039970)))) (node (node (node (lf 1106053) (lf 7449600047) (lf 1826911) (lf 3326247)) (node (lf 3288604689) (lf 140200686117023) (lf 1071984270166769830) (lf 10470227992)) (node (lf 1269787) (lf 1679555) (lf 130307497500845) (lf 125356540198966)) (node (lf 6778331171) (lf 6174736452) (lf 1007723) (lf 6778331171))) (node (node (lf 1237127) (lf 106114751783085) (lf 140202699612375) (lf 3162443)) (node (lf 45081721749523) (lf 1153027619828400288) (lf 7584161865) (lf 11275567144)) (node (lf 1302559) (lf 14027432077) (lf 140203907735787) (lf 14362894422)) (node (lf 10846928735012546469922) (lf 122060220711062) (lf 1153061708313116862) (lf 10846928735012546469922))) (node (node (lf 92919001391241) (lf 34638307581975) (lf 436899747296051232) (lf 3342687)) (node (lf 30238650327059) (lf 918844288368394372) (lf 1049465172316979368) (lf 12886278184)) (node (lf 14966579351) (lf 53331750395977) (lf 508967238012370992) (lf 15033172047)) (node (lf 468400752277372936) (lf 729113) (lf 3195139) (lf 468400752277372936))) (node (node (lf 1216014783430770704) (lf 101717040758936) (lf 6778806341) (lf 10201653272)) (node (lf 48380659310614) (lf 3837319128084159971336) (lf 62129722712165) (lf 1409103)) (node (lf 123705863938201) (lf 132505178546321) (lf 67078128943186) (lf 139652339056726)) (node (lf 128654538793122) (lf 14967087323) (lf 3293455) (lf 128654538793122)))) (node (node (node (lf 1204359) (lf 11745452199) (lf 53332690001951) (lf 3178801)) (node (lf 9731940489) (lf 1144019871287591070) (lf 7047274597) (lf 12886147096)) (node (lf 120407060603027) (lf 1925315) (lf 62129856929895) (lf 139650191573046)) (node (lf 6778331141) (lf 52232641372183) (lf 140754468831452) (lf 6778331141))) (node (node (lf 22541666164741) (lf 132504104607919) (lf 8265145767599913156766) (lf 3293515)) (node (lf 84672462880915) (lf 5167980613) (lf 132506789404901) (lf 1597596)) (node (lf 2080595991) (lf 14832738445) (lf 140203773485287) (lf 16107724912)) (node (lf 127004935774371) (lf 729175) (lf 141304359002305) (lf 127004935774371))) (node (node (lf 6198790635083801870468) (lf 101717107859607) (lf 9445746397716005126304) (lf 3178861)) (node (lf 10256777044239291965458) (lf 1468229558850879559) (lf 7315742819) (lf 13892911144)) (node (lf 53328528793625) (lf 62128917192777) (lf 9445818464107210014928) (lf 15436734566)) (node (lf 828759099802173576) (lf 5973286937) (lf 3285391) (lf 828759099802173576))) (node (node (lf 1302663) (lf 1564735) (lf 1892455) (lf 12214919222)) (node (lf 84122774184073) (lf 128107668906183) (lf 139104396091627) (lf 15302230116)) (node (lf 106113677861009) (lf 8855378520966094717072) (lf 974951) (lf 16913268832)) (node (lf 1062946280693907596) (lf 1810525) (lf 3277079) (lf 1062946280693907596)))) (node (node (node (lf 1597603) (lf 16040452263) (lf 105784551419033653416149022) (lf 3178821)) (node (lf 11879456905) (lf 141300197744817) (lf 62129454243913) (lf 13892780056)) (node (lf 121506572230797) (lf 5436448837) (lf 62129856897071) (lf 1695936)) (node (lf 30239321546787) (lf 4353854988144777674774) (lf 572024230805094462) (lf 30239321546787))) (node (node (lf 40134926016521) (lf 106114751766673) (lf 1843297) (lf 3178845)) (node (lf 85771907383428) (lf 4899512325) (lf 132506789404841) (lf 15033663584)) (node (lf 3468267126628559306774) (lf 647239) (lf 9372026984762365821102) (lf 123158724870216)) (node (lf 127005875298467) (lf 5973401673) (lf 141304224686305) (lf 127005875298467))) (node (node (lf 147339658502148) (lf 104465954168982) (lf 7181475939) (lf 3211631)) (node (lf 118208171548823) (lf 8486430125394151096454) (lf 8255299691) (lf 126455112319016)) (node (lf 88521357631641) (lf 101553310987325458780586000) (lf 9445818464106941382832) (lf 2064591)) (node (lf 8560118009301034123400) (lf 123709622395033) (lf 3178761) (lf 8560118009301034123400))) (node (node (lf 1695919) (lf 8523341871) (lf 4353927054535982596134) (lf 1695879)) (node (lf 119307280490633) (lf 128107668906121) (lf 139104127639725) (lf 17047060606)) (node (lf 8264866511433774596240) (lf 679955) (lf 8523800663) (lf 16913301604)) (node (lf 1433647) (lf 139103322218715) (lf 3178785) (lf 1433647))))) (node (node (node (node (lf 286725) (lf 3154468903) (lf 139103322218653) (lf 3211559)) (node (lf 2214731785) (lf 106115691372703) (lf 130857454854310) (lf 16107233392)) (node (lf 7969822186296669536392) (lf 8560262142083443769480) (lf 132507057627309) (lf 13893025846)) (node (lf 2886000675) (lf 6174736466) (lf 8523833451) (lf 16913399920))) (node (node (lf 10000343173) (lf 1369121227842846736) (lf 140202833862871) (lf 3260743)) (node (lf 7674638256168252833928) (lf 1153027620231119008) (lf 7584161893) (lf 131951596797976)) (node (lf 990879889489084556) (lf 7315628109) (lf 110620845065368920025317422) (lf 16107700336)) (node (lf 30239724199971) (lf 122060287959190) (lf 140754603065566) (lf 30239724199971))) (node (node (lf 9740205152083657170948) (lf 132503030800529) (lf 436900847076180048) (lf 3277151)) (node (lf 30238650343447) (lf 125907840344261) (lf 132506789159081) (lf 17046929534)) (node (lf 12819095707) (lf 1827023) (lf 62129856716849) (lf 139651399532616)) (node (lf 3288670247) (lf 6510288921) (lf 1157564758318907584) (lf 3288670247))) (node (node (lf 253969) (lf 106115288719513) (lf 1876069) (lf 3252619)) (node (lf 6715326495144419672198) (lf 3837319128084159971396) (lf 16040943787) (lf 1573036)) (node (lf 123708011454623) (lf 132505178579089) (lf 1007715) (lf 126458199326806)) (node (lf 96218878664867) (lf 1794139) (lf 3211535) (lf 96218878664867)))) (node (node (node (lf 1204357) (lf 11879702695) (lf 53332690034775) (lf 3195179)) (node (lf 5436088337) (lf 140200551833775) (lf 130857387475110) (lf 92369177608216)) (node (lf 1270064574955216914) (lf 1794253) (lf 139104127393965) (lf 126456051843126)) (node (lf 827427) (lf 1761367) (lf 1007707) (lf 827427))) (node (node (lf 1368199) (lf 132503030849709) (lf 122610245099679) (lf 3195211)) (node (lf 10134659219) (lf 1614019) (lf 7584161833) (lf 1409180)) (node (lf 2214846487) (lf 14832738501) (lf 140203907735783) (lf 15033983072)) (node (lf 10847144907794660253730) (lf 1777753) (lf 140203706269886) (lf 10847144907794660253730))) (node (node (lf 110511187435657) (lf 64875347238950) (lf 141302345474265) (lf 3195235)) (node (lf 47832446984211) (lf 1630279) (lf 1080992018976014504) (lf 13087604776)) (node (lf 14966841503) (lf 62127843418185) (lf 508966138500743216) (lf 15301640271)) (node (lf 97318121824393) (lf 6510288969) (lf 3227907) (lf 97318121824393))) (node (node (lf 1187975) (lf 1007679) (lf 7315693637) (lf 1278087)) (node (lf 48380189523976) (lf 3837319128084159954952) (lf 62129722662989) (lf 1695916)) (node (lf 106113677893777) (lf 132506252353681) (lf 2072805) (lf 125359358771296)) (node (lf 130304007577741) (lf 14832853147) (lf 3326223) (lf 130304007577741)))) (node (node (node (lf 1335431) (lf 12819226795) (lf 69825498701855) (lf 3309873)) (node (lf 10805715085) (lf 1144019320927797406) (lf 57731273498697) (lf 13087473688)) (node (lf 119857371906203) (lf 1925339) (lf 69826572574827) (lf 1597632)) (node (lf 827397) (lf 4353854988144777773126) (lf 2089087) (lf 827397))) (node (node (lf 40133852209157) (lf 106114751766697) (lf 9371954918371161129118) (lf 3342667)) (node (lf 86321931657363) (lf 55530505183301) (lf 128108608659657) (lf 13423050824)) (node (lf 4228112407) (lf 15906480269) (lf 140203773485231) (lf 2064579)) (node (lf 100617059377319) (lf 5973401625) (lf 141304358904033) (lf 100617059377319))) (node (node (lf 7379382255801213173892) (lf 105015642742935) (lf 9445746397715736690848) (lf 3195245)) (node (lf 100615582834835) (lf 1468229559387799623) (lf 8255283307) (lf 117659019165736)) (node (lf 53328528744465) (lf 53331750363153) (lf 9445818464107210014896) (lf 16107044943)) (node (lf 1044936280432255142) (lf 123709622509769) (lf 3293443) (lf 1044936280432255142))) (node (node (lf 1433735) (lf 4228309039) (lf 61029808365639) (lf 1572999)) (node (lf 101715094462613) (lf 114912455598217) (lf 132507057873069) (lf 15436447846)) (node (lf 123705863905425) (lf 8855446076609906966672) (lf 974935) (lf 139653010145376)) (node (lf 1062946280693907596) (lf 6510321755) (lf 3326231) (lf 1062946280693907596)))) (node (node (node (lf 873787397950718084) (lf 16040583343) (lf 105785658223678075989245982) (lf 3195205)) (node (lf 14026940553) (lf 141300197695665) (lf 62129454243881) (lf 117657945423896)) (node (lf 121506840682637) (lf 6241787981) (lf 69826572574767) (lf 14362869846)) (node (lf 56627600613411) (lf 122610110881991) (lf 572024230804963390) (lf 56627600613411))) (node (node (lf 40134926082057) (lf 132504104607917) (lf 53332690051153) (lf 3244381)) (node (lf 1237015) (lf 6778626117) (lf 128108608430249) (lf 15302099044)) (node (lf 10805829783) (lf 778319) (lf 9372026984762097385646) (lf 125357748158536)) (node (lf 127005875364007) (lf 48934106505241) (lf 141304224686273) (lf 127005875364007))) (node (node (lf 95118293082253) (lf 101167352037526) (lf 6778806307) (lf 3244399)) (node (lf 118209782161559) (lf 8486466157489704943750) (lf 7449960491) (lf 131952670539816)) (node (lf 106113677910173) (lf 101553901283135817486237712) (lf 9445818463007429755056) (lf 17046683727)) (node (lf 1044936280432255112) (lf 123159866687688) (lf 3211529) (lf 1044936280432255112))) (node (node (lf 927837191354318982) (lf 8523341855) (lf 4353900032388126785574) (lf 14362402902)) (node (lf 119309428007061) (lf 8560262142083443769540) (lf 139104396091621) (lf 12886392886)) (node (lf 8265006124671624773776) (lf 6107619411) (lf 8523800631) (lf 139653278580836)) (node (lf 3288719403) (lf 123709890977949) (lf 3244321) (lf 3288719403))))) (node (node (node (node (lf 286739) (lf 7449468971) (lf 139103053652125) (lf 3227943)) (node (lf 3288473609) (lf 140200686117047) (lf 1071984270166769830) (lf 2064519)) (node (lf 7969822190145161576584) (lf 876635) (lf 139104127590605) (lf 117659958689846)) (node (lf 11476983971) (lf 5906251844) (lf 8523833435) (lf 139654083887216))) (node (node (lf 13221601413) (lf 1369155862660497424) (lf 123710025162911) (lf 3293511)) (node (lf 1812127763) (lf 1153027620231053472) (lf 7047258185) (lf 16912678936)) (node (lf 990878240020267148) (lf 14027432133) (lf 110621361574202983892762670) (lf 2064576)) (node (lf 56628540137507) (lf 118761685827734) (lf 140754603065534) (lf 56628540137507))) (node (node (lf 92919001325701) (lf 132504104607889) (lf 436900847076180000) (lf 3293535)) (node (lf 47830836387863) (lf 112713432342661) (lf 1080992019110461640) (lf 11544100904)) (node (lf 14966579355) (lf 1958095) (lf 508967238281003088) (lf 14362001487)) (node (lf 2751782921) (lf 729161) (lf 3162371) (lf 2751782921))) (node (node (lf 385041) (lf 101717107875993) (lf 59930162520133) (lf 3187075)) (node (lf 1253401) (lf 3246987285079943315464) (lf 130857723322538) (lf 1597612)) (node (lf 88521223381137) (lf 132506252353737) (lf 1007699) (lf 131955757547606)) (node (lf 129204361732267) (lf 6376104027) (lf 3244303) (lf 129204361732267)))) (node (node (node (lf 1335429) (lf 12819243183) (lf 69825498701915) (lf 3244331)) (node (lf 5436219409) (lf 140200551833759) (lf 1908841) (lf 11543969816)) (node (lf 87421711769747) (lf 1925325) (lf 8855504637150434525356) (lf 131953610063926)) (node (lf 335877) (lf 52232775720983) (lf 17249050861) (lf 335877))) (node (node (lf 1630343) (lf 106114751783081) (lf 140202699612319) (lf 3244363)) (node (lf 10403094675) (lf 1630403) (lf 62129453998121) (lf 12215091254)) (node (lf 4228128799) (lf 13758931085) (lf 132507192058031) (lf 15302418532)) (node (lf 10847144912193109418018) (lf 6510288983) (lf 141304359002353) (lf 10847144912193109418018))) (node (node (lf 110512261177481) (lf 64875347238934) (lf 9445746397716005191888) (lf 3228003)) (node (lf 47832447049751) (lf 56630687899719) (lf 1925227) (lf 109962437656616)) (node (lf 8191210140627843104918) (lf 62128917192781) (lf 132507192107185) (lf 15302516836)) (node (lf 101716168335497) (lf 53332287234073) (lf 3252619) (lf 101716168335497))) (node (node (lf 1302673) (lf 1007643) (lf 486445941139456068) (lf 11275395112)) (node (lf 396334361072549896) (lf 110514274869385) (lf 13429734148749317144652) (lf 14362706006)) (node (lf 123705863938193) (lf 8855446076609906966728) (lf 2064612) (lf 126458870415456)) (node (lf 96768634470540) (lf 14967070875) (lf 3211543) (lf 96768634470540)))) (node (node (node (lf 1335443) (lf 16040452267) (lf 69825364451415) (lf 3326257)) (node (lf 14026940557) (lf 106115691389105) (lf 57731273498665) (lf 109961363914776)) (node (lf 119857371898002) (lf 1053962173398220994) (lf 62129856929839) (lf 13423345736)) (node (lf 1315106069458206724) (lf 4353854988144777773078) (lf 69826438225983) (lf 1315106069458206724))) (node (node (lf 22541666230281) (lf 97318390276241) (lf 9371954918370892693662) (lf 3178833)) (node (lf 86321931657349) (lf 42336097181701) (lf 128108608659625) (lf 1695900)) (node (lf 6375596055) (lf 8707854109071898083468) (lf 140203773452463) (lf 17047249022)) (node (lf 127005338443943) (lf 6510288983) (lf 141304358904001) (lf 127005338443943))) (node (node (lf 7379454317793297612932) (lf 855785096552431766) (lf 9445746396616225063072) (lf 3309933)) (node (lf 118207768879251) (lf 127008023060679) (lf 7315742763) (lf 123156577386536)) (node (lf 1297054836638023696) (lf 62127843385361) (lf 8892402629997261095088) (lf 16107823216)) (node (lf 1044931881915957384) (lf 123709622509721) (lf 3326211) (lf 1044931881915957384))) (node (node (lf 1433759) (lf 4228309023) (lf 61029808136231) (lf 1597575)) (node (lf 88520954929289) (lf 119310502109321) (lf 139104127639781) (lf 16107536496)) (node (lf 123708011454617) (lf 712787) (lf 974903) (lf 126459138850916)) (node (lf 129753983303820) (lf 6510321741) (lf 3195163) (lf 129753983303820)))) (node (node (node (lf 73733) (lf 1450033) (lf 123710025195735) (lf 3227973)) (node (lf 11879587985) (lf 141300197695649) (lf 7047274569) (lf 123155503644696)) (node (lf 121506572181645) (lf 7315529805) (lf 69826438324327) (lf 15033958496)) (node (lf 30239724216359) (lf 122609976533143) (lf 572024230268092478) (lf 30239724216359))) (node (node (lf 9740061028098951421956) (lf 132503030833297) (lf 53332690051105) (lf 3277149)) (node (lf 17044108140563) (lf 5167947781) (lf 132506789388489) (lf 15436316774)) (node (lf 12819112095) (lf 909391) (lf 9372022478413690945710) (lf 126457259802696)) (node (lf 6715398561535624495238) (lf 5973401625) (lf 141304224555201) (lf 6715398561535624495238))) (node (node (lf 95118293049477) (lf 855785096552431766) (lf 7181492323) (lf 3285391)) (node (lf 100615985488019) (lf 1646665) (lf 4501501009324950700074) (lf 16912810024)) (node (lf 123705863954589) (lf 123709085556937) (lf 1007735) (lf 17047347326)) (node (lf 1400875) (lf 123159866687640) (lf 3326217) (lf 1400875))) (node (node (lf 1187857) (lf 69823216672815) (lf 4353927054535982366758) (lf 15033491552)) (node (lf 6789122479188201341064) (lf 7969930299079227113608) (lf 132507057823917) (lf 13087719478)) (node (lf 1335331) (lf 5839151123) (lf 7986798679) (lf 131956831289446)) (node (lf 3288719399) (lf 139103053766813) (lf 3277089) (lf 3288719399))))) (node (node (node (node (lf 141839281831940) (lf 7449468967) (lf 1135030266232520908) (lf 3309863)) (node (lf 5435957257) (lf 140200686117039) (lf 127558852591782) (lf 17046757502)) (node (lf 7969822190145161560200) (lf 1486246157188972620) (lf 139104127590573) (lf 123157516910646)) (node (lf 335907) (lf 6174687300) (lf 1040507) (lf 17047715966))) (node (node (lf 1122439) (lf 97318524526761) (lf 140202833862815) (lf 3342663)) (node (lf 5570224147) (lf 9445602264933327044768) (lf 7047258153) (lf 139648178307096)) (node (lf 990879889489035404) (lf 14832771277) (lf 132507192090855) (lf 17047224446)) (node (lf 56628540203047) (lf 999917878962077846) (lf 140754602934462) (lf 56628540203047))) (node (node (lf 110512261111941) (lf 1499191) (lf 436900846807679008) (lf 3318163)) (node (lf 47832447000599) (lf 125907571875973) (lf 1080992019110461608) (lf 100066832859176)) (node (lf 12819095703) (lf 1712209) (lf 508967238281003056) (lf 14362992726)) (node (lf 3288670217) (lf 5973286937) (lf 3187075) (lf 3288670217))) (node (node (lf 385055) (lf 106115288604825) (lf 7315693667) (lf 3219847)) (node (lf 18143619768329) (lf 3837319124235667931144) (lf 1941613) (lf 13423181896)) (node (lf 106113677893785) (lf 123709085524113) (lf 811091) (lf 16913186902)) (node (lf 129204227498147) (lf 6376087579) (lf 3260687) (lf 129204227498147)))) (node (node (node (lf 1597573) (lf 16040468655) (lf 69825498701911) (lf 3309867)) (node (lf 2951695242168969035784) (lf 864796144030826654) (lf 62129454243941) (lf 100065759117336)) (node (lf 120407194837147) (lf 1794255) (lf 1957999) (lf 16912924726)) (node (lf 827433) (lf 52232641470487) (lf 16980484317) (lf 827433))) (node (node (lf 1122313) (lf 132503030849705) (lf 140202699579551) (lf 3260747)) (node (lf 10403111059) (lf 1613893) (lf 7047028777) (lf 1573020)) (node (lf 6375612447) (lf 15906611405) (lf 140203907735727) (lf 15436636262)) (node (lf 100616656707747) (lf 5973401673) (lf 141304359002337) (lf 100616656707747))) (node (node (lf 110512261243017) (lf 64874877337622) (lf 9445746397716005191840) (lf 3260771)) (node (lf 10256777031044749778962) (lf 1468220762757857351) (lf 7449976939) (lf 11274936360)) (node (lf 1318945) (lf 53331750395921) (lf 132507191877809) (lf 15435874383)) (node (lf 128105521160329) (lf 6510288921) (lf 3260675) (lf 128105521160329))) (node (node (lf 1433745) (lf 67074370387994) (lf 129757943210180) (lf 1409159)) (node (lf 48380659310600) (lf 119311039013063) (lf 1639370194860933196) (lf 15033794656)) (node (lf 123708011454621) (lf 8265082710607389065360) (lf 1040503) (lf 131956428636256)) (node (lf 129754184655018) (lf 122060556427418) (lf 3227927) (lf 129754184655018)))) (node (node (node (lf 1597587) (lf 12819226791) (lf 69825364418591) (lf 3350935)) (node (lf 10805715081) (lf 106115691389089) (lf 7584161895) (lf 10201194520)) (node (lf 88521223397517) (lf 1679437) (lf 69826572574823) (lf 1572943)) (node (lf 1368103) (lf 4353827965996922093590) (lf 572024230805094494) (lf 1368103))) (node (node (lf 40133852274697) (lf 132503030833321) (lf 9371950412022486253726) (lf 3342673)) (node (lf 83572884127876) (lf 6778593349) (lf 132506789404873) (lf 14362574934)) (node (lf 6375858207) (lf 663631) (lf 8855513644349823500462) (lf 13422420040)) (node (lf 127005875314855) (lf 53332287348761) (lf 141304358772929) (lf 127005875314855))) (node (node (lf 1155085) (lf 104465954168998) (lf 6913040483) (lf 3342701)) (node (lf 100615985504407) (lf 7896134315035445444742) (lf 7449960547) (lf 125355600674856)) (node (lf 1297089471455674384) (lf 62128917192721) (lf 9445818464107209818288) (lf 2064463)) (node (lf 1044936279962468488) (lf 119311441666201) (lf 3350935) (lf 1044936279962468488))) (node (node (lf 1695903) (lf 8523341879) (lf 4353927054535982596166) (lf 1105999)) (node (lf 119307817394327) (lf 128107668971721) (lf 130307900350637) (lf 2064556)) (node (lf 123708011454609) (lf 745555) (lf 8523800679) (lf 131956697071716)) (node (lf 129754184654988) (lf 1567305453124927564) (lf 3244315) (lf 129754184654988)))) (node (node (node (lf 4630585349) (lf 62125695688745) (lf 140202833862875) (lf 3211591)) (node (lf 14027071633) (lf 869299194036617376) (lf 7047274537) (lf 125354526933016)) (node (lf 720662262378037388) (lf 6241755205) (lf 69826438324271) (lf 15302393956)) (node (lf 56628003282983) (lf 122060287959238) (lf 572022031244836926) (lf 56628003282983))) (node (node (lf 9740205143287027277828) (lf 106114751733905) (lf 53332689952801) (lf 3211615)) (node (lf 30238247673875) (lf 6778560517) (lf 132506789388457) (lf 16107405424)) (node (lf 14966595743) (lf 1712335) (lf 1974385) (lf 131954818023496)) (node (lf 8486322024707295297670) (lf 6510288969) (lf 141303419248833) (lf 8486322024707295297670))) (node (node (lf 112711552966797) (lf 104465886920854) (lf 6913024035) (lf 3309935)) (node (lf 118209782145171) (lf 40136939708425) (lf 16040960235) (lf 139649252048936)) (node (lf 106113677910169) (lf 132505178579145) (lf 974947) (lf 123159664394326)) (node (lf 7181033515) (lf 119311374549144) (lf 3326221) (lf 7181033515))) (node (node (lf 2214731789) (lf 69823216672799) (lf 131407143297191) (lf 15301927012)) (node (lf 7969714099905612644488) (lf 8560226109437932765320) (lf 139104396091597) (lf 109963377180726)) (node (lf 319523) (lf 6241804357) (lf 7986798647) (lf 16913317990)) (node (lf 4228259887) (lf 139103322218701) (lf 3326241) (lf 4228259887))))))
set_option maxRecDepth 524288 in
private def p2451689 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189632386248bd319742f445cf8cba173a230c66308c1181633186048bdf198c2f746218cc618822f2c6670bc9192e33387fe8b93199c2e446318cce194a30dc6670c35178633285e088c3193423045e98c9e11822f2c64b08c10c1e318830680d317a403445e18bc201a22e9c5e500d1001e2e980068b9f173c00345d58baa001a3edc0290fb51fce13287f29117222c449462b867a18aa47bc3b110a523ae1d988ea91c7099c47148f5879203ba199c40506651e362bf878c91e712d4237435b866e0d6a291c33d0a45149619e852488370cec20d4419867610621acc33706b118a61a28628903b0d0c40e42c985560b22028c02700a1014e013805286e30cfc1b8436f867e0dba1b9c33f06e50db619f836c81c700a407141bf842206fa29bc3450a6d06f601581bc88670d0c2194539868a14e229dc3450a7510de1a1843688630d0c2184435868610d216dc2ad05b50b5e15682d68a7b0d1429e42d9855a0b6202ac02700a9201e1a18806815f00a405748f18fea16dc21388bd8b5222f422848ef8a2e23b622b847891d70dd4063839490d70b5443545e78bce01a2405c007101617b2474c3790ad1239e063824e8b93172400348e58a2e1662471c0490f91238625384ab0eed1f860f381ee8c0310242d545d7856e0b8a2e2c1ab060e175c304409d813a1f8211ec0df04b1065600381950b8a1994300422b847a08ac03d45cb8216001c2e585f68c570c1c291862b0cce196246fc409073d23761d883c90d35236e070825891b30fa42d348d781b60e8246ac26301ae0962469c68b11a3063c34f48cf831e1dda466c2690551232e1ba8379019d105620b84150f7917e62fc806891930f141e08738918f01a40aa85f98bc219942fc48c589fa11ba461c50f0aa52306037806d0525073e0e782fc917f14c42d248bd868e143c2a448bb8342145c23e43a785aa0e9a2f3c65d0bcd22e61ab82210a9122de134829e909715bc42548b587820f2434e48b3831e1bc2458c3c107621d7a457c34705960bfa44fc5730aea1c12449c893113d22b613882a4915712dc29585589153053c15248a78fea01ec11482a4914b0dd41d883809147051c05847f384b2095c06b87f2914306cc12b489f8ab2156c19784df06292276138889b8a1e166244cc3e9073d20de2b788368fb70a8c15481470fb5225e141828100f5225615782fa91270aac15682fa912308fc3ed488f85160a3403d488d81b60412445c345067e1562444c375072d221e05d84090745221602681d891070dec20583929103016c0b2812690ff19942e280068c3b198c30e487d83fa092a43dc1fd0a8d21e6259848090ef02fc07548758a5612023f1c2610fc521ce11982a08c6718cc183487186a60ba23efc25b04b2085c3ef486f86ea0ebc436c2b7070921ae027830090d3117422f879c90bf00bc42f486785aa1202432c5650705218e06180bf0f45211e15b884690c30d44175485f832e072242ec0c70b02093242dc239045201ea3ccc2230f3201a22f1c5e300d1216622b8476828b051408a482d8a1620b242bc575049521560db825690a70dd41c1485184e20962427c3510891213606f825a909715d4388462d8c5a0c1a424c3f11081211e22b846c908b036c1d24843887a03a2420c3bf107f0adc1c4483d81b6096241dc27104ad20e61e3803b01dd20de2b88780906b036c13282589067087414f433382ce16441998126906309042ad40f581ea0742417c4c30ab518be0d782568ba30c1c2e8862e905b017c0fb482b833a09cc1254829842206140f4482780760f440754825895a0d44174482381b6096a410c2d50966121a40fc171047e099c153481d827e027403d481b89e2154240cc5270901205e20e839e902b035c03d4813883e168a408c50f090508be117807a901f0914118807a901b0da403d4629813a083c03d45c78b8e18a4183480b8cce1722404c4cf09ae11b2403c14507da10ca2cfc375072916762cf855d0b3920162bd827704991fae0ba87ea9007145c2a2480185aa0ea23ffc62b060d1ff621185a68ff709dc39345d78bae18ca3fcc40f0b351fde2d882a30feb0a1c144807a8fe706cc03d47f1846e14042ad47ef8a561692311c65d0c451fb616a83a48fd716f415447e9835e096a3f3c2850b491f9600d82ab055a0c023f1c1b30fb91f8610687df827a01ea3eec28104a91f6e116807a8fb30ec43ebc37507091f5616a84868fa717b42fac6670be91f463e88233046e1c8a3e8c6e304821bd23e7c1e10c16180a3e6c4c103a9182e333860a8f97099c3e4c23303a11f1e2d7871c8f8b1c7c0ba876a8f8709042ac47c184ee166a3dfc5190a221ef603483070bc6199c31547bb896a120a057c141015e038a3dcc1b7090d1ede0d084788f6b13f411e81f7012a156a3d9c02f01d91ec603480410bc219942ec47af8afe093a3d6c6270bd701a42eb85ea837f06140df47ab84760a923d4c16302ee01ea3d3c2af07091e3e2bf878e8f4b016c0fb47a3800e01a42e486670bc5173600385cb8b9a172a3d0c0bb04991e7e15d879d800e0c1c2e586630c591e6e13382a88f33178433286108f2f05b40ae807a8f2b05bc15247938a5e16923c8c4b9036e0762188c31100351e3e0d0824a8f1b069c28c84788f170ed41e7869a8f131e243ba84970eed1e2625184910ef9) (ReplayFast.packedGroup 6 0x1446748d18ad61a7a467c56b11a100164a28005119d241e27d8906919f16442b588cf0a0222ca484c9090a0b1404285897689f713ec28289778eaa006400780170035241e3bb874d09fe00640078906923b24744b6c50112ed167e2b9859e923b1bd427d86f0800b26742b783c90956161c4a9894b0bca25642f185eb0c9200144b682710b22139c0c489790c1708741524005879212ac2b7894b12b2161c4a985e50bc624d400282710b22139c48e821d054a06262b58994800b0f242b789590b0e252c4a985e50bc624d42fa8189000a042c305859904de144c0c381e092db254c2cd859912ae1064289837512d925e62f586370a9625e41ac85f910712676255859109ce15ac4cb8995133a143c4cd8546933b16942d187e705120d0c13482a9031e22cc33f885a933708744ccc2a9054a0a141344997831e1dea4cac18f0e3d264e13f827d0bc526460a8898f826603a24a2c945131b15ac469498b8a9624741ab85e29313255c1c18987863e18f24c2c01d0391260e2e485cd0bc61454316498187e611124bfc45f08f525f62d885bd0ee51f1e3e3872692f70cdc19e854892f30c6c18c838892ef141c3bb4975806203ba4b9c3370676111a4b8c34d07ea152c190838888cb087c01d83510392081c2a44181926a0e1418f80210ad2087c0c0846509ae13442a34465843e171c316861912e215242a3835108ca0b024b8c51908d211824b7c75b0b621c5a4b6c31f0c9525ae1a683f508850016002800112a90c7e1c1831f070918f62e8863d07ed18e64ab85e10bce18e4321841906ea1f641c1831f07ed17961e4856f006a03bc045808901d6243403289590956152c0e48549099e145c2f249698b92180a2f2c17f0b0e17944b28631031217240108389064613ba4b2c6030c7e25940d645e582fe0de405f83850ad206b423585e50c05259e2de85bb0edd197e2c3895304ee1e3c32f49658b0e09dc42e859b12bf255c20c4945928a257a4b1c9610e4e16b439149618b6216ec3c2495f831e256c2d8895d8ad61c7a4adc56b0ef5255625583c9126a178c2e985e90b92188401d882706a20bac174837901820ac416989550ad125662c3812f0bf603a24abc37707ca0e0a4a2c56f079215ac4a24951881e03424a2c58712a6061c0c6818f0e3e16f42dd876b0eee2534486894b12a220e44a2494f82a6253a498c37506f2202e40580d08a3f161c4a9851f107203a42fd85e904f2252c2cd85990a42197c052c3e7014917ee2c38135126117a62f085e30c3217241bc8383070a0c7c160451f8b0e254c09781570bf217ec2fe82790b9a16641bc85210a3e17a42b4412f825a04bc2cd45f98bf2055a052c0a50b95186e1e489350bc201a42f1861b0c22181c2e484af007608941bc81c90ad20e0c0d683f512ab11743254953867a0cec2cb4951926a178c2e4837907060fd421e864b0a26165a4a7c03504420d5c047494d8b0e104c498491d8a96151c1a6891c9297161c13c89498a3616620c4c189032217244a3c3790ad211a41c249458e96186e2f1861b0b920de41c1838507ea0b024a0c6d11281250e275862c9283003c00c80170c8d24fe138829e927b003405b493b83d6216c0938123015a043c00780b69273145c2bb8596926f02b405b493586ee0fcc1c149338a2613a42a3493184f6166a497c2a905460a0c42d49038e32240a3ffc00f0ffd24b6165850f090124ae1ad85c70c6924a6275854a924f02ec075492589be14da333c7030032003c00b86669247161c3fc49218b0e2392107c20f0a6d247e1f983f50c650d261a98349121d2476289864a92370b2c17147f98af21fe2472c57711c924662e9862105a1245e04a81f0922b24340c688929227050c0a583ee922314042c8490f881a104c3de490d806a054c077490b86f202fc05449098dd61bd427f88eb801e23aa483c0170c9d24161bc83829207006400b800f0cc924062bd819d0495197e2c3859904de081426d80690cbe148a47fc0bb100923f61a687bc91f7102416583a091f3136c003c0070c1e0782475c0170032185a3e9c0a502161f4c067489384ee15ec40287330495213e01d88248fff006400b86528f5b00ec1e688248e670674399473590ba19e413884090b4d1cce0cc88628e630ae41c4472f86721eb4169472d8af6092a0e6c197049e02ec07f81cd02011cae1198267053d1ca61e783cb0d291c4e025836901451bf622c85688dcb116c2b446cb8d521ac60c786ba8d270f2c42746798b0223aa00dc683003519d633e86ca8cd71a1435846698cd21a4a333c6710ccd199633986648cc719ec331465d8d021972329c66b0ca5193e33f864e8c9b1a1c32646478cda191a30bc66f0c2d0c5633c8314855b00b415641bf805606fa16dc34105b50b5e1a082d685b30d0416c42d386720b4a168c33905a10b3e19c82ce862b19d418a401980320c52007c00f0629005e00b831480371cc400d46cb8e56006a358c73300351a4e349801a8ccf1bf400d46658e26006a331c72900351976397801a8ca71ac400d464f8e5a006a326c7350035191e365801a8c2f1b9400d42ad855a006a184c30900350aae155801a8bab185c2ea46158c2e1852304c6170c1117fe30b85fe8be7185c2f945df8c2e177a2eec6170bb90c1e323830680d3191c03440078c8e001a322c6470c89)) (q (ReplayFast.packedGroup 6 0x16cc2d149e18a56168c0a585a493bf021c0418446821f043c1f749dd859a0e4a4edc2370aa527660e280ea91cf15fc47346058c0a03b24ebc57b090e065c12549d58822102c3de49d3827609624e4c49b1391274628d85130f79200e1a884991005273e02e81f709c307b427081e8939b065c23e49cb80720d544e349c98a3215224e3c499059a0ba24e2c48f0aee145c42c48ef891e23ba12fc1b904bd270e1a8844693830e941cf81490156038a4dfc8e50ac611da4dec01d01dd26ee166847c936f160c4db49b986ea0e4a4a1c4e9128526de2c287bc936b0acc17149b381760e824d8c56708ed26be2c2859691fb0d5c47e49ad859a11da4d5c351095a15224d4c40f0885269e1438536934b0a1c49249a382d6268611f82a8933b086c29b499b865611ba4ccc56106ea0de423d82438b92187c167422f848608ba4c8c2cf0c4218b240ac4e90f391e8e131889704ae09640dd8814818b031406087a292e3108c1cf49658a6616922bcc579081e165a496c579072624b42cb43bf877e0e2449a82b10f79255e10c81bc92ab11b42b3838092930ecc3eb48538766214a26bc4d70ad11efe2a5854706ae0d343df493b84ee248a48ac2770f1d23c613a82730ba51e9611c87a4917b0a8c15482390fe921e6095813508891ed623485688cbf030c4cf461b904e04ac41c46118ace11ea22dc62d08b61732302c24903911796325899312921ef220bc417053d147e13b859889db09dc137433589da0c1c32a41df844a07220c8c151018603b2068c5130b31029e14f88db10b5000e19b833d0a89000600280010dba034405380050dba000406884a30dae000c2c84181850a1ff2068c6dd0d9216ec36d84a30ad61b5a001c5070d89000600186dd0002029e36d89110d89000634583c900061b7436886cf0cda1b24053856f0b0e252c19a80010b221b14354850b09f224ec15282a904e209a42cd889700fa18e2053c6d10cda1b7c2c886c50d52142c27c893b1331000e36e80030b761b22001c68b0dba1b6c36485b10b7a1b7c36a80018ade0f244a6894b0d9e24d4000835702a603bc224801d010a0fd44c585490a260c1c32a84ef03162652000c3c9126a15bc4a6894b0b0e178c2f08611044625c432585130a92165c1a8843f0ade252c2e98605079203bc07487b10002000c13b824b124206aa00fc51108ed00062e987b10bde000400f87d901a1001600286a5014e060424684a7095e127c25587790e821dfc3c1872503221e1c2b781df0e1e1a143ac86f704761ed444b82a483bf09dc125885d032e20843b34191879214ac43a82cb05aa1d9c1ba857307260e5c20480c70b520a143874181814e001435283c90d0a1d643928181032215bc19a81df0dee063c387823b0d821de415284fd082f1e9444b41df8b0e14fc3ab8277100a1e3c2cd824b017e10240cc819d03be00d448680ef0ee2259404584510b9200841b282eb0e81077e13b824b033a161c2cd8957100a02fc32f85e30bea042a0c8c7250f0e1bdc11d899883031a941e48783030215bc2c3819104f617ec4a6812f0b361dc40768409082e00ec227876707a61d020c8c3c90ade252c2c387570bca06340c3818f12aa147a0c0c7250f0e1a143ac818102521bdc42d899883031e1c392899b0d4a1c943c1878703be0f240c087710f061c9435281910ef21dc439286a50dee1a143ac87570c3601f411c82a504e20a14387885d0f1e093412587670efe065c0ce873310421cbc018802105ce1d020c8c6850eb21d5c37b861b00fa08e41528271050a1c3c126824b03221cca30dc8f1114d06063c3872507921d5c4b88935121a1bdc0c68187031e060436041df8d0a1d642ba870f050a0a9410e81df0252216c37b41df8aea1c3c14285730ece077c3b88423117913562b285890b160c7c31940a7800a1a941e480a7091a129c257849f09561d043bf87830e4a16fc2da87710f0e15bc26a827b0b6a1e1c3a085bf0ee2135413c8757121a063428ac1870bd113562c385991246143c4338766829b05fc0e440a7800a029c352814d0f060f2419a87870b6a1c9219ac56f12b105363c186a507921a143ac87570dee1c940c68187031e1b0411d85bf0b6a1de43b8878709fa24342b78587122a07bc0fb861b0e1e077402d81f904f2225c03d859b124609bc2048767021203840a641ad835a0722053c0050d4a0f243ab818d030e063c28a8935014e05444c888f5133a03a40e385cd026225c4316858904de136c26a8546814f0f240c68187031e145448689350eae0cd410f81c70bd2174c07588250b9a029c060831f0e5e15c443c45158e4a0f243b885b70f0e15bc2f2851e866b0f24360818f030e063439286f70a7e1d5c21c8935121a25c42e081df030321e423281810c66171c2ea861906f20b041c2418188ca1d043bc84cd0a2a06042a38549128a139c1a382c300be0cd243cc5eb12aa162431941df879225c44868935031e1de40c3818d0eae15742af85610ae615c41c287670efe0abc4d084650e820b0425982d50c3221e423785c70a1e139c0ef84dc934326842f4418187921b040fc86850eb21d5c2c485150302151c1ba84e70ece10a41f7810f10b61e9403d49a18e5e213a4cfc275049926761e480bd01d1265627584e908d618cc2ea897986f20e124a2c7590032003c00b866a800b) (ReplayFast.packedGroup 6 0x5c00780190ce929d61f8838288cb1194537c56b0d812986232856f0d8511962328a6108ca29bc539c18f0ef129be2328a0b14db299c2d883c90aea15cc2b0818f0ec21c2414287e70b4e14c42148383112e0fc42c8850b10e2005c007864e88cb11942b5877088cb282c1e485750ae615c45338a7314de15ac387874114da11943c14a738ae229c62b5877e94df0f242ba857314ce03942b0856b0e1e1d9c342882103761fbc1c18a2f87e20012505c56f14a5213e517870c88cb1194505884e94db16d429587e694d7005c00c800f0cb929a629887e69417243450581510e5d299e3648a6583121c922d9c52b0b650d0e2b9834292e30f4c4b84a618ae2097a52fc4af09561cfa52ac4ff06be1542529c78714a3063c4ad4a2d805200b41d249a7934e1f9a511c0290056095250dc77308061b0a4fdc56b0e8127a61fe84f91281273e09980ec925f065c45ec27104a9229e1e3886c912f22cc362489188920f9420d407780ee2952447c077112121c603b887090b701dc511480f80ee229a20bc077082d1fde03b89fa8feb01dc51647f380ee273a3f7c07713d11f7e03b87ee8fb701dc45e47a380ee1e8a117c077045d029e03b80a68f5301dc497400f80ee003a00bc077002d1e5e03b885a803301dc00c475d80ee225a04ec07701391d6603b888e8ea301dc3fa474780ee1f6a38cc0770fe508ae03b822a8e0701dc3ef46eb80ee203a368c0770f511ad603b87f680f701dc03d469980ee1e5a1f5c11f024e0fac08a4345831e1c22070c07711220a6407082548687063c3b04341923a1bdc27e87828637111418d844680ef01dc3ac8a1b0ade1d742d88718861f18841674079810e152203bc7190eb229441a182710da20c3c1a0807900ee0d142c9829312421d440db848a891f17543134343891e1c0c3ac83410686294c35a869910ba1d1c12646b58da21ad4375874d82ce1caa247c30f0eb2297c3ae86d104c229843a8851714ca065c247874c94cb1b44531c26104ad298642a86d194c21b42528ca510eb9294e1a1834504e209dc529875c8e9b15ac3a64a618eb215ac0c7874c94bf0d0c1a285aa94bb28a43164a5b830a06f252cc0bb07311d562b18478867f100c2c8430f8dd61c641878755067e0d1411d85570b761d6250dc56f14351d1e05d8746861f1d54375830f09f613ca50dca1b0eb9295e05f824e8e8f0ea43a34a55880a0ff400c4a538b6216a2528c5b1143514ee10d853a949f238436d425f831e1dd20dcc1b904be03cc12b4a4d856e1bfa525c375018e0e5a2afc55f0495221e443859a8cab0c1c32a84ee90e3142c27c8018824b00e443840618242049404980608e5b09dc39648a78246016c4534a01832628022a0c5410a3611242218153121d292606080a8945f28bc3708a3f0e1d291e10981ec948b129415b83c51409290e02e81f6945f1c3c2dd840307fa101451786670ad61c240c786c70dc209040f787a509c6155c2a984c306dd290612082a8945f0cbc1fe84f10ccd28a60c681870b9909661318258902315fc0d0824e8a07065c40844f38a0613cc4a24a21894615224f6c5010df125ee133804901f917962bd85e4879b00dc1e6432d846e0cb22f2c9530bc918e619d86388f7f25ec3df4989867626224ccc5671331260e19e8982879b0f34438434986760d2246cc31311b1274619e89d091fb0cdc47e49d58676275220ac33b082911962568464921f0cec4874991867626424e7c2611451272600689ce8fdf16b43f74005838200123efca210fbd25f61308a2e9157087c4e44847896622aa3f0c4f70fc1124e24988468f2716d43c9459f8762167a282c4b713d913ee27c850489eb13d427d47c792fa1f1a51fc5bb122123ae37588ea85b700b416d42d9805a0b6251dc75d001e28ea51ec95b0f0d007e1bb83790baa189c31982cf003d28ee3ae8019002e19324d8c4f90b21126624c82cd13620e5a51cc1b7146128de11f8a16946b141c0fb42f187520bc41d14047808e0742519c1b70fab12ec3ea4991881e10344c84a299452268c44b4a31896a121a500c18b140128be0d9822d03a50b5e01682d6945b225c46d807a945710142c84a2985420a8c11689e8944f06c42414a2581be0ea2511c2a905420a1c4f44a21805200ac12d46118c220e5a50fc27712411e4e1438792943b15ec4c985e30826166a477c57711dd286e1a283430b45123e22b848f08f1286602781da942f01340ed4a15806603ba509c41f0b4d2846293848a941f06e412d40238202008c082409983a602640eb47ff8d6a1ffa506c5bb0f85122625d82d50911282e01d83cd01dd282605683ee940f13cc3f049d993b2093a502c3851407159c2364a0188d626541bb838493ff06dc12d445b88b2116a4fec51708f127ee133823f045a225c03d825d81ae09723f5c26704661faa4fcc4e7101b0fc42c847ef93c21fbc4078287101927de29a82870b4925c616a897093eb099406b810493e709943c849f1836e208e132882293df062c2e649e982d627a24f6c52710cd27ae293848293d3056c03d49578242047c1988060915720844ab8866865b13f447981f7004b009419682c8901b22ac4f0880c9187137426188c293cf01044f2c085010e152a4f1c1670f35274e1f88000934f0a1415182a113a618a246cc3e911b2269c2d145b38846))) (q (q (ReplayFast.packedGroup 6 0x14042b581ef01de1c7c0ee801d0316251c2e5826e8c77018c348871d07861c8c1c18389120a1594010859b0826062436486e30fa214042b581ef0e3e07740c5826f0b9a17dc31d46378bba18da2e1c18b0f3d0efe38e80630d220efc1fa83f1078624d429f85c30b2229fc364892312421c6c39089bf032e06dc12586fa94ff063c38f85070dc50efe1e189350e2e0e0c42985650e36166c2cc88e50812104c28d85130e420d3c2248153077e29fc38a80eb017620024dfc5871242166c2cc89bf0e4210f4287848901de00dc38a49bf8b3226fc2cd4a81869a260a076c9df01d918ee1bb837902150fde2e6863b07ed29fe00e8383071215941bb85990a36274428a82b10f61299e15d8388943b0fd41a68448937f104c4e84951926a1e7228ac01d031e00d401d8514925f17242ed804090b325444ef4809831624c2330c585081a166a031c0630e4d17c628b89be8b9f06c40ea406380c61c7204ec4a51011018e392809d04ee018a1a2c49110b1018e1e0871714ce0704072824b049a018c20783450ff203342ce84750b06081c497891f0c1205fc0d54063849a092c072817f07821c5c2b5871f0326018c1bc897908d2019e2c3856880c717542e785c90be2033c033806310f228742c1891e8c570cf419d859c813b027437d45238ad61bc21a7c8fd0a4618ac330834f0bd529ee163846e82f7145c0bd4a7393a226dc2cc49b38342127c23e87af059626ca52cc1a111d927c62c38887910e201201fc985007d24be22289f10885212e24782d0908b065c396483b811229ca41bc34905c520d637882b70dcd027604e872682f711e42b18938813b027438e41038ad61daa04eca6704ca20ec3398103013a20da081ca6710761c840bd871b0d5e099420783b5125e1c54027884b04ca29643f48103016a19920bdc83b108a20d416c883b02f502760db826501b621144268a7b0fd20274156483584ca29e40598a7e82f7099402780db020a05ec41a4a7f84ca036c53c88450fd202d41564a5981a602cc081492f893a0b3452c892e94fb0da41814a7981b6040c08080970e0529ce0468446900f201c21983e9024120ee41d872685230744113823500f505ee09e817b052128ee11381b303a120ee38e883b14761024207871b01b60f5c536c2d9075128ee51d80bb01b6167c38d492f872615942b3859b125e11ea51dca6704ca214451d4a63808a02d450580fd02b201ea51dc5870b35282e024816501f9265e511899704a927fe27e822b03ed27c604588c6913f227c3764919880a28ea1a1c0270685047e1f58143023d227e207859e909702ec2cf483b94ce0994393871d13e220de38d8587036e20ec3fc482394161c7a312c6250c0d0d1620789b883030ce448c4109830229cc2b885750e16042435080db106e227c1a2481f8fd219721a2c5710e4206062ba834503021c3a1a2c84b068a06dc5318345036e207c41189fe868b06041a286dc913f0a1412c481f8ae61d9c0c0c5750302212c44f81090d1e0d1436386710df616c44fb826713b6207c144888f0551207e40f88cf94da169a0c0c84b119e29f44678a7901b606041a286c8919f212c1a281090d161a442d8828504c221cc3464345868a15d438788cf14ca212c1428a7f150120ce41981c8950315cc1a2876694ff036c12c48cf82121a941a2c84b14ca15d44678a7d0ad60d1253ec28504c6288c45348cf8212233a3fec00f00321ff2505c56b0e4927fe08486908fbb098c4ed81bb0fb9212e2b781090d4e15cc3b4884b01b629f41318a0b13fe1b7a53ec56f0e4d29ee13281b704a91fde0db87f694db10bc03d4a69848a156a4f4c1b70fee07624edc17102be01ea4d3c4b913b5257621485a28ffb005c33447d5801e005c00c864e8d331aa44f486c48b5f08bc3c844658aa20d86050855282f701bc0bd4343809601ea0c0c26513fd02760228023013a0742084c1090faa15c42ba84650b6e0d0c53981810e150d0e3ea810908ca15d41a180e514da16dc21185af0e1e16dc21185af0ce215743fe89f70a6214ac3a883610d5916be14285a68abb16bc2d1436188061a642c8856b08a20d8405080950a1a049c09189c9126d04261a184650ae215d43ea81090e160a14130862f0aba1dfc453c5b1134d157600880090cb904263ea857508ca0d0c0848a690e0d04263ea857508ca0d0c534870f0aea0d0c23287d5079e29a433885610aba16c44fb88a704e20a243a8888f0dc21ab43f7805b070607b41f881dd101e042413748a78b6227dc2ba8671113e169c217888f00f60a940b586ac8fab15c439087250aea1bec1a18a79036e1f542b08715114e257253cc5730e3523ee05d88fa94e715c42b9876294db227c534c1b714c70a145314a6194c21ddc252873e94c312a4251873a932f06cc03d44658ade1e1c2b7884b068620dc2b9876914661d0c2b088a712b50d0e2b78a6706861b7c2b985750da61b1c14284650b6e1ff2232c3430daa0f3c2b786df14ce15d436382850ae61b4c2b886d90ac21b742d88a690b4e10a44a084650706225c285880c88cb0d0c2b586dc868711945338a61132e15d42db83430ffa0a141a2499794ce1194530856f132d298653085b70aea15cc2b5870f03021d9a331c00f002e00643314a618ade15ac3c344658ae2119412f846514e611945368a6094ef) (ReplayFast.packedGroup 6 0x1f043be8a710f121dd407783f5070d03be53887750f821e243be877f0b8a062c0c989350e9e03bc5028979102903be35e81090872164c0c48a710eea097c36c87c10f1203bc3be874f056e11ac234873d157e19541ba86a1020e1d8a32ac1090b0e252c4a688e90c3a262c0a98a8c820f059c133804f07ae041a2e2c5c50d421e0435e80ef0d021c840b385b1024e1644379888103d61d4415245c58f021f0453886bd0efe19542e2825f0db119563c087210b62164437989b10a1629ac214895d134a169a30ec9ef0ba503de4ed80f70fc51506027826703b503be3e080ef14e21e22077c0ef087b1b64425877e81df1af407787810de615043bf85c50d4210f439045c58ec61a0439085b10fe61cd4385454181de1e0437985410e4208cc3c0877f0b6216444d88a470a1602dc535842914111506390877f087b08cc2d889e281df0f0408487c10efa24d437984390e9e164c0c48acd0caa103c3b1843d143a150435e8a710eea097c0c586d90c3a1c2c07786a10e9a09c42c3894b0e5a17142cc40ef81de28042a58545010a274230ec6d9021224d43e0877d0e9e09844a5861d0d4203bc500898b010a1e6230ec0db016602d440f454182121f043be83c1159a10f450e86550e9e0d441ab843b071224144a585d30c3a27bc01082c0887b25ac0a980e5078204243e0877d0caa10f41c4843f029e2b3449a874f000a252c3cc898b0a920c842a0496b878204243e0877d0caa10f41c48905087e2b3449a874f0d421af405a80b30cba252c0be88c70efe02242b5898b0a921dd426783211531195656681090872164c0c483c10f821df449a86f30e9e25ac568814f136e054c1ab883b0d4219540c786d90212161c2cd82710e5526de4e88597136e2194220854895a31f043be83c1021225ac5668935088e0d5c4e885870b2d2b36084894c959327bc316488d87ae22323e0c7c11592063c36c4ac9959a1cf426187211592090435e877f0de6244428083fd080a154c5358acf89c607ba566cac90f821dfc37988491221233e3a888ce959728fc3794ac98e4216ec3bf47c194e21dd20bcc5870f8101d6037807502f12b1e27c86f2958b08cc3794ac385520a8c141888e909715ac12f44e18f2e01ec02d84e10f490e5628386f287270e541c980c110952b0625b85270aa5254606c80fe83af013c25d81d6902f128c1e1819303162a7415d890512a1018e084839f102e10a40314a7b898229ea0a2c3ed0289191e05980b5031e191a55fc10900cd2af610f82210bcd2aee06a83a49573093c1258133019d073e0e782fa956f065c42b418183021b8a55ac519033e11f2559c039156308840e44aaf84ee27c228fc5870a3d0efe2738a42830313e41df4137818e0dd41cb8679049e21740d0819d026e060401a80ea90b3128442c4a6394c61c9a556c7d114852aae110821f0f79284e1b485588abb15744cec99d142529ce2888a728abb107c2ae450d86160c4c286459f87620dd42cf83930196212a554c395072603340c049b78b2e16740ff89b6852306bc14846558a92152c2678654954f09d409a8a5a94fb12f453e4aa58ae60b3424e847a939f04b44e742b580660ad4175434b86960d544f44aa3818e1d9a550c06f046a27224f7c19313dd043e216810e925f062c4974a47948e2a842d24a4780ba291c4e44aa180ba272410a81ec953f00b41d4867a89f713ec48484f10de92a765008a04953710a41d14a99857e1e72533c3470a8920be1b4882e8f3f16242c5879e920f0fd453344f589ea241c2788776952f013417f404180fa010223cc49708f12a5627182150a6d2a3e54785a695270ddc1c144018d8210043b8498f825a263a4dcc33913721d12548c57313712a3e2048678951b021447a46398c5615bc4c386390b352a2e2cc859b040e18e2544c4d10ad10cfe2dc833e950f0f142528a04950b004400486689507092c12681a7034a218a53fc0af07dd29ce22e84768a0715ec2814a638212062219fc501067d288e095824c857b0af41c449b3826209322e2c5130b890e1e15d84eb070d007e1ba801e90d715fc4d944958afe12522b0c4bb10d5007e2b0801e93d318ac53945418a261502443c109110d0d3e19e834e920309844f440a79446029a2f8c27d120105ee2bb817a853715dc2f840e18536038224cc57d093127fe00489fe94b300245314495892a2962148c01305211a66197869890d70f5c4354a5d8212093a4bdc17112f5296e084824c942f10e445a434188c60d02279c50109e508461088a5a940712ac0e443598a8e152418e8358937f02ec44449878b0616143cfc5650f3d194632884ee90a3036c42846078c0e06aa44ac3ff0a1616420d6c50b0ccd05360a681ac90e3060c0d548598076072229ec5590ab613c429e422f898608bc32281b303a5037606e810d01611916261822f142e01ea1c3ca03070d10561a58414875f0ebc4ee45038e5a140c2cc41f580420e2203bc11d07fa01dc43881e703e9181e322860686630cc40fb479f930e2192172c2e505d61274169463b912a0e020c4c1890e4909ee1e18935120a29720c4c18900c61c7434883c30e2e161c13b827904f615ac38f818b0326251c2e485ed0bc6054c077885901d10efe285890283131c7403183bf0c761a441e189350e4606243648587129a166c37187d1087a)) (q (ReplayFast.packedGroup 6 0x1896004862481c3002407047638012223a3aec00910b5105e00484168eb300243fa475180121fca3a7c0090fdd131600484c48e7b00243ed44b9801212e2399c0090f511c86004879685570024155471980121f92188c00906210c2600483088e1700243ae46f380121d62375c0090ea11b660048718845700241154629801218a2368c0090dd51af6004881c8d6b002435a407b801201ea350c20b03791a1e167897e8d0b1bec42786ac893b130c1b48a9689330b3424e8517093202ec45e829a896b0fac25a46838a5e0a1c2d4447188e22a5203bcac100ed075e0eb80768d0311c449245038a0601da33fc9f300ed19f640c80768a7b11c429e467b944e01da33bc85500ed19d651c80768b9f173c03b4673941e01da338c7f700ed19be3dd80768cdb25c403b465d934e01da2d7c5af00ed19563ee80768ca722fc03b45b38b6601da2b0c56100ed18964808076837306e403b43a7874e01da30bca3300ed157640080768913122403b4537946201da29aca1100ed14c64fb80768a5b11c446c432d865a01da295c9d700ed149e43380768a0f211c03b45058a0a01da264c9eb00ed131e4f08076898b1f7c03b44bb925a01da25cc7a300ed12de4798076896b1ee403b44b390ea01da258c82100ed122e3f68076837706ec03b41b5836a01da23fc47f00ed06c60d8807685ab0b5403b44878a5a01da242c53500ed120e29880768903149c03b41b7836e01da1f5c4b900ed0e8625a8076867f12ec03b432988e2132218ac4b300ed0bde25b8076837f11c40df42e588e214da16dc48b00ed0b662428076841f120c03b41eb890e01da05cc48100ed01ce295807680e311c416d406b88e2131a016c471098900ae23882d8803b1e4403b4013896201da008c2a5054608cc13440098026002400886730ca602e400e802b0b7a1a12015c16f002600240088655048e01cc038806b005a00ac1f586850c2e017c2018591067e26c418a812103d60fb41528451089e0a4c013820f05ee121a05cc0130012004400e80b70ce61a1430b85bd080616443f585070cda063c33f402985620b92013c32906e10076342855d0cde00742b5867f004e063c33640278056009c3e5401d8c4a004c54280b90012004433a865d07c20b7432a83a111ea007407480bf005210244ef86850ad619fc0c7892e805300a454f465d80262a1433880e70012004433a86530ce605440a9814f0caa15d405c802b004e0f8405b865d10ae19f433686a10caa19dc25d84c100ee19fc0c98a828cbb19540098a85017e189433d82470cee0024008827104921a1c32e85d304fa193434086830b6a0a94151824104d11a0601584a3092e19fc41086808cbb12340158027145227bc336867f03aa2084120865c8d0f09c431286d10d0e1af2368c655048e19b413488328d0f1a1c2d886848d0f1a1c15246bd80e200a44038a9e8d430754343c2330cdd19f632a8677031a1cca338c6550aea09340098009002209c43298673029e1a14009801100121954123806b100a19342d885a7054a0a8c0a280b704d208cc4ab462581720e2c1ee42d185a218940d540ed82a603b205cc0b9145a19ea05cc01301722a14429801301722a1400480110cea28b433d83a10caa191e33c80c7108514ee061815101d102e600980090022009c014867101fe041405c86850a76099c332453b8026191c29d467180260044004865302ce19921d0c3ab0caa15d4016802907620f0433d867d0742102421181790d0d197603b84970d0519562ae86850ce200ac014825b04c219b40c7853a8abb004c00480110cc914ee2b5867e842f00640f4420f841e137c2d285a309f213dc26f87e708460a2414382710d0a1d9c36887970552085c3bc4387815a051210bc70f10ba063c35282670db9083e10b83870b4a083c3ca87fe870f005c18a8751051204540bb880f0ffd085e4ce8812823f24fc52d407780ee1db410b86d9070e1dfc08f84030d79047e3bf811f0b210e1e03b876d070e1c8210bc72100ee1db41c382170e42099c03b876d02ea2b14154443d84820a9210bc77f0ad610f4390853b15961dd403b876d0d421c842de83c9042e04243a7877d0f1216442738a05031e11a436c86f304c222543858a6b0aba1e042e185c5872a144c28f45c386fe261c2b4453b887a01dc3b687210b7a2b1c2c8443d80ee1db435083c90e9e0fc41ff83f914d613342b58775072b0e2454989050326170a10bc43d00ee1db43908217070f16f43bf425f940a11a41bf8568842f1c8456286a10e4201dc3b6868105520a840a786d111ea085c01781d0823f0e5412f40ef809e036c44687e313b50356131829f043a1e5c06b80fd10be095203bc77f01de0e1c39085c50d4203bc08486bd02ce0ff453586f309f219541388077023e099c1198a43055219742d880b30f02161c491859b0ec6102408380d514d9047e35e80ef078201dc13884f907e2241434086d9023e13940ee853b0f021e943a8453b8212161c4a6859b04de10340858a290bed047e3e086810a76086c14484e080ef13e42e286a102ce03bc3e08681002a079c03b84e5023e14ec02d87508cab171435087210d7a1bcc3a6884b0db101de05a80770cb9171607783f10f821df43a7877f0d7a0ff42028a6b099a15ac40b8774870f101435e418986ae08842a540ef8782) (q (ReplayFast.packedGroup 6 0xc26a470780062652380c00313151bce00188f08bf3000c2fc45e9800617a2377c00313251ba600187bc860f000c18345c78006171a2e8c0030ba1192e001864a8c67000c31945eb800617aa2f3c0030bcd178e00185e280d3000c03445e180061782316c0030c59174e00185d28dab000c44946cf800621a235cc00310c51a7600187b08d2f06dc337468389521b3201cc35105c60bac01c872e8cdb0ce42c8415f82be1eea17ec36705f918e61ea839e8c57106c312c0030c8218fc310864b059e29ca303c3d511ad175e1b381770081000e0018756889b113c04f844c8b8b0d942ad432586060c04192800e8ab301ec36884870ab117061ec817508a9000e00186cf0ad6063c3a5459f8b02167a2dfc57f150516f62bd89f0893315dc24c45b98b022aa2096c12d118d16de0968a22875f15f41d745b38af626ca07ac26701e9057e131815e8b5b15f44ee451f89362ad2256c4ad156508361eb820c82f315ec0bc40ef84c603ba004c2610011140e2da868288a712fc46242e78b760b9a21cc4390b810f6e21c83da87c310e41f043dd88720f72203c439080d0dbe21c836e86e710e41b9436d88720db2219c439086510c621c8430886b10e421a404188a60102228c4510081113e2278040889b1134020445588aa01020b9c173008105de0bb804082bb0574020416182c201020b1c1630081107620e804087f70fec02043f987f201020bac17500810f561ea804087a70f4c02043d987b201021b5c36b00810d9e1b3804086cb0d940204425884a0102213c427008110862108040883f107c0204423884601021ffc3ff00810d761ae804082d305a4020416d82da0102201c403008112ce2df80408897112c020433d8b72010219dc5b7008105be0b78040867316f4020432f865e266a19bc48110350b9e2d685b914c5000e2b5871705ce1c0425980410e96140c0018737067e04243748233066e0f3c2a08696866f0cdc3a984c50bae1d6a19bc33b067a0cdc251851f088615144b789f885cf12cc020850300061cdc19f833b06721c5c17386170f1616ca259c1090c0e12ca299c2d503d512ce25983b10a661d122d9ca910e8914ce00187370eb6140c33644b380061cdc3ad85030676042433689b8800712cc25485c50d9e140c00184e706720cdc1e282e3055e0adc25b874a896714cc02085c50d9e0b74281875307d618943ad85b30965189608486068baf1d5c31589730b7609c445444b385ae12ca299c3cb06720cdc299874b094a175a2e2c339066e12bc1e282e3056e1712303c58712a5140e28184570b8b14cc3a545c38212165a281c1090a661d2c24885028a6715ac3ab450386720cf423b43bb84ee140a19acac9066908d61dd89c6844f08d4113807a81eb1db40d980f50fc5146e3c9877c89c3130c50c44598a1e0b6a1cac1710dd50b9e027862482bf1f2c0af86d0841b0b5455d41ab890213920a3c3eb0b76090427884810aa504ee13e851b10f6215a081c72d100a06ac05f896880eb01cc1f580748083010438e40758b4a168c2a9846502960834379828e808301043b886070da9010634e82e70ee201d4020401d836e007412d802f124d038e071814702760a9203ac3c904821d242b5876b0dde28fc28083f103de0e541c4886503ba116415b846b11861ce2020c69d05ce1dc43b786390e0e01d4020827105121bac143807d0ec60f2408487490ad61bbc35c876b09462a740c982b715061ce4270833f009a173a03ac7070ee61d2403a8103079204242e24075879204243a4856b0ed6128c54e84690b8501060208a8f0ebd01060e080e50b4a169c21784290ec60104152853300ea29dc41686ee80830f243a482a5029e15ac3b58a01032623d40748a450316031c05f875f0b921df42ed80408c731dbc34e80e505ce18e414287a90f2918e631c87728f2b0984150469d85ce1a743ca86d50f521f023e5c7bb05420a043b647c193c61ae23ddc26305460aa4122870a8f730fc451f42e785ce1e563b88607831e040a173c7710e3a259c3e386d505ce181c38386398e3a1a7408488b50c7203a407587b9010604bc0848749129617e231cc261021202ec3f1894b0bf61ae4377874f04660a7c138870b00fa18e2303c6d505ce1a7408488b50ee21c744b387c70f2a00bc07580c3018e1ee413b88e50b32166c125851b12be05fc30347b98e92261a3cac6d505ce1dc43e38845116a1b5438e89670f8e1d243d481d5143e0e8419f876b0e72280452242e78ee21c744b387c702120b9c28b87950a3e1c1a3d4c2330ddd1e5e05d8a5a8f2b1c743b887c712ce0b9c13381090f2a1d7c458837509321ce402787970f460764260876b08ae2afa3d1c267053209743b147978ee2065c47781028933145c24b82cd139a12623cac26710a224823c8c1090a3d0b9e38e82e7032e06dc0da87070eda215c138872b0ddd0b9e3c8856b0ed61c7413387950e0e075c39c88c9056e04244a58179100a1bbc553823303a200bc17382eb07220d54397479584ce19c625c8671009207423c8c4a302051e2613281b703ad1e0606388048eff227412b475d8fa21d72004c009158503be00480ee81ab002406a40f7801203da3bec009119d138600484e08c8b0024322422f801208ba3bac009114d19c600486708edb00244ed45af801216ba32ac0090ca9) (ReplayFast.packedGroup 6 0x14fc3e884c30aa5131624884a3098a1bd226cc4970f7d135e26c84d68edf27542dc41f5920a07d42e4403f807e280a381c0c30b66104c09c47018f1e1b1236cc79701f91b3e2b589e3112d11d6138816701c21b8422d826708ea0f041e286e70f2e03ba23ac27108b6099c07086e10aea1bdc4f1833905ce1bd452d824b08ea065c37381d109520d4401782eb0ad620d235ac17b081221aa252c0e104ee1b8223ac0bb07b604160b380e10dc2099c027810507ae1bb449d86f90b62268c35a409d8a8a080438e4037840e129404e834905d60b8c01b84750e5d17de3968207100a02fc0c985750cbe063c0bf85f70a3a040a338c76f0a890ebe20483ae8c8f15d455746118a8e18442a245ed818e29720e1c5ed0442070c2f18ab9019a093a24dc575093e1eda24cc64711ed038607086e304c2116e362849b116509561a1888c81eb10cc1cf40e181ea0382069c37507b201bc3d380d281eb1b8c1d583c90782116a070c0e101ea1b8c385816b0d5503d637180e105060a1437c85870ade09c407a82550552002410e86d10d8a1bd4255859b12962534206870109ce1bdc24c859084ab1b8c07082850e1601f41388255097716ec37b42558df2161c2b786f511ca166c2cc894b129a103428789d10ba60fd4482890714521bc434b86c481eb1b8c07a820b86721bda07ac6e301c20a1437c85870ade1c2c13882a90142166c204849908a1038635586e30dee1dd437c849909761a3407a8255017603a40a78001053e0a8c09e80e1113d03d637180f505420a8c105874e81eb065c37181090d1a1dd437c82e706721bd44a6894b0ce21b140d981b70e9e125c07a829f0dda236c3b14671800a14540a788f4897712ec3714173836e0cfc0b945c589661712326c321063a0baa308c08d0e39140e2da85030f16114229ec6d1054914860cb88ed036d06a623b847b040e06a20d8c33f0361126637b83f10d560ff42028403093223aa25dc0dd07b5126e2b586f689330f0448284cd126a15ac378890713de18b222dc3b1078a1a34376804b0dcd0f6e2b588968773126c45d437d8b021844441847b01961b3a17ec375075a103c25d425d8b7614f20edc37d146905060a083ee82e70984141870b0ec62212089c41f07f21142069c07b068605cc17e8105059626fa058c3b90931011606e81db008a099406d87e90162199405a86ae816303740ed804501661aba022c26501b61fa406e80450cca213411e8a79036606dc1eb802b0161011606d8265008a03f4069806f0e05034e06e826501b6296435740b184ca036c06980b1144a050c1f6811283b7037438d41cb808a076a07bc28304b903be02783d90209037606e80ef001103d6207817a81df116c07a40dd81ba03bc0d9876d04ca03dc082804903961c2c14f40f781de06cc3b6826501ae094c3b1829e81df09943d181d100921c2c3ee40dd875619c413280dd07aa0cec25983d906721f7a06ec26501de03dc11f80dd07b503de290867101de03dc132829f0e160a14024843903b615ac016452181ee099412085210b761c2c02481db097e15b2077c26501de090427040ef81de08fc14c86d881df03bc027867101ee099414f854103a209c4385828504a613040cb81af12f61f9c491864d0d851f9e3b2876911de1d823f2c3e908611f7e3c187870e8212643b347dd81ea0a7a338c265036e19c23edc56b0f0505860b9816100f51f2e1b3807a836306c429947bd81762972365c6cb0f021a2221ec4b308790b7e1de80c70aea0dd41c2888901d603a401089d905be020c34e46cb8d821b2c354893b0f7a1afc17386af02ea099c52047c1889e10240bc47bd92760ec41ba81790f22144c4c446cb838229bc36547bb9452174a2d7c0810e721112290c26704820a7a22dc22d0ed9022e2b480cb08b50206045844480ff01fc04084468117022c22142b3896605d415340978a1e01f413085bb0012027c04b8557141a16bc27384c308ae148428e86b308da0acc487434f8b0e15bc1e087f90d6e166c20685990a1e253447281b71296144c4f4872f069e12244da86b28f63098433b413d84c20ce4004813d02c61d8c150433581d20cd40754687818e030c2e986b90c421a1a3d4c1c30a951e7e1e187070a962a042a3479d806a2ac23ccc2e70f3227b42c883f1080615ac420877a8f331c9c37c87430f3213c411d8a510dbe130c567855282d30d940b483d908a91e663cc83fd1231037638588a10eb1034e06980b31416037403d464d816a02cc326479992221be22fbc587000e173427685f707ce042a0b6c16d00f51dc603e85be827b1c2c0bb8008812707dc0f78093027a1dc23cac1a111cd08ae11585568f17058c0bb807a8ee705bc1524771842601ea2e2c4c30b89188e21185a68ab301340ea404b81b6098c0ba810500961c2c41e4399896605dc0b18558872f188c321437d812207420d6c4f9035900ce1668351138e0e5c1cc803306fa10442e685d28edf143c05c4335810617e2001c00306691876001861c8ed7000c55e475f8006250a3adc00315551d5e0018816825b000c0964753800624aa31ec0030c791d2e001879e8e93000c3ce45bf800616fa3a2c003130d09ee001827a8a2b000c28a445b8006116a39cc003118d007e001801e8e6f000c500471d80061e6238bc003123d031600180c489ab))))) (q (q (q (ReplayFast.packedGroup 6 0xb416e848d027a0c3c2bb8587079e09840e08457157e0184119825d0d7e0be428e801b0eca103c3fc837b04e20a7c0a7815b02d60c6c22389970ea602ec076401b84660984023827105020a0c385859b13920134204829105e2037c00d40478466098414f862f047a1d3c00d81b3008d0be622b848d0aee148423b85790b2e0b2c3b28409073e0be40e8425d8aee25342c38517129627141ae85790c220b3c310875e812f0c3c2bb813d04c21dd42dd824100121d44150827105020a0c385809f04ba123425f86bb0b0e166c04b8598861f09843ba830f06c31e64361430f86c20e2c13087750f0a042406e86a7027a091c0e083cf092e15ac3bd84570326062c49a80f5120e007c2b484d50b121824316830f03510d862b582610eea0374353813d0ed20edc084877b08ae064c0c583750ad213541368a490ba90d7620689ae86670fcc1c04075898e01cc1f580750ec6154a0b6c15d02d900f64f2803c862f0d841b742df840e1ae214cc6a7049324ec34d42038b0e0eea055c3550a95018637b86ab0156100c37183390b22139c2b586f100c22914373410f86721dca055c6f700c21b9c37180ab0dea16ec2b586f1148a139c082c8490b2102ae03086e701561bdc29180f587a21cdc52240ab81561aac371868d02ce03d410e829f04ce116a07ac6f70ad61b8c37b80f50b621be42dd86f500c21b9c25483c506720d442a485130a961bc441a819309d625e40c589350e9102ae35586e301561a3407a829908e903d603086f70d561b9c2b586f1106a2a1c273859107e2210420140ab8156018437386f70ad61bc437183390d56100c2c880e189ce2912055c2710dee148c03086e701c21b8437b86e301ea210452286f907e2139c2d8859080c31bdc03086ed01c21b84055893b021e038437080610dda0414055893b0ad61b8c19c85930b22139c10186f50a1a04ec124868d10ba09fc16f424987b205d42278455086e0d1c0a5860b0a95080e03086ed01c21b84055893b0ad61b8c19c836504061704346420381c21b84371885d018e1f2c138843d112d041603086ed01c21b84055893b0ad61bc43718339091a128c25384910dea1b141b2824107320a94154827104ce1e9a055c0ab020a043e20186aa820b041405586e30df216c407086e100c21bb439a868d07b205d422a87a306ba0a1c4b288ea820b02ac37186f90b620fe420f856b0b2214341b2850281571b8c37c85b100c21bb407086e10ad61bc426286ab0e6a1a340558591020a043c28686d10d9d041627386e302ce16c427d81050a1e151c10e8475054904162d185a5051210c2055c0610dda0fc447b40818816167a030c6ab00c21bdc07086e107ae1a341e986e3010216c42dd86f90dea03cc3788277143e0b5418a852a810301841d586f707ae1a341e980e10dc215ac37880810156131408240ab81c21b8437185750326062c483893501562414432865f0b9603cc37c85a704e21bac42b824d04de01f410186b88157038437085750316064c37b83f10b22139c50284690491020607086e107561bdc2b586f10aea1024055830b062e28ac27384fb094614ec0c9818b126a2814234808104930dfc2b4858903f71d24136890a8103128c5028469126a062c0c98757120a219404089830f3e18740fd84dc81571bdc2b586f101560fc41fe88eb045b1334105c19303162a4c4828169920e1d22055c6f701c21b842c880ab0852041637c80f384ee03d2055c4e701c21b8437b857511d613ec26684a30eae0fd41f98193031628143a48469121609b447440618dee1aac10586e301c21b842b580f307fa1644286806104e20924346816704ee0a9437c854d0b49018603080bb09750186079820b0dc615ac1fe85910a1a1bc4030868d02d2038437081050e02122a030c30b0dc6038437080e5031e1b14120806115360e8c37c80f50839018637180e1015e038c00580ab00c103ce07086e10aea03cc34682490f4208b2124c0e10dc218a413880e10dc2082c371856b0de20f240c786c50aea13142d385a5085e143c3b182a5029e1d3c0748531049223b2116c0f30d1a0f2410580e10dc21b8c2b586f1045a053c0b7874f14b603d40fc86f9050e169c0c9818b08121ae44ef88f4845b03cc346820b0dc60384370822d0bae100c37c859109f6287c245422d81c21b8410586e30ad61bc40c786c501ea1be40c9848b0b7e01f4375877d045a0a9207ac3c90aea09340c98907126a02fc0c587490b06166c2fb859881e71b8c0b380f307b6099c08280ee81e71b8c07086e1041602ec06c84a504ce03cc362833311d612ec13885850b22100c40882d50ca603d22c2c27101c21b8426f85a50c5112ee0708a5b0dc11296371816705521d8c22d420b8dc6082c37c85b10ded082e371820b09761bd214dc4ab0a2e1ad2105c7dd0b0e082c07083bb0dc1082e105838b05ba0384370848d094a0704260833f0de2145c22b878d0536271413f82cf0c22188427484eb0ebe26442c289388537145c2ba829b049a23ec2ce47dd81c2287c37044a581c21b8436284a50f1e1f72105c20b0dc51f760bc82d511bd1ad60d086b4877315d41dc44c5898a1b8a2ebc3d30846188c2eb86ea8e07054413f87028f970f240a780e88c5309dc37c416382c618a415047a790ba1a323d1c78b089e115421387ca8f2f) (ReplayFast.packedGroup 6 0x8ec043803101ca068424f857502f611f403c854905c200fc31b835882f712544118031010e05d424a823b048608743c782710342127c152833906761e1c1dc8811072205ea121c7670ad61d8203cc22100f104ce10f878f0f5e04cc11085d3019628a211dc071010e00c40d0849f0aea08ec3b38783092a1de439284b307620dd44dd874107b20d941e884bd07e218ea11dc23b0ad612543bb423b881a12542b58087067a164420186ba810f0f0404341c39122111a043c1c304861f6c24d845d093e1e3c0d087af026615d423e84950062039404380cb047607fc11081c70bd6189c32b82cf06a2151432684ee847726ac2a482cf06ae189c2ee803e810f063424d845d08be127c3c781a1092a00c407285c9010d070e121856b00c21e3c13880310e4a08ec0e182a50b6a0d3a0e1c1670d81021e2ba808703fe070a121c4950ef2125438f8243092a127c3c782710342126c22e803101ca16c4177808704e2087415281670d75021e4d581c90a8e1524043831d007e13bc31885da85df16c43bb82ef054a08ec45942ef8f261db2121c4950485097639c8a1c848724543bd403185de1e5412e83cf0062068424f857514ae1ebc24d847d0f1e02ec061845f0596090c0ff8353059e0b741f0856b074a1d9a12ec2f1093e0bbc0d0879d0aea097452b87af10b2030c10f87ba84bb127c0d0879d0aea295c24d847d0f5e117c12182cf0186087c12e434f922a1e1a178c49f03420bbc2ba82f10f061c9424d84b308be295c3c7847d04e2090c10e87730d810bc62b5803185de0bc41e780310342127c2ba8a570f1e1ebc24d847d018e030c22f845d048607fc1a9834f059d0d4e313890d0bd50d3e3c781ff092a1de43bb8061069e054c1a9871f0f7211221a7c1a10f5e030c1a785eb087900c60d0849f0aea0bc41e78a570f5e126c23e879d018e030c22f8243043e174c1a7862100620b3c1a8802105d50bc624a87790e3e126c0d0849f0aea11f422f81a1093e15d452b824f018e090c0d0855f04e2087408786ba848721644c2824285df1a9424a88d08447115c28b857b138a1e341ae82cf0c4e188430a875f0a8a151c1ab8222853300b434782770b0e044c2c982990af6285c17786a3094623940bc894b129a166433084090a2623f417888ff0ab90bc634a83e1056e246c1cf42ef805a1a3c13b85870226164c14c888702f2102408983e1005a1a3c13b85870b260a642bd88050b3202ec28782f10aba0ea448a82ef141a1a2a11ec50b04760cc451f423384ee245416a872d0b32065c22c402d8d222634130811309aa1a8c50b81090466125c1cc894b129a145c25389210d3609c411e862f0cd200b434443998226285c187823384c2044c11987750d4d08ce1cc858704650e6613084a9098a1a52119c1b704c204241cc869f00c208cc0e981d1067e00bc34a82b710c113562b588d30d2216ec3a88688894f103c2c38938894b21cc03043ff8bce243c2fe815513850b8e38582a08227044c19c8690822715ac34f84d50d1e044c35384a505c61a6c46e837502121d143da87d885c70b8c34a83d302261a9c348868902de1f02171c56b0d3e0f1415b82e30b220fc41c442e3894e1a8c25182b7078a139c50241138d22129c351856b0d3e128c08484f90b46169c10d82710f16093405d81130d36175c1d183a90d2a0eac165802b056e0b8c241834707fe1142089c69109f2169c03085a304361e2c375838b09ba0fe4089844d07bf0d9c1ef44f9883e018426ec689080626c42c8850b0ff91356348856b027a234a263c16f08060002262c1730ced12ee27c8060894f1a4423b84a588061a221ffc3f907fd11de51f806087ff0ffc3fe447585ee149a22dc50b00c1068e13981a310ad08062a582010a8910f638b8935057a1ba221bc4fd00c10d162b8834488272444030440d8a020182115c22b00c109fe26085408273104c13f88790b6616dc09c440185f2156a1dbc3fb076d0ece06383b301d50f6e11d850101260a821e8c3650b810efe1ec844e87770064007801705590ede1db83ff08010ede4a284030ffd0e9e2b8875487331a5c0db877e872b13e42728213051d0e0622f819b13f90dee462806086e31ccc030434f834215fc3db87af08be1ae2019c2cd079a15f447380c7034a069c01942f98476018212ec6210ba503b61d68380806f115c15b82bb003d006e36086bb0382006c35680370d86011c34485b10aea064c030823301da03d40a786b3054a09c4375824b00fa065c2df833f0ab103b6251818b07921cdc0c980f511ea03a405f85c90bb6279a023c5b104ce01841198873072a0aa201bc03700361ab436586b704ee164c2ba853f02f224843c884090a1e011c344824b032e122407a86b281bf0ce4154809784660182023c33904ce05d41ea844f054601041ff88c106e21d1c1d3403780361ab413b86cb0b0e15d40e08037143e201442b8179129a252c3c8840d0a261f4c13781830f9e21c201bc6cb0d6e09dc2c38575079e2394381824b02f21e440cb850f09121acc15b803680370374344826100c208cc3ba813d0d86025c3d8801b008d025e25182710e1601f41a7404791de065c0e9401b8ad6123409e830f0aee25342c3809704c2006c3bb86bb0a2e24844a5857904e21d84317823d0c9e00b60e080610c2208cc1df401b812e)) (q (ReplayFast.packedGroup 6 0x1b7c187871083ff0f64027836082df05bc00d41fd8266151c0fe81ff10ad04ee09d82df8e3a152a15ec35107960baa13fc56f1295083604b827e81f3076c14f40f3867e013c0d8820d0e31006e00d86c0810302043a440938e5e1eb439c407594b6030c1e4885702fe15d403c80f90cc2041c2f2859907ea0af416f401b8d5e15ac35d831b031e1aa400d80970d7e16ec23b840d0126051c17780750d121ffc36183c907f20d6407986ac8723162437e431b86361aba1bec40b13010d864fa80d381a601ea18dc6c10ad60d8435f86b10d520df413085bb06360dc21bec3610d7e11dc1b086bf081a0fc435886bb06c21afc049868907921aa412085bb06fa0e2447b82b70d6e1acc417851a86fb1aec1b086bf0d62024c34483c90d5a0fc448285710cbe1aa412084570d86161c3968569034a0ddc2c381930b9613b40ee81ee81271aa412085bb04ce1034252809305510d86358801b0d510a0613183710eda0a040fd82a086b71e7435c43598482098400e4353826a106a1a7c3610f0d0d2615480930541066e0d2819b0d8d0cc625089ac865b079403d432780521b6a18fc7270d4e037436f431d83ce139211ec879133d018611e806086370f6c0304307872a0182178ca3b00c10bbe1988060835b06b4030409381260182113c22700c10b9632e80608023004403040d581aa0182170c32d00c10a461488060853b114c030429b9486018214ac9ff00c109d62798060849f1f84030423b882e018211cca0700c1029e0538060846f1e9403042298e560182112c72100c1082e4718060840f1fc403041e583ca01820f1c1e300c107ee114806083cf079c03041f789ee018202ec05d00c107c60f8806080bf017c03041f38a1201820f7c1ef00c107b60fb806083bf08dc03041db847201820e4c89b05b5047e3e48060805300a435f411587aa113a056c21b05c900a639180ad0f0600a40b78339023d00a601486a3022a1e143c180ad03921c34396879102f2065c03087d10bee07440e9877712da13040ed8aad00a5072601486a30f061f440308751079e02b40e4858d082d07260a7874f01d202ec3f1411f8fa20aa208ac0ad0e461d742c989610f0502b601486a30e4609843868783015a0a5c14e874f02de047c08a859112ca169c4848409085219e43b2411f8f061e14079811e815b1e0c39180290d46098438680ad0f0a1e440bc85f7023f15ac3bb40ad8e4600a4030878304c216c400887230f0600a435186eb05120454056805b80b6018208ac3c907e2100c20283fd12ee13342b5820b0eed02b62c8856b0246049c05680b7022a2a8428641078aca160c1c2831f004207ea07cc745151500a601482670e4500a6014872301ba1c340838783008e1e1449d8765023e09c442b81970fa2074407c85bc823f05ec39141078f061c8c19c87d113c500a639181670f0600a419c840313c60a8c09081430ec500a639180dd0e1a15d408f83ab0f06011c3c2893b0eca041c39f816701ca01843a682710db2296c42b8661005e161c3c8894d02f2081c3e9826f0306136c1a481e10c1a183c3108029060d05ee3a68060823f05ec08080bb023e1c3406e8722823f1c8c3e8811e82f7059c3914133840e082442b40e783da0182068c6fb008a1b22050c5170061020e2e3865080f3160c06840698062068424f857510561e3c138827500f201a407280e7010629941e081330d82059c03081c907e60fd405087830b6a1eaa050c1a10f1e09d4127872d105614440bd80870dd2111c05084ad0c55072613a808304e2143c2d78905089210242d485b50f060d5c0f9417b8a2223f2073c1a10e5a1b0c0d0872d0f0e1e3c03480e50aea127c03c8275049e20ac018879901061e1428883c1143a021c135856908ae256a050c51103421e3c13a824f10560284441837d0eb62612050c51108e60e442b484470b1623f2034c1a10e5a01a43c381a10e5a2944034c78f04e200c428780690d22028435240838e72020c04481c880d315d424f81a100f21e3c13a8271049e20ac018850f03820f3c11d85a9081205ec0a7815301ce01a40e48613044a150c4e9844282f7068413a844706360a6c0bd80690bc2184c31a835b0076077a11dc78f04e200c4287860100f20f3c2ba81a114ae127c3c78271049e1cb4415803104761c942da829502f61e0a14dc0351076181214ac7250342127c123814f01ce072410e81c1116d08ee0d089630f3a07ce51486f282f706843ce84471386150c4c28686826700c428780a18b62169203cc78f04e215d40d0824f0e5a00c428781c100f2028413886910ff6031c09986230e3502860bd81330b52108c05084c715461a920bdc7870d86286c0b7800080f306843968a530062143c0d0872d0f1e05ec0ba8271026601e20bdc2710ff61694099c7c706761c92050c689018e1ada043c377119617cc31940798b52109c0308721054900fe456878e806301e40188087007e0f542ba878f04e2126c43585630812108c21285970f0a1c9c0ba84b30a7901e60188087007e0f540308495053621ac211872700f20ce43c340798a7e0f540ba80790f0e1de4211844f008214b4193894509ee188c2d186eb08e2028448b40798a7e15ac3bd86230e7a108c3758287052a168c020809508e21a040f9403f892a08ec24f81a1007e07240998242807f) (q (ReplayFast.packedGroup 6 0x12ac0a386dc82bf0b1c0bd4149892e123425487410a661d9c25586dd027f1a9439284230e1e0ef42b98a4b059607aa063c4a90e8212ac36e84a30ef2125c246813f0a661d9c0a486a50ae60ed439284230e1e031c29b82cb11110526392826703ad04fe254874109561b742518779027e051e1068724828302cc335413f8e4a125c25586dd09521d0424680e38d4a06dc38781b5032e297442b80bb018e09c43b385270e1e065c2ae872d085e114c03d816b0021026e04b8741021210e426181d3032e026c0ad829f04e20a0c42b870e8137065c3a08645045e06d4387845708f624ec167407787920f1434a40318dba00c4387406185120a1c03d405189860d9425987c2802f0a14242400b8b76002c0398495002e0fa423b40178b76002c039848305121b44143807b002e0a1402883bb003202e416d83eb0379014619e800b0b7601cc2418289092a10c414286d1050e01ec0a384f1069e155c1cd839d0136027c154826901fe02d4059831d0621005e27f83630aad003e0a481408017103400585bb06dd002e03082f70b76038c007800b00ee19f400b835f09fe29542098591098e121c19582ff00a2057c0de81ea80ef018417b85bb027e11fc52a83bb09e20be403b413f81c6003c03082f70b76132409f801681c701842dd82f70556061426480e2830b0bdc0c2847f0356295400c42ab80c20bdc05c806105ee16ec24080e3827e0062007c0610b760bdc07182ad001e1324155400f85ee16ec162835f001e120427882fb85f2154a162c2f7067a16ec19b800f09fe0b14263855b0aa21a8423f815f07ba0bea156c0610b760bdc28282ab801e04fe1af84ff0801038e03085bb05ee0c4415682ab06120c0423a8533090e12d40de849d048205ec03d80e30752052c09f82a4896b121c17b85bb02be12d420684130e16014403d82ff02b6153c152430180c20bdc19e85bb0cc624ec333815f096a0f7417d830106d20142030c0610b7610341b7c3d50b2101862dd833d00c213c4186848105f207b41b78556898f0fac41840618b7615ac29f806109ea081e12d87d480c30cf42dd8061031e25041f58241081a081c0f6836f812a0dba12dc4050b2106be17b8a12814b161c13780a50b3503c60d780f104b50a46391833d0e4903c606b80f10521006e02d801a8867102405d855c834f069c2fc43a5874a052421944a5880a1292076c37501d9131623c849505b60ba416b436793aa10ec100404d809a0d9c02d80a2895b017c0f640ad892a02b424244a587aa240a250c0b5016619920aec44f089a057403d4027804e049a091c45f0905006e091801a82bb057400d44038806006a1fdc3fb003505660ac801a82b7056c00d405b80b6006a08dc11b0035047608e801a80bb017400d40b5816a006a0b5c16b003505960b2801a82cf059c00d40b38166006a202c4050035046608c801a821b043400d4117822e006a088c111003510e62c984388527164c14944338b2610ca21ac5930869126e2c98538806f16ac01b44958b4600da242c5a7006d120e2d2803688fb16a401b4427884e00da19dc33b006d11e62418036885b10b401b4289851200da143c287006d0a2e1458036851b0a3401b4429885200da217c42f006d11ce2428036850b0a1401b445f8a5e00da22cc529006d01ce039803688a7168401b44498b6a00da21ec5b1006d024e04985f8803f159c00f41398af604e209bc581026d09f613e887c884b0f3c29d43ad8ae211e2198c57d06610df61d6837c857b12a415e43818aee0e02199c3770665108e13084c4883f09042e2404b87b2012a1e3c3c70e6103de13180f6835713c40d5441d8052293a013c095004d081610288f88833107c01b44178b62287c01b43ff89ae1ba20efc1df07d6072a098c1310fa50ba621180368537099c06f423b8f8a099c06f8778808f00dc0238778846f0f8c1a88277100a252c4a6817900f202ec20483a9059620dc17482b107fe020c4f2405380361d442c6809704c208ec14d82370e9e014c17842df872a0b7a18bc3170aa1049e093801a8243048400d404187a61074020441386d229a2179c2f30aa90ff610884e487b71d9c49d870e87ab0ff400d405f80be006a1dbc3b700350f4619e8740837706ec1074115883a04521dcc7610f021c2219ec01b067a100c20943ab8922127c36b434f89e206ac1088534864b05d43cd416d82da006a175c33f0a4d047e11380e68217106431f85f50c96042c26d84ec81e724ec369406387ae013c261850505aa03cc0318324821f042455385b7138500de175811f0d4e0d3c3c28a3d094604241e48737140a11a407a87430e4e063c36f80970f0e064c0c583ab0036043c138874b10ba296c2b48769017600dc1e9848a87570d3c3c283ab094628f21d5c2eb023e1a9c1a787850f0e294c4ad83cf073314ec0c980f50e6e062c0fe83950d721a74075439582a6279447a43618cb6174c29288b8823f1e1c2b5877b023e063c36f42c7858e158208fc787023e1c9c3e3831e82f70f5c079411f8f0e256c393801b03820d3c19384a302f61d0c15b82bd005e047a0bdc01b009e047e13382eb02f609c442b8197023d0c7e04b831b93c6006a175c2eb0f0d0bbe3a8801a85d7294c36f871105de1c9c13082eb09890bbe2b5877b0e86294c388831f069e03d419342eb94a6) (ReplayFast.packedGroup 6 0x2ce02d8712812b02540c080b30676058c24140b3812a060419d806102ee076c15440958ada060405982670676051417481710512018414382970806164422884bb012a003400dc01b126e049a0a2c33b03c20cec1338061052e100c0eb844d07be1142059c0b303020a140b78144816709a4059818102ea05160c0833b028902ce13481810ada0cec14b8287016601820ffc02109461072059c403016507ee11f806083e303d43a041e1812e06f20ebc05b00360e1c093416382c60a8a048c26302ea02420e3c45f020106f60b782a482bb11e42414145854a06f411240b380b6049c00d80b301f605140ae4091812206e61128427002d06be17c88cc82c3143c01b404582c2011413281fe83031c9401081370f8e042419e80290946100c2c884e7030212ec522841907de02b438a8495090a050c19f84730a1e089c03d85590a420a3a0cac1b303ad05fe41481f082e715cc2ba80d0828f01cc172413f89762502089c1130d4904de06b86c8823f0b540a340d7831e008206ac449035e04fa010c0210ef1033e13182b2816b035c1124053878600ec30d88770f75011e04b8261053d008638f8021067210f405a85bb0eee09fc084894d079e03940238709016e1b5c04b826100a6030c14f80c5829e05ac0ad80e90176265a061c271124205ca029c04700a61c2205bc3cf01ca24340c681870a2a174c47a85cd029e28bc48240b5808e1c2401085bb0eee0ce421e869f01ba1b5c470869f01ba1b5c13f8109129a098c0b383c1126a02bc06a80b50166193c0dc80a7094e1d82057c2710e1601f412e89e880eb137c293404780420ce421e8047079e16ec3bb82770e5a201403a817f017e24340a989bd0329015e22d84ac808f00842dd877702120ce421e893b0b0e09dc3968417100a253413f866100f204c4137818303c218342f7846111d2033a010c057015e02dc02380c30d3e1c0c02b81c10042139c206891d018a287c19f820282230a14080801704c2002418784730d7a0a82023c057008e02be1778708808f091c023869f016e015c0e0802109ce0424206891d0976116c3ea858f0cbe03140888761085202b41f780af0ab904461e78498818b1cec530835103fa0b7a023c04700ad030e18f8056816f015c11d80210976116c3ea83f9016e015c11d813d0e121a7c06183b90b0e09dc1e988868187015c19e823b004212ec22d87d5027a1c2434f877707920f8c0e084e702121cec53081fd0b0e09dc3c088050cbe1cb40bc8791069602fc0bf810b056a065205bc419090a0fbc4898061050e05dc088805b024e02dc006c00d03d2047a02bc6d700ae00842738109123a031411980e50792030c3848137121a163c002814f02d6056c47a8975107201ec0c381c703f2151c2f4850f129a040209bc0210976116c3ea83f9026d030e08486d700ae008406282330792039448e84e7048e0634134818713b2030c0fd890d03fa0aaa0fdc0210976116c3ea83f903f6244c0b78225055108ce01084bb08b61f5448e81090d3e0a04384811507820f5408c82370b0e08cc39d411982ce10a424282711226018452d822500b602ec154812701f60e8a08ac3f902ea0452062c6d70ec20dd41d8811901ca0e0c1f88137121a00140a7816b02b625d4074807b030e07e4062413781ca05bc002411d826e00ec1d941198dae015c01084bb08b61f543b083b106ea247420684e70d3e0a043848119127607f41ea816700d2047416e88f7040e1254242850f00c2151403e843b0b71081e21683ed044a006c03082a4823b1cec26582d706a219c208cc2810e121b5c02b80210976116c3ea891d081a139c1fc817500d202e41ec844f081205e420c40b989960b5c10180b90832143c533845080af23841d5800a80430ab402b8207099a042440683c102321ddc48289350712008418f86d711c2061c14087490e120d3419082b1143a08f4415854b011217a202bc0570eee0466103847700bb0be411c81ef03da079408d811d0232016c02e807b054a228c18840578d3e0f2410384cd0a7e0ab440689050712164402b81ed012e089436b812911c209ec514890d0ba60d34190820080af0f241c48021120a14fc02b811b00b60b1436b88e104f6061c4a7834d06422874158820102a217a2162c1c1012e00240ca82a50e1205fc3968060855b100c2c8420786de081a155c5e90d72209a145c473090504be19a812f01d1081610280a484af0dc40ad816b044a0b8a122c16b00f507ee15082a303f61e2a11fc177134108be11f806083af0a2c12b41ab845e075c38d82f70e4a0cf427882e7066e0d1c40681aa845f14140ebc481061a1c7c392833d09e20b9c18b83eb031e1b220dec427090906ae1da89a8830b0da42ab413f80c204fa0b8c2e90909057e1678344829300ec15e414788f20ff416d40f9850a098c25c817101f105061228449054d04fe039844909050406142848281230a1419d82a680471954131867306e2008c22580910cd6017405a81268123195413180b301fa049c04884b880470404011814081c71b743a0877901c6051c36e8741098214cc09f876681c71de436e8741032e06dc38780e30ece051c2f686a481c71de4260815f01c61c92063c497095612a436e8741018e06143528149032e06dc38785ed0ece0f4c3de848a830b12a43a084a30ef2)))) (q (q (ReplayFast.packedGroup 6 0x2760a881530882027204ac2a502b605ac0e3807a811f03c40ed80f5044901c622482f901e101ae19f854080b30a14130804702b605ac0ca807a808711e4107402f80860254010802f078201c4224878300d61a940c786dd00b21c3c1428261018a011a035c021008600bc035808b82ce0374114870f04e2018442b8197041501c6038818f0d4a1b7404b80f104c21c3c02c8327011603fc070814681171c3c352819300fe00440ad816b024601ea03fc2710ee20182038c31f00d7063c36e405780e60be406a402f8042063c021843d012a0084045802f00160c9c0ff80570d1601643638285002e0574145806b07aa10144a0406b887a164408f813e80af285c21e811100ae0fc41ea840500d608b4333406b887a044402b840507aa002c193805900160c9c21e87fd0326057423c803d0512125434a82eb0fc9015e21e800b064e04242c884e708b612ec02b868f0cce29141ca89070dfe064c0c5812b0e0a0dd41c9885307220d9a02bc00b064e016421e85910976116c273800b064e1ff40fe8a450d2a04ac34d837500ae102410385b9029e01fc1ab89df1076023a02bc1fd092a121428782710c22033452d402f812a022c50b8043087a008422b849100ae1a2c0c9818b126a01c4193806b00b21c1c363849308da0a1408080170d9a0abc065850f081223d42238345005e22ba038c43d081a0be423b80c900ba096c1b7821703dd015e18780a90a7e124422b8a17087a025c07880fd0326241c49a818b00ae1c1c249846d0dfe007c157838307e2203425d81ad00e202b207ec30f015214fc50b843d012e03f41f8858f02321024222814f0022049e030811b80b607b208cc43d092a1214238806100b6039a07ec43d09220c3c22b80a90a7e1644273845b0976124c23680ad055e016404b80f10ffa1a54038c207085205ac03883dd06e6073a054c097087a0c9c206847703da016c08d80610021022e021843d012a0084072808b05020424054800b064e07fc0c9803d0d9a046434c83d5080a03f44a04119811603940058327087a0a043638193007a0f040b3859109ce04fc0fe820702321214369806111ee0dd403e83f507221dba054c043011610f414086c7012a0f04072802108ae0eac0c980a9064e1e3401e812d07e2049c24a8409047a16ba093c3c1120a115c36383270f1a064c28783ad068a066c0fa823d0b9a187c30885af024e0b3a096c43d0116059c2c884bb027e081c05640a98086022c0b3843d081a0be412d836f054a02a44a0411f840e10b412240fd823e057423c80fc8153018422c846501520ca2095c42914fe0202094c15b048903fe03986dd0e82090406a40fd85121f9424a40f580c2056c15140f185420aa40b580608197053c0a882a5043a1362064c43d050e048a00ac0151279030611882a681530a2403086d10309027e13182850eda050446a807a8117059c133843d054608bc18d406380c61c52040c4290ab9010e3928137012a0084021802912c610340408691079e16441f8822d0949020601489630382020437d80d1071610342c884a507aa058a040c029048e10344b18591094a11640a540438042025409b8043038201641e08907126a0424251808108ae064c07a818b003e0e0c1c885690e2e192c3a4826d0c12187c05481a901820b3a040c1c100b21bec1e08907126a042425181930e6e03d40c583950e2a185c38d837510a60e4c1c8843b0822080437440598782128c1cc4043812a0084392813703821a4402186fb01a20dd44378715009e1e2402c826501e2128202cc021032607040b984570ad20e441e0826d0102062c02c408184ca02a405d80fd05e205940ac807a80b3162c0b4404389460f040e0869102e6010c22b878d032600f402c84a1126a241c0be801f072215a41c285d10e92192c136846b0c8602a406484d901960d4c41d85e280b3010c34881c102e6064c01e8715009e115c1e08193031601641ba83910ad2162c135824d019605a202cc4a30782115c3c687150d221c6c1eb8059029e03fc05d824d04d604b42b48357011224a400f4059943a115c3c6801f072215a42c5826b0c4a1d2412680c911fa070a021c1c10d22064c01e8715067e013c02184a102fa06c433d85cf0e36143c10e859f11ee10ec51040438d2207041e084a302e6064c01e8715067e013c021814f0102075410e82270252016438d83750722022c09981a30a9210fc2cf408b89461ce41ab8a210a96143c29284eb05b2196416588830c9502060a781c109461a440b98193007a1c540cb81cd14ba092c1eb812b04e609ac38d873906ea032c1ab808907221b942a584eb0101010e0e08691032600f438a808b0d2207041e08173032600f438a804f043a089c09481590086093452e827304d6016438d837511121b94168405987ae2542021c3c10d2205cc50e8193007a1c5405d80ff07ae1c6c1ba837d01960e4404086330346177c2ee85eb11fa0164021808e81170f040e08173143a0cfc02781930a7e015c0ea819714ba092c05d826b013e1c6c1ba837d0115027e1eb82d50606027c07f403d8782128c15b897906660af40c589ef10fe1d7c2ec803c813b02742a5406380c61c6a0b8c1fd0b6e1ce209fc45b027d027e04f83728297120c24a814b060d058e22c8483092a0a342184145894a1642093c40b0ebd) (ReplayFast.packedGroup 6 0x3140fe839506a2014c09d401d81e60fc400e80fd10a61d9a00ec0f307e20c4c080810307c2007408382cb01c61a9438786dd0e820f1c1e686d481e70f6c079806300ea0f84085407581be01d2085c6470e1d03ce085811101e600140ad8225086a0fbc08b81ec82230c4c077809701ea07b40f78025105207ac17680ae82170c4c080826902060f840838439001e08941a4400f8856003c1d1410780260be405cc0b9020b00940f6410381be149c06b821901be149c06b849b04220be40f741018626025c07a81ed03de009441480d681e703cc36340ed836a03b2021c4c501be010a07fc06b014a251207ec2490d1d017602e802881c7297c1938a5f0d05002600480e28007083400140f78012090a07ac4b70005020e004808281e30cbc00140ef8742000a076c66f0005038633a800281bf0c5400140dd8a0e000a06bc4b10005004e009800281ab0b8400140d194fa000a066ca7b0005032e14e800281930a5400140c593f6000a061c341000502fe127800281730dec00140af8f9a000a052c1f70005023625e8002810f0024160406b83e6000a033c46f0005018e21b800280bb12fc00140518ad6000a027c2c3000500f62608002805f0cec047402d85a61cbc31081530c82070a010c19d043e280a004c4630007002401080d700050086010802d001200bc2b783c1094601741ca8a0508d2161c4a5894d11d2187201ac6030bc600d4110814c805b00f4123802f0042002406b802d0d921a44068886f0e2a129c3c4402d807a013c01686a4809f00f4017856f004200241e0826302ce24d44a5894d015e0a7c0ed822501ee065c47784b8807b00bc01080090946035c02786fb1276064c38d803d0e2a088c056404f805e15bc01080090782035c49a818b009e1a3c3638167045209c4490807900d62934064404f8042064c00483c1005e15bc2518935120e013c06a89468013035c0044045900a09dc2fd80a480830f242b78745025d0026004804100a20114089405180120104028829080bb0f2439b802080a300bc01084a307921d142b7894b12b2064c39b812f0316281449887b4808300bc00482910d92010450f880502f21e44028805d078a0ec438a80c50e350176017856f00120a4413b80790bf605e401084a300ba255415d808713110176017856f00120a4413b807902f2008425180ec80a3008427484eb005e15bc40285fb010e119c03340418042128c0c983c90e6e281407082bb1526032a004c16f00420174193833d05f212cc36e83250226002419e8853019a1d9c03183d306ca130c22a80411115002625982f9064a044c1e4816f00120a94017802107e20234522806306ca014420f8451043609d42108292811b0cf42738323083e1d0415b83850316064c1bb837907ed01760b78021005e14fc25180bf0dba0ce4201866d09ce04fc00080a9011a017450f8179017210241df40bf805e00840b780bf01ba04f40238113018607c205fc02f004205bc2b780bf01ca099c114808d01be09c41268079017603bc3a083c5056e291443685fb07120c8c04340bf817e044a070c3c9005e15bc010874504bd02fe1e4802f0042128c2b785871296038419c82ad03c2139c13888e500f2166c078895505760afc05f838312b2202409740bf8b0e1cb40818183017d03c61e4802101db0f9431e82bb1409038601780210ade252c3878a1f0326062c08140bf82f202fc1f384ec817f15bc3c0865f100a05e43c880bf021503361e4883e81970f24010802f120a128c2b7804e816b096405a829e8157143c11540a982ea037413186dd06720dc2046c1750d8e0a6c387405d8dba0ce408a805c80d7025c035404f8042062c01789ef0b921d243af851300f224cc2a2808d0ddd011601780210d9215bc37d80d104ca0ec44378715009e0bc4022409b844202aa031c3d10e7d017609f8590803b2264005c3a5073d000e00186dd0d920c9c23b85bb081a10141ea805d1281000e1e08327005e00843e8800b01360b7415b833312f202a41f080630d0a098412b82e70d4a03844a4801d120e03543b3802b000614741cf84090b85018e0108725081a018a054c021056e0c9c07084e70152037434240a98e4a0344173880d01d9026e005802f0fa20f04193856f004202a406580cd0d0a09841ac819304ae115c24882e701aa15a40c5809b06f2123a06ac587005d032e3e880cb064d02a6054826701ba138437f40a9805e008439287150df6034420682e7009e130c132840f0f2e19fc0ec850f0922065c1d385c2801700bc3e883c1064e00840c9800b056e0ccc4bc818b01c2139c05480d503de07740668703020e172c27640e1948a008206ac0e500420f0401782b7066624ec054826702ce0a7c0f7827103ba296c098858709d902a6010872500c70b9c082400b805e24ec3e88063015203540058767015a1d0206ac02f0e4a06ac20682e7028902a601083c1005e064c49d856f08ae032c0668907126a062c08380a8819b00bc01082990d49032e3928715081a0b9c3cb8591094a138c0f74063805e24ec065806304ce002c0ef876702f61d02065c021005e064c2b784570b0e1cb43c8827711d220144a681a5040903264bc8021120e064c3a440758a4e01d42998219093503162878595156e1222056c17908662012054c8e90b921d2430f851d02bd)) (q (ReplayFast.packedGroup 6 0x904014805d0011002e02e826700520904003806303de06fc0e94005943e1c3a001c0510016001400186dd0022001c19d828100350046003800500061b7400580110f060284387804b01ee0ec41ba858712722afc22e8988801f01a40034005801600443c1800f002e001400cc33b050a06e40de4005800e091c3528571001e1b7424f83c902de145c3a283810b32263c002894b07e2010448288f7031a202a00bc0070dba1c3c1348016801f001c0b7800f002200643878a1f0f05005e050802e80230234008400d850a098c04f84490181002e003800b0006005c006401b80d21c3a00bc00b02ce098c140801708720a1405a401784c6059c17c829f01661c2a005c0070016003c16e83c10d4a1b7424f818d030e005c3c1801b00420e0c00f899906420c643d44021830e06341e083f107ea0004043814f0252186447a80e903f221fc05e85148037001c1c4838507ea007a00bc007030e063424f83c10ae20b7403182f9011a005c033894d055e02dc1c2819f1331005e14284490aa60a9422f8128801f00f404b826103a628dc0d9870b0252011a005c007001a001c1e0803d012e005c352800f001603fc4a280cd03de019c0f681e7062206fc0f282af00b602bc094807b05ea0bb4086812113821f5c3b3400f800e0f8c387809703820f0400d800f0052125c50f84250046001c0f781ed03c611c402d807b00c210b401b400f800e032c03182af03de07b44a48389037e078c02d876707e202bc03d82f5001d006e00383e306261c3c01e81c1003600a424b8a1f084a0084011c4e703fa1efc1ca871c8043001c18981ef00ce07a423882af042600dc4a484290ecd006e003803d0196018c0f781bf03d202bc10a82f2802f00f4035802c801b1c3c03486dc800f0144392800d002e03e40034017802e00340b3800704c615bc00d84b90046076c06d829f0b0e0b5c13882530391006e006800709720a0402d81db0872018c0f64017801a001c07c80df001a059c00382630ade12e4037806d04aa1d9c1d880d30b0e0bf2006c725000e0034142801b067605741db801680371a94010801b0dba1d041e48839029e00ec075861b048e06340c38005126229d2010c0df004204a4211828500020fc400588f707d21d9c2ae80d704a2029a010c4730375005e19d80070042005a006c725001a001c123816f004a044c3a0807700361b7401d818d030e186c075893113a60e0a012c00d02de001c123842302260f2436e80df0ade00041f880110f0606340c38959120a031c13f85c90069006e0db80ef01c225f413082d701321d62006c56f0e4a006c00386a5129a003421c878304ae09fc13080b70db9006e00387250846037c2b786a50dba161c17e894d0ece02dc29382791135001e02880068027020c2c18a88801b004c17c800980c602e2003c725000e0034004816f0676014c047826900360edc010802708a20f64012401b88f2029400d402782de0cec010844e804b03ec013402182de0cec21381d7044a01840de401b87fa010a003c7250e1e0034004810900361b743a083c502de00843c185f104ee1cb40bc8079033226240c68379000e0112010c0090b0e004c25982f900c60a9444e8552803b12cc0d7401b8e4a037c084800900221c3c3c18277015a20140bc807901ee0e3c1c68988802312cc1b282f900c6156a006c7250012008419d831f00420074004833b004a05b404b801100ea0a24030806b014a016c073800d042e0fec00d402181de034200cc33b012e07840268060801703c4203400980a21c94028870f0012042400586dd00321d04029878306a20f0425780390d26110c553802106ea0474452840b056220ac39c804f0442020c26789aa804312bc010806500e60c141698397083500e6029878306a20f0425783f307ea00e41ba882b021e015a01cc3f507e6014c3c18351078212bc415810f00720dfc02bc04f010613442698568809f06241ff85448033042436e80190ece23dc02b87830ece031c06f82dd07ea20ac3ec818d030e0abc043859f00ce186455384e70312178200cc0df01ba149c06b8479032e297405d808101fe0064016c04f00cd00861a883cb00761eb40c880210059019603982d30c4e18842ff836100ca0552039c1250126067410f89ab0412092a029c0730026112403182fa80131c3c0058008804b11cc0764009803a01d406a84e70052070404580090d4a031c1a8839503fa152c212871c803b070416e8008802b0f0404d400b80a21c9400e80ff07b6005400e800b01b203bc04b826701ea014c0e98025061a05fa005c3d705aa002a00ac01d01fe285c00a80750d4a1c3c36e809b831a243436a4015803a037c29380d70432026c08180dd061a141400a80bf080e10e4112815b0022050c090409b812e03d40f7804f09c6085a03ac097020a03d200ec0c5003a018c21c83db07c6018c03a84e701ca15bc38780c30e820f04063831f0dba043c3c8809b02e228744e840c5818a0f6a029c00300a5031600e83130616031402980d981b21e0c38786dd0e820f04396880502f202ec20483a90596071441240d980260346101870e80a703bc04b826700a503161eb80df0a4e0b5406b848b0432036424d834301a201ea029c0f503960b2200eca1701e60fc400e86a50e1e214c09c876709ce018c0618075018e) (q (ReplayFast.packedGroup 5 0x14004800306760242001c0070002002400280030056003c008800d00150046028870e80170cec0018051000e1d0401886dd0ece143c0d0800a801f000400280090676099c0fd826702ea0cec04b82a6801b0ba431c400b800e15c41258aa504e2159c1d7847c801300140008019000e00042b88005000601dc08980510e821c3c32f800b00120cec0f080168017001c138806100fe092c03e81a714290026028800500161e0a002c001000a003400380090a2e07042b88003005601443a0803104c6161c058859701ee1024303400980a21e0c00382f9096601440ba8571001e1c3c06785870011003e01f8006801b0014000800d000e000c08983c9093e15c40288741001e001c01d8517059a08d400889cb14e6147c20a400f8b0e001c089800300a21d0401d83c9093e145c2b885991272273c47a895f0c8619243b585ff0a920d540ab400d8002000c0e080510f0612cc17c816f037a0074141870b06d6016c05180c900a9002603184b304e20a0c385859906d602aa002c001001a001c028800901520012006c00100a2002436e800702de014435283c90e8a23941388047000900261938001067a002436e400180a2003c000800d050a059c13180b4801b0034009801f0d4a001c1a886dd1156186c05b4013801e000402c400f80a2000400a800f00250056006800100061ca400a801b000e1a3c034868a8037001c24b80150e1e00c436e8519034220440c6818706b5005600f86a5000e0d4404b81c1092e14fc001801b00c201f40b5805b03da139c035854b040200541b6871d0146054409a87b28037001c1a88097092e14fc38780330ece006c27380ff0a8a10a40b0401b800e07b40f7805b00be11c401b8429085e0cb44a24015800e0d4424b89c3013a110a007c007012e099c0b3822900c2012402d81d1037e039a006c0510002003c00a8167001a1e0a00ac001001e001c342801500d20c9a00ac1670892018c17c81270549003e000800f0f060a1422482f90129003e00086850016003c193400b80e20024134400180a2001c00585170a7e10e4000831f050200c2005c00100161e0c06182f904c6059c14f811b0e15002e00580138dba006c0034001800e0054000853f08720f042bb8517092e0d7412382ef003e200c35286dd007605241c0861b104e193415c89310025000600a82470782002400f86a50dba186c41c8827029e00041f88905078e23dc0c3880a802b001c1e080150a2e125c00f83510a92008438780a1000e15dc087827d0e390086044808511ea1a9200ac0090e1e1a9400a86dc8013000c0048028803f000c3a04011800e16b42b383308013) (ReplayFast.packedGroup 0 0x2014439240018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2451689 : (runProg 6 (evenMask 217) (s2451689,get4 s2451689 0) p2451689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h3 h10 h22 h26 h28 h29 h33 h42 h58 h60 h64 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u30 := (R (R (R (R u26 (R (R Z1311 u10 10) u25 25) 26) u28 28) u58 58) u154 154)
  have u18 := (R (R (R (R u26 (R (R Z1312 u10 10) u25 25) 26) u28 28) u58 58) u154 154)
  have u32 := (R u30 (R u29 (R u26 Z1501 26) 29) 30)
  have u14 := (R u30 (R u29 (R u26 Z1506 26) 29) 30)
  have u62 := (R u30 (R u29 (R u26 Z1507 26) 29) 30)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2451689 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u7 Z1139 7),Z2370,Z3488⟩,⟨(R u7 Z338 7),Z1584,(R (R Z2641 u113 113) u123 123),Z3930⟩,⟨Z595,Z1868,Z2794,Z4039⟩,⟨(R u18 (R u1 Z821 1) 18),(R (R (R u42 Z2138 42) u58 58) u170 170),(R u57 Z3015 57),Z4161⟩⟩,⟨⟨(R u18 (R u1 Z45 1) 18),Z1201,Z2412,Z3645⟩,⟨(R u71 Z370 71),(R Z1654 u94 94),Z2657,Z3955⟩,⟨(R Z701 u94 94),(R u37 Z1911 37),Z2824,(R Z4074 u32 32)⟩,⟨Z926,(R Z2218 u105 105),Z3245,Z926⟩⟩,⟨⟨(R Z164 u3 3),Z1226,Z2450,Z3753⟩,⟨Z497,(R Z1735 u33 33),Z2689,(R (R Z3978 u14 14) u62 62)⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z1997 71) 101),Z2862,(R Z4112 u62 62)⟩,⟨Z970,(R u60 (R u42 Z2235 42) 60),(R Z3311 u124 124),Z970⟩⟩,⟨⟨(R Z296 u69 69),Z1425,(R Z2511 u33 33),Z3825⟩,⟨Z538,Z1825,(R u101 Z2736 101),(R Z4000 u22 22)⟩,⟨Z791,Z2052,(R u57 Z2921 57),Z4141⟩,⟨(R (R Z1046 u5 5) u22 22),(R (R Z2275 u106 106) u124 124),Z3382,(R (R Z1046 u5 5) u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u7 Z1149 7),Z2382,Z3506⟩,⟨(R u7 Z342 7),Z1589,(R Z2645 u123 123),(R Z3939 u14 14)⟩,⟨Z599,(R u101 Z1890 101),Z2798,Z4044⟩,⟨(R u18 Z868 18),(R (R (R u42 (R Z2143 u10 10) 42) u58 58) u170 170),(R u57 (R u29 Z3123 29) 57),(R u18 Z868 18)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1210,Z2420,Z3661⟩,⟨(R (R (R Z410 u10 10) u25 25) u137 137),(R Z1658 u94 94),(R u60 Z2664 60),(R Z3960 u14 14)⟩,⟨Z705,(R u101 Z1935 101),Z2834,Z4088⟩,⟨(R Z938 u3 3),(R (R Z2222 u105 105) u123 123),(R Z3262 u123 123),(R Z938 u3 3)⟩⟩,⟨⟨Z184,Z1358,(R (R Z2461 u64 64) u176 176),Z3757⟩,⟨Z505,(R Z1760 u106 106),(R Z2697 u124 124),(R Z3984 u32 32)⟩,⟨(R u71 Z749 71),Z2022,(R (R Z2884 u64 64) u184 184),Z4118⟩,⟨(R (R Z995 u28 28) u148 148),(R u60 (R u42 Z2239 42) 60),Z3319,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z1444 u90 90) u124 124),(R u18 Z2551 18),Z3896⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R Z1843 u164 164),Z2754,(R Z4006 u22 22)⟩,⟨Z797,Z2056,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),Z4146⟩,⟨(R (R Z1075 u69 69) u93 93),(R u101 Z2304 101),Z3388,(R (R Z1075 u69 69) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1167 71),Z2389,Z3545⟩,⟨(R u71 Z361 71),(R Z1603 u93 93),(R u60 Z2649 60),(R Z3945 u32 32)⟩,⟨Z632,(R u101 Z1899 101),Z2807,Z4049⟩,⟨(R u18 Z880 18),Z2188,(R (R Z3208 u94 94) u125 125),(R u18 Z880 18)⟩⟩,⟨⟨Z155,Z1217,Z2430,Z3668⟩,⟨(R (R Z436 u89 89) u105 105),(R u42 Z1723 42),Z2674,(R Z3967 u14 14)⟩,⟨(R u7 Z716 7),(R u101 Z1940 101),Z2843,Z4096⟩,⟨Z947,(R u60 (R u42 Z2226 42) 60),Z3294,Z947⟩⟩,⟨⟨Z188,Z1375,Z2485,Z3810⟩,⟨(R Z519 u3 3),(R (R Z1788 u3 3) u33 33),(R u37 Z2706 37),Z3989⟩,⟨Z765,Z2028,Z2906,Z4123⟩,⟨(R Z1017 u82 82),(R u60 Z2243 60),Z3324,(R Z1017 u82 82)⟩⟩,⟨⟨(R u71 Z327 71),Z1553,Z2594,Z3906⟩,⟨Z574,Z1852,Z2781,(R Z4011 u22 22)⟩,⟨Z801,Z2060,(R u60 (R u57 Z3001 57) 60),(R Z4151 u62 62)⟩,⟨(R Z1125 u82 82),Z2329,Z3427,(R Z1125 u82 82)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1174 71),Z2404,Z3632⟩,⟨(R u71 Z366 71),Z1641,Z2653,Z3950⟩,⟨Z687,(R u37 Z1906 37),Z2813,(R Z4069 u32 32)⟩,⟨Z919,(R Z2195 u171 171),(R (R Z3233 u64 64) u191 191),Z919⟩⟩,⟨⟨Z160,Z1222,Z2435,Z3742⟩,⟨(R (R Z491 u90 90) u106 106),(R u42 Z1727 42),Z2680,(R Z3973 u14 14)⟩,⟨(R Z728 u143 143),(R u37 (R u7 Z1971 7) 37),Z2856,Z4107⟩,⟨Z958,(R u60 Z2231 60),Z3304,Z958⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),(R (R Z1390 u89 89) u123 123),(R u57 Z2493 57),Z3820⟩,⟨Z526,Z1814,(R u37 Z2714 37),Z3994⟩,⟨Z785,Z2033,Z2910,(R Z4129 u62 62)⟩,⟨Z1021,Z2267,Z3351,Z1021⟩⟩,⟨⟨(R u71 Z332 71),(R u29 Z1568 29),(R Z2616 u179 179),Z3920⟩,⟨Z587,Z1864,Z2788,(R Z4016 u22 22)⟩,⟨Z806,(R u57 (R u42 Z2074 42) 57),(R u57 Z3011 57),(R Z4156 u62 62)⟩,⟨Z1129,Z2358,Z3469,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1141 7),Z2371,Z3500⟩,⟨(R u7 Z339 7),Z1585,(R (R Z2642 u113 113) u123 123),Z3932⟩,⟨Z596,Z1869,Z2795,Z4040⟩,⟨(R u1 Z823 1),(R (R (R u42 (R Z2140 u10 10) 42) u58 58) u170 170),(R u57 Z3116 57),(R Z4163 u62 62)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1203 u22 22) u32 32),Z2414,Z3647⟩,⟨Z386,(R Z1655 u94 94),(R u60 Z2658 60),Z3956⟩,⟨(R Z702 u94 94),(R u37 Z1913 37),Z2829,(R Z4075 u32 32)⟩,⟨Z928,(R (R Z2219 u105 105) u123 123),(R (R Z3258 u123 123) u125 125),Z928⟩⟩,⟨⟨(R Z165 u3 3),Z1227,(R (R Z2456 u64 64) u176 176),Z3754⟩,⟨Z499,Z1750,Z2692,(R Z3979 u14 14)⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1999 71) 101),Z2869,Z4113⟩,⟨(R u18 Z971 18),(R u42 Z2236 42),(R Z3315 u124 124),(R u18 Z971 18)⟩⟩,⟨⟨(R u7 Z304 7),Z1426,Z2541,Z3854⟩,⟨Z540,(R Z1839 u164 164),(R u101 Z2742 101),(R (R Z4002 u22 22) u32 32)⟩,⟨Z794,Z2053,(R u57 Z2923 57),Z4142⟩,⟨Z1050,Z2276,Z3384,Z1050⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u71 Z1161 71),Z2383,Z3519⟩,⟨(R u7 Z343 7),Z1597,(R (R Z2646 u113 113) u123 123),Z3940⟩,⟨(R (R Z621 u5 5) u14 14),(R u101 Z1891 101),Z2799,Z4045⟩,⟨(R u26 (R u18 Z873 18) 26),Z2170,(R u57 (R u29 Z3124 29) 57),(R u26 (R u18 Z873 18) 26)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1212,Z2421,Z3663⟩,⟨(R u65 Z415 65),(R u101 (R u65 Z1692 65) 101),(R u60 Z2665 60),(R (R Z3961 u14 14) u22 22)⟩,⟨(R u7 Z710 7),(R u101 Z1936 101),Z2837,Z4090⟩,⟨(R Z940 u3 3),Z2223,(R (R Z3263 u123 123) u125 125),(R Z940 u3 3)⟩⟩,⟨⟨Z185,(R (R (R Z1363 u25 25) u28 28) u155 155),Z2473,Z3767⟩,⟨Z509,Z1765,(R Z2699 u124 124),Z3986⟩,⟨(R u71 Z751 71),Z2023,(R (R Z2885 u64 64) u184 184),Z4120⟩,⟨Z1002,(R u60 Z2240 60),Z3321,Z1002⟩⟩,⟨⟨(R u71 Z319 71),(R u30 (R u29 Z1451 29) 30),(R u18 Z2560 18),(R Z3898 u14 14)⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R Z1844 u164 164),Z2765,(R Z4007 u22 22)⟩,⟨Z798,Z2057,(R u122 (R u121 Z2977 121) 122),Z4147⟩,⟨Z1118,(R u101 Z2311 101),Z3390,Z1118⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1169 71),Z2392,Z3550⟩,⟨(R u71 Z362 71),(R Z1605 u93 93),Z2650,Z3947⟩,⟨(R (R Z649 u69 69) u93 93),(R u101 Z1901 101),Z2808,(R Z4066 u32 32)⟩,⟨(R u26 (R u18 Z884 18) 26),(R Z2191 u171 171),Z3211,(R u26 (R u18 Z884 18) 26)⟩⟩,⟨⟨Z156,Z1219,Z2432,Z3670⟩,⟨Z467,Z1724,Z2676,(R Z3968 u14 14)⟩,⟨(R u7 Z722 7),(R u101 Z1941 101),Z2847,(R Z4100 u62 62)⟩,⟨Z948,(R u42 Z2227 42),Z3298,Z948⟩⟩,⟨⟨Z189,Z1384,Z2486,Z3811⟩,⟨Z522,(R (R Z1791 u3 3) u33 33),(R u37 Z2708 37),Z3991⟩,⟨Z776,Z2029,Z2907,Z4124⟩,⟨(R Z1018 u82 82),Z2254,Z3325,(R Z1018 u82 82)⟩⟩,⟨⟨(R u71 Z328 71),(R u29 Z1564 29),Z2606,(R Z3910 u32 32)⟩,⟨Z575,Z1857,Z2783,(R Z4012 u22 22)⟩,⟨Z802,Z2061,(R u60 (R u57 Z3002 57) 60),Z4152⟩,⟨(R Z1126 u94 94),(R u42 Z2330 42),Z3430,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1175 71),Z2408,Z3633⟩,⟨(R u71 Z367 71),Z1650,Z2654,Z3952⟩,⟨Z693,(R u37 Z1907 37),Z2815,(R Z4071 u32 32)⟩,⟨Z921,Z2201,(R (R Z3234 u64 64) u191 191),Z921⟩⟩,⟨⟨Z161,Z1223,Z2437,Z3745⟩,⟨Z493,(R u42 Z1729 42),Z2683,(R Z3974 u14 14)⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1973 7) 37),Z2857,Z4108⟩,⟨Z961,Z2232,Z3305,Z961⟩⟩,⟨⟨Z287,(R (R Z1391 u89 89) u123 123),(R u57 Z2497 57),Z3821⟩,⟨Z529,Z1817,(R u37 Z2716 37),Z3995⟩,⟨Z787,Z2034,Z2911,Z4130⟩,⟨(R Z1022 u82 82),(R (R Z2270 u106 106) u124 124),Z3352,(R Z1022 u82 82)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u29 Z1569 29),(R Z2618 u179 179),Z3924⟩,⟨Z588,Z1865,Z2790,(R Z4035 u32 32)⟩,⟨Z808,(R u57 Z2076 57),(R u57 Z3012 57),Z4157⟩,⟨(R u7 Z1132 7),Z2359,Z3471,(R u7 Z1132 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1145 7),Z2375,Z3501⟩,⟨(R u7 Z340 7),Z1586,(R Z2643 u113 113),(R Z3936 u62 62)⟩,⟨Z597,(R u37 Z1885 37),Z2796,Z4042⟩,⟨(R u65 Z849 65),(R (R (R u42 (R Z2141 u10 10) 42) u58 58) u170 170),(R u57 Z3117 57),Z4164⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1206 u22 22) u32 32),Z2415,Z3649⟩,⟨(R u1 Z398 1),(R Z1656 u94 94),(R u60 Z2661 60),(R Z3958 u62 62)⟩,⟨(R Z703 u94 94),(R u101 Z1932 101),Z2832,(R (R Z4077 u32 32) u62 62)⟩,⟨Z932,(R (R Z2220 u105 105) u123 123),(R (R Z3259 u123 123) u125 125),Z932⟩⟩,⟨⟨Z181,Z1228,(R (R Z2458 u64 64) u176 176),Z3755⟩,⟨Z500,Z1751,(R Z2694 u124 124),(R Z3980 u22 22)⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z2000 71) 101),(R (R Z2880 u64 64) u184 184),Z4116⟩,⟨(R u18 Z973 18),(R u60 (R u42 Z2237 42) 60),Z3317,(R u18 Z973 18)⟩⟩,⟨⟨(R u7 Z305 7),Z1428,Z2547,Z3866⟩,⟨Z546,(R Z1840 u164 164),(R (R Z2748 u113 113) u125 125),(R Z4004 u22 22)⟩,⟨Z795,Z2054,(R u57 Z2924 57),Z4143⟩,⟨Z1053,(R u37 Z2278 37),Z3385,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1163 71),Z2385,Z3521⟩,⟨(R u7 Z344 7),Z1598,Z2647,(R Z3941 u22 22)⟩,⟨Z626,(R u101 Z1892 101),Z2802,Z4046⟩,⟨(R u26 (R u18 Z878 18) 26),Z2177,(R u122 Z3195 122),(R u26 (R u18 Z878 18) 26)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1213,Z2424,Z3665⟩,⟨(R u65 Z418 65),(R u101 (R u65 Z1698 65) 101),Z2666,(R Z3963 u14 14)⟩,⟨(R u7 Z713 7),(R u101 Z1938 101),Z2839,Z4092⟩,⟨(R Z943 u3 3),(R u42 Z2224 42),Z3292,(R Z943 u3 3)⟩⟩,⟨⟨Z186,(R (R (R Z1364 u25 25) u28 28) u155 155),Z2482,Z3769⟩,⟨Z512,Z1773,Z2700,Z3987⟩,⟨Z754,Z2025,Z2889,Z4121⟩,⟨Z1004,Z2241,Z3322,Z1004⟩⟩,⟨⟨(R u71 Z320 71),(R u30 (R u29 Z1457 29) 30),(R (R Z2562 u58 58) u178 178),Z3900⟩,⟨(R (R Z571 u28 28) u140 140),Z1848,(R Z2776 u22 22),(R Z4009 u22 22)⟩,⟨Z799,Z2058,(R (R u122 (R (R Z2998 u90 90) u106 106) 122) u124 124),Z4148⟩,⟨(R (R Z1123 u82 82) u94 94),(R u101 Z2317 101),Z3424,(R (R Z1123 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1171 71),Z2394,Z3551⟩,⟨(R u71 Z364 71),Z1637,Z2651,Z3948⟩,⟨(R (R Z651 u69 69) u93 93),(R u101 (R Z1904 u69 69) 101),Z2810,(R Z4067 u32 32)⟩,⟨(R (R u18 Z887 18) u22 22),(R Z2193 u171 171),Z3231,(R (R u18 Z887 18) u22 22)⟩⟩,⟨⟨Z158,Z1220,Z2433,Z3689⟩,⟨Z477,Z1725,Z2677,(R Z3970 u14 14)⟩,⟨(R u7 Z723 7),Z1957,Z2850,Z4102⟩,⟨Z950,(R u60 Z2229 60),Z3299,Z950⟩⟩,⟨⟨Z191,(R Z1388 u89 89),Z2487,Z3816⟩,⟨Z523,Z1799,(R u37 Z2710 37),Z3992⟩,⟨(R (R Z779 u14 14) u32 32),Z2030,Z2908,Z4125⟩,⟨(R Z1019 u82 82),Z2256,Z3327,(R Z1019 u82 82)⟩⟩,⟨⟨(R u71 Z330 71),(R u29 Z1565 29),Z2613,Z3914⟩,⟨Z577,Z1859,Z2784,(R Z4013 u22 22)⟩,⟨Z803,(R u57 (R u42 Z2067 42) 57),(R u60 (R u57 Z3003 57) 60),Z4153⟩,⟨(R (R Z1127 u82 82) u94 94),(R u42 Z2340 42),Z3443,(R (R Z1127 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z1182,Z2409,Z3635⟩,⟨(R u71 Z368 71),Z1651,(R u60 Z2655 60),Z3953⟩,⟨Z696,(R u37 Z1908 37),Z2817,(R Z4072 u32 32)⟩,⟨Z922,Z2214,(R (R Z3235 u64 64) u191 191),Z922⟩⟩,⟨⟨(R Z162 u3 3),Z1224,Z2439,Z3746⟩,⟨Z494,(R u42 Z1730 42),Z2685,(R Z3975 u14 14)⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1974 7) 37),Z2858,Z4109⟩,⟨Z964,(R u60 Z2233 60),Z3306,Z964⟩⟩,⟨⟨Z290,(R Z1392 u123 123),(R u57 Z2499 57),Z3823⟩,⟨Z531,Z1818,(R Z2722 u181 181),(R Z3997 u62 62)⟩,⟨Z788,Z2048,(R u57 Z2919 57),Z4131⟩,⟨Z1023,(R (R Z2272 u106 106) u124 124),Z3359,Z1023⟩⟩,⟨⟨Z334,Z1571,(R Z2619 u179 179),Z3926⟩,⟨Z593,Z1866,Z2792,Z4037⟩,⟨Z811,(R u57 Z2080 57),(R u57 Z3013 57),Z4158⟩,⟨(R u7 Z1135 7),Z2365,Z3472,(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u7 Z1148 7),(R Z2376 u106 106),Z3505⟩,⟨(R u7 Z341 7),Z1588,(R (R Z2644 u113 113) u123 123),Z3938⟩,⟨Z598,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2797,Z4043⟩,⟨(R u26 (R u18 Z866 18) 26),(R (R (R u42 (R Z2142 u10 10) 42) u58 58) u170 170),(R u57 (R u29 Z3118 29) 57),(R Z4167 u62 62)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1209,Z2418,Z3651⟩,⟨(R u1 Z402 1),Z1657,(R u60 Z2662 60),Z3959⟩,⟨(R Z704 u94 94),(R u101 Z1933 101),Z2833,(R Z4078 u32 32)⟩,⟨Z935,(R Z2221 u123 123),(R (R Z3260 u123 123) u125 125),Z935⟩⟩,⟨⟨Z183,Z1341,(R (R Z2460 u64 64) u176 176),Z3756⟩,⟨Z503,Z1754,(R Z2695 u124 124),Z3982⟩,⟨(R u71 Z748 71),Z2011,(R (R Z2881 u64 64) u184 184),Z4117⟩,⟨(R u18 Z982 18),(R u42 Z2238 42),Z3318,(R u18 Z982 18)⟩⟩,⟨⟨(R u7 Z314 7),Z1437,(R u18 Z2548 18),Z3868⟩,⟨Z551,(R Z1842 u164 164),Z2753,(R Z4005 u22 22)⟩,⟨Z796,Z2055,(R u57 Z2926 57),(R Z4145 u62 62)⟩,⟨Z1056,(R u37 Z2291 37),Z3386,Z1056⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1165 71),Z2388,Z3524⟩,⟨(R Z360 u136 136),(R Z1600 u93 93),Z2648,Z3943⟩,⟨Z629,(R u101 Z1895 101),Z2806,(R Z4048 u62 62)⟩,⟨(R u26 (R u18 Z879 18) 26),Z2183,(R u122 Z3201 122),(R u26 (R u18 Z879 18) 26)⟩⟩,⟨⟨Z141,Z1215,Z2427,Z3666⟩,⟨(R u65 Z424 65),Z1712,(R u60 Z2667 60),(R (R Z3965 u14 14) u32 32)⟩,⟨(R u7 Z714 7),(R u101 Z1939 101),Z2841,Z4094⟩,⟨Z945,(R u42 Z2225 42),Z3293,Z945⟩⟩,⟨⟨Z187,(R (R (R Z1365 u25 25) u28 28) u155 155),Z2484,Z3771⟩,⟨(R Z515 u3 3),(R (R Z1787 u3 3) u33 33),(R u37 Z2703 37),Z3988⟩,⟨Z758,Z2026,Z2895,Z4122⟩,⟨Z1016,(R u60 Z2242 60),Z3323,Z1016⟩⟩,⟨⟨(R u71 Z321 71),(R (R u29 (R Z1473 u25 25) 29) u157 157),(R (R Z2590 u82 82) u113 113),(R Z3902 u22 22)⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1849,(R (R Z2778 u22 22) u62 62),(R Z4010 u22 22)⟩,⟨Z800,Z2059,(R u60 (R u57 Z3000 57) 60),Z4149⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z2325 u105 105) u125 125),Z3425,(R (R Z1124 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1172 71),Z2401,Z3613⟩,⟨(R u71 Z365 71),Z1638,(R u60 Z2652 60),Z3949⟩,⟨Z680,Z1905,Z2811,(R Z4068 u32 32)⟩,⟨Z917,(R Z2194 u171 171),(R (R Z3232 u64 64) u191 191),Z917⟩⟩,⟨⟨Z159,Z1221,Z2434,Z3696⟩,⟨(R (R Z490 u90 90) u106 106),(R u42 Z1726 42),Z2679,(R Z3972 u14 14)⟩,⟨(R u7 Z725 7),(R u37 (R u7 Z1962 7) 37),Z2855,Z4103⟩,⟨Z952,Z2230,Z3300,Z952⟩⟩,⟨⟨Z247,(R (R Z1389 u89 89) u123 123),(R u57 Z2490 57),Z3817⟩,⟨Z525,Z1813,(R u37 Z2712 37),Z3993⟩,⟨(R (R Z782 u14 14) u32 32),Z2031,Z2909,(R Z4128 u62 62)⟩,⟨(R Z1020 u82 82),Z2258,Z3328,(R Z1020 u82 82)⟩⟩,⟨⟨(R u71 Z331 71),(R u29 Z1566 29),(R Z2615 u179 179),Z3919⟩,⟨Z579,Z1861,Z2786,(R (R Z4015 u22 22) u62 62)⟩,⟨Z804,(R u57 (R u42 Z2070 42) 57),(R u57 Z3010 57),Z4154⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z2353 u14 14) u62 62),Z3445,(R (R Z1128 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1189,Z2411,Z3644⟩,⟨(R u71 Z369 71),(R Z1653 u94 94),(R u60 Z2656 60),Z3954⟩,⟨(R Z699 u94 94),(R u37 Z1910 37),Z2821,(R Z4073 u32 32)⟩,⟨Z924,(R (R Z2217 u105 105) u123 123),(R (R Z3236 u64 64) u191 191),Z924⟩⟩,⟨⟨(R Z163 u3 3),Z1225,Z2444,Z3752⟩,⟨Z496,(R u42 Z1732 42),Z2686,(R Z3976 u14 14)⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z1988 71) 101),Z2859,Z4110⟩,⟨Z969,(R u42 Z2234 42),Z3310,Z969⟩⟩,⟨⟨Z293,(R (R Z1393 u89 89) u123 123),(R u57 Z2503 57),Z3824⟩,⟨Z535,Z1822,(R u101 Z2729 101),Z3998⟩,⟨Z790,Z2049,(R u57 Z2920 57),Z4140⟩,⟨(R u29 Z1038 29),(R (R Z2273 u106 106) u124 124),Z3380,(R u29 Z1038 29)⟩⟩,⟨⟨(R u7 Z336 7),Z1572,Z2639,Z3928⟩,⟨Z594,Z1867,Z2793,Z4038⟩,⟨(R u18 (R u1 Z814 1) 18),(R u42 Z2122 42),(R u57 Z3014 57),(R Z4160 u62 62)⟩,⟨(R u7 Z1137 7),Z2369,Z3475,(R u7 Z1137 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2451689 ok2451689)
