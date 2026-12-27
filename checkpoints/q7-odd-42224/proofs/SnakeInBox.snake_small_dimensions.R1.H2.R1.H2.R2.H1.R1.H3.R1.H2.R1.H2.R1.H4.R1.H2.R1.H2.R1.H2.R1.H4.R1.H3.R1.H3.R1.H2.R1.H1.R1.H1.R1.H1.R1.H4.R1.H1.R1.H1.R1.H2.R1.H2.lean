import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2465584 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139650460008506) (lf 286725) (lf 286725)) (lf 59376849494058) (lf 50583441154130) (lf 2007267)) (node (lf 7674638256168252833928) (lf 531458844581576742) (lf 105180088500219139439820828) (lf 69826438225983)) (node (lf 2214846487) (lf 140200686117051) (lf 6913024035) (lf 3318163)) (node (lf 15369347235) (lf 468422745127419912) (lf 68726792478821) (lf 105563585773596))) (node (node (node (lf 319495) (lf 15301640259) (lf 319495) (lf 319495)) (lf 12819243183) (lf 531476438982377494) (lf 8523800679)) (node (lf 14228357266) (lf 12953526455) (lf 139103053717661) (lf 3187075)) (node (lf 8191210140627843104918) (lf 35738356162593) (lf 130307766132963) (lf 11274616839)) (node (lf 88859811120685952352403462) (lf 6241787981) (lf 139104396091597) (lf 11274838056))) (node (node (node (lf 92368641532038) (lf 15435874383) (lf 92368641532038) (lf 92368641532038)) (lf 11215841098488869093392) (lf 15101272217) (lf 2056315)) (node (lf 1253401) (lf 9224227823600260169882) (lf 140202833862875) (lf 3293455)) (node (lf 87046201075363972919820304) (lf 811075) (lf 1071984270166999238) (lf 15033491552)) (node (lf 57177356419080) (lf 778319) (lf 140203907735783) (lf 13892943916))) (node (node (node (lf 1433735) (lf 16107962464) (lf 1433735) (lf 1433735)) (lf 1466419) (lf 9224371956933029675162) (lf 17114816699)) (node (lf 7969822190145161576584) (lf 35738356244527) (lf 123710025179345) (lf 3309873)) (node (lf 8265006124671624773784) (lf 125358017388738) (lf 16175145189) (lf 105563317338136)) (node (lf 1400875) (lf 1008921229322190992) (lf 1085498367919587504) (lf 125356540198966)))) (node (node (node (node (lf 1204359) (lf 13893107776) (lf 1204359) (lf 1204359)) (lf 11611234445) (lf 119311307530437) (lf 2056403)) (node (lf 369322658980085779) (lf 101717107957927) (lf 123709890977949) (lf 572024230268092478)) (node (lf 4228112411) (lf 140200686117039) (lf 15369789603) (lf 3309933)) (node (lf 15302230178) (lf 1695949) (lf 68726792429613) (lf 13892812828))) (node (node (node (lf 1368199) (lf 1966147) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 729173) (lf 7986798647)) (node (lf 30238247673875) (lf 106115288604825) (lf 9298154428528259072156) (lf 3285391)) (node (lf 53328528793625) (lf 35738289045536) (lf 1892455) (lf 12214255623)) (node (lf 127005338443943) (lf 5167947789) (lf 139104127590573) (lf 116559507521576))) (node (node (node (lf 42334217805837) (lf 16912449615) (lf 42334217805837) (lf 42334217805837)) (lf 132503030849705) (lf 6241869907) (lf 8389615675)) (node (lf 48380189523976) (lf 12550774941) (lf 1008928926708908190) (lf 3277079)) (node (lf 123705863954585) (lf 1859779) (lf 1071983720075411622) (lf 15436144742)) (node (lf 12416524455) (lf 1827023) (lf 140203773485231) (lf 126455380754476))) (node (node (node (lf 927837191354318982) (lf 16107995236) (lf 927837191354318982) (lf 927837191354318982)) (lf 417811) (lf 53332555816989) (lf 68727732019293)) (node (lf 10404368998033204142098) (lf 35738356211743) (lf 123709622460577) (lf 3195211)) (node (lf 6644097059) (lf 113263053914246) (lf 1080992019110461608) (lf 13892780056)) (node (lf 10994736874783114616866) (lf 6107603027) (lf 1007735) (lf 139650191573046)))) (node (node (node (node (lf 1597603) (lf 126456722931776) (lf 1597603) (lf 1597603)) (lf 4228259887) (lf 14564368581) (lf 1728691)) (node (lf 10403111059) (lf 7010591510958326464662) (lf 123709890928845) (lf 140204578824383)) (node (lf 10805829783) (lf 140200551866543) (lf 8634112179769926238370) (lf 3342703)) (node (lf 56627600613411) (lf 1794255) (lf 132507057873125) (lf 126454307012636))) (node (node (node (lf 1677795333) (lf 17046683715) (lf 1677795333) (lf 1677795333)) (lf 1450033) (lf 729113) (lf 16443449529)) (node (lf 3691192343) (lf 864792845495894168) (lf 69825498701915) (lf 3178765)) (node (lf 53328528777241) (lf 12953575585) (lf 65427854647335) (lf 12885426183)) (node (lf 6715398561535624495238) (lf 14832771277) (lf 9298240007367613317292) (lf 16107503656))) (node (node (node (lf 112710479126669) (lf 123159530176596) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 14967087323) (lf 8255266875)) (node (lf 10268893321) (lf 16980123821) (lf 53332690051105) (lf 3178785)) (node (lf 106113677893777) (lf 6778691653) (lf 7047274537) (lf 16912539772)) (node (lf 128104984289447) (lf 53331750395921) (lf 9372022478413690945710) (lf 102266795671606))) (node (node (node (lf 3288473609) (lf 138553901154406) (lf 3288473609) (lf 3288473609)) (lf 12550856883) (lf 53332555767885) (lf 68727664902236)) (node (lf 1286173) (lf 34638576148527) (lf 1013431976714698912) (lf 3342667)) (node (lf 1466531) (lf 7047012361) (lf 7315742763) (lf 126454038577176)) (node (lf 129205167038635) (lf 14698586323) (lf 1007715) (lf 12482895930)))) (node (node (node (node (lf 37384200716293) (lf 14227767363) (lf 37384200716293) (lf 37384200716293)) (lf 7449468971) (lf 5570617367) (lf 2007253)) (node (lf 14295474323) (lf 855785096552431766) (lf 123709890863261) (lf 140204511707326)) (node (lf 14966579355) (lf 7084410014100092207262) (lf 59380608049250) (lf 10200743943)) (node (lf 56628540137507) (lf 1925339) (lf 139104127639725) (lf 94569274638376))) (node (node (node (lf 2751602697) (lf 15033172047) (lf 2751602697) (lf 2751602697)) (lf 35737416605737) (lf 6510288921) (lf 16376332472)) (node (lf 84022336846697872777953286) (lf 549473243359494170) (lf 8523604059) (lf 3162383)) (node (lf 53328528744465) (lf 869299194036617376) (lf 4353927054535982366758) (lf 1695879)) (node (lf 26940786663433) (lf 15906611405) (lf 13503516619794991923246) (lf 102266124582956))) (node (node (node (lf 1302673) (lf 138552693194836) (lf 1302673) (lf 1302673)) (lf 132504104607913) (lf 16846151899) (lf 16980599003)) (node (lf 12416458905) (lf 138551351525532) (lf 436900846807679008) (lf 3309863)) (node (lf 123705863905425) (lf 46734412128261) (lf 128108608659625) (lf 92369177608216)) (node (lf 12416524425) (lf 123709085556881) (lf 132507192074417) (lf 12214460470))) (node (node (node (lf 14026940553) (lf 139654889193596) (lf 14026940553) (lf 14026940553)) (lf 12550824083) (lf 68725987057693) (lf 16980484317)) (node (lf 50579682598924) (lf 69823216672815) (lf 6913040483) (lf 3277149)) (node (lf 12013887651) (lf 468422745127436356) (lf 16846282987) (lf 92369446043676)) (node (lf 26941055131661) (lf 1744981) (lf 811059) (lf 125356808634426))))) (node (node (node (node (node (lf 548869) (lf 12885450816) (lf 548869) (lf 548869)) (lf 59376648142860) (lf 48384216547396) (lf 2007251)) (node (lf 1204243) (lf 531458844581576726) (lf 105181121531399715726917660) (lf 572024230805094494)) (node (lf 4228128799) (lf 106115691372719) (lf 106993846205060452603936802) (lf 3342687)) (node (lf 15369347241) (lf 630851) (lf 59930565189677) (lf 10469531676))) (node (node (node (lf 581639) (lf 15302418532) (lf 581639) (lf 581639)) (lf 16040468655) (lf 531476438579724310) (lf 1040503)) (node (lf 14228357272) (lf 101717107875993) (lf 139103053652125) (lf 3195139)) (node (lf 1318945) (lf 35738289045536) (lf 130307766132933) (lf 11275395112)) (node (lf 100616656707747) (lf 7315529805) (lf 139104396091565) (lf 13087604776))) (node (node (node (lf 92369178402950) (lf 15436734566) (lf 92369178402950) (lf 92369178402950)) (lf 11215908654132681342992) (lf 123159866671256) (lf 8523849851)) (node (lf 18143619768329) (lf 12953542829) (lf 123710025195679) (lf 3326223)) (node (lf 106113677910173) (lf 1614019) (lf 1071984270166999206) (lf 15301640199)) (node (lf 468400752277372936) (lf 909391) (lf 132507192058031) (lf 116559775957036))) (node (node (node (lf 1433759) (lf 138553498501216) (lf 1433759) (lf 1433759)) (lf 450611) (lf 1810525) (lf 16846250171)) (node (lf 32437539397651) (lf 35738356244511) (lf 123710025179297) (lf 3277119)) (node (lf 8265006124671490523280) (lf 125358554259650) (lf 132506789388457) (lf 10201096216)) (node (lf 32438747504683) (lf 1080978823360118928) (lf 1085498367919390896) (lf 126456051843126)))) (node (node (node (node (lf 1335431) (lf 116561118134336) (lf 1335431) (lf 1335431)) (lf 1450157) (lf 14564368595) (lf 2056371)) (node (lf 1237139) (lf 105015777091751) (lf 139103053766869) (lf 572022031244836926)) (node (lf 4228112407) (lf 140200686117023) (lf 15772475619) (lf 3211631)) (node (lf 15302230184) (lf 1679555) (lf 59930162339885) (lf 116558702215196))) (node (node (node (lf 1630343) (lf 1966275) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 5973385241) (lf 974903)) (node (lf 1677910035) (lf 12953526441) (lf 9298167940976408625308) (lf 3293443)) (node (lf 53330676293663) (lf 4362469408) (lf 57731273252903) (lf 12214919222)) (node (lf 127005875314855) (lf 7315628109) (lf 139104127393965) (lf 123156577386536))) (node (node (node (lf 9887797112474236461060) (lf 16913129596) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 132504104607919) (lf 6241869851) (lf 8523833451)) (node (lf 396334361072549896) (lf 16980074669) (lf 1144037465621381278) (lf 3195163)) (node (lf 123708011454623) (lf 1613893) (lf 1908841) (lf 1966087)) (node (lf 11342766217) (lf 1958095) (lf 140203773452463) (lf 16107536428))) (node (node (node (lf 1187857) (lf 138553766936676) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 68725718605909) (lf 68727664902236)) (node (lf 10404369013426501148690) (lf 69823350956087) (lf 1013431976714764496) (lf 3244363)) (node (lf 6644129827) (lf 4765294601) (lf 1925227) (lf 116558433779736)) (node (lf 10994736881380318601250) (lf 5704933395) (lf 974947) (lf 105565599039546)))) (node (node (node (node (lf 106663500726406) (lf 16107700288) (lf 106663500726406) (lf 106663500726406)) (lf 7449485359) (lf 14832804037) (lf 1126034062429536434)) (node (lf 14161240211) (lf 855785096552530086) (lf 139103322218709) (lf 140204578693311)) (node (lf 12819112095) (lf 140200551866527) (lf 1876069) (lf 3252619)) (node (lf 30239724216359) (lf 1925327) (lf 139104396091627) (lf 16107405340))) (node (node (node (lf 2751537157) (lf 17047249022) (lf 2751537157) (lf 2751537157)) (lf 26941189365801) (lf 6510288981) (lf 15638143161)) (node (lf 2080563219) (lf 1531963) (lf 8523620447) (lf 3195149)) (node (lf 35736342732817) (lf 106115691389105) (lf 4353927054535982596166) (lf 12886007872)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 1957999) (lf 138549740404776))) (node (node (node (lf 112711552966797) (lf 125358553464916) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607917) (lf 14832853203) (lf 8255135803)) (node (lf 14563877015) (lf 16980123805) (lf 436900847076180048) (lf 3211559)) (node (lf 123705863938193) (lf 5704818693) (lf 7047258153) (lf 17046683655)) (node (lf 101716168335497) (lf 6510223377) (lf 132507192107241) (lf 105565330604086))) (node (node (node (lf 3288604689) (lf 139653412798566) (lf 3288604689) (lf 3288604689)) (lf 12282388643) (lf 68725987057749) (lf 8389492828)) (node (lf 51129505521677) (lf 34638576148511) (lf 1013431976446263456) (lf 3178833)) (node (lf 1859747) (lf 5436383241) (lf 7449960491) (lf 16107372568)) (node (lf 837765199746654370) (lf 14295916691) (lf 1007699) (lf 13893058618)))) (node (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 531476438982475846) (lf 16980549861)) (node (lf 14295474329) (lf 855784546461073558) (lf 139103322218653) (lf 140204511576254)) (node (lf 12819095703) (lf 9371810785588751483038) (lf 57181383442500) (lf 10201653272)) (node (lf 56628540203047) (lf 1053962173398220994) (lf 139104396091621) (lf 100066832859176))) (node (node (node (lf 2751668233) (lf 15034081376) (lf 2751668233) (lf 2751668233)) (lf 26941055115281) (lf 15101272277) (lf 134155989614776)) (node (lf 100615582834835) (lf 549471593488007194) (lf 6376087583) (lf 3211535)) (node (lf 53330676293657) (lf 565315) (lf 4353927053985891008550) (lf 14227767303)) (node (lf 57727112241161) (lf 8707854109071898083468) (lf 13503584176538449985582) (lf 105564659515436))) (node (node (node (lf 1433745) (lf 139652204838996) (lf 1433745) (lf 1433745)) (lf 132503030800529) (lf 14967070875) (lf 16980598971)) (node (lf 14563877001) (lf 138551351410844) (lf 436899747296051232) (lf 3195179)) (node (lf 123708011454617) (lf 55531042021381) (lf 16175145191) (lf 94568200896536)) (node (lf 15637881001) (lf 132505178579089) (lf 132507057856721) (lf 13893025846))) (node (node (lf 11879587985) (lf 837769598262853778) (lf 68725718556749) (lf 1139548161054703836)) (node (lf 1319069) (lf 69823216672799) (lf 7181475939) (lf 3342685)) (node (lf 15235113123) (lf 396360752371892232) (lf 16040943787) (lf 94568469331996)) (node (lf 59926672416811) (lf 48933972369477) (lf 679987) (lf 126456320278586))))) (node (node (node (node (node (lf 548899) (lf 13087801408) (lf 548899) (lf 548899)) (lf 59376849494028) (lf 50583239802948) (lf 2007219)) (node (lf 1812127763) (lf 531454995955236886) (lf 123709890978005) (lf 572024230805094462)) (node (lf 6375612447) (lf 106115691372703) (lf 15504023779) (lf 3228003)) (node (lf 11544101026) (lf 876611) (lf 68726792478765) (lf 13087506460))) (node (node (node (lf 1122439) (lf 15435874371) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 1777753) (lf 8523800631)) (node (lf 1237015) (lf 12416639145) (lf 8265136760400524181660) (lf 3227907)) (node (lf 18144022470681) (lf 4362584112) (lf 15638241477) (lf 11543085063)) (node (lf 127004935774371) (lf 6241755205) (lf 132507057627309) (lf 11274936360))) (node (node (node (lf 24740957921293) (lf 1966159) (lf 24740957921293) (lf 24740957921293)) (lf 132503030849709) (lf 1794139) (lf 8389615723)) (node (lf 17593863946248) (lf 12953542813) (lf 140202833862815) (lf 3211543)) (node (lf 123705863954589) (lf 1630403) (lf 1044962122311188646) (lf 15301927012)) (node (lf 57177826205704) (lf 1712335) (lf 140203907735727) (lf 123156845821996))) (node (node (node (lf 1695903) (lf 139653010145376) (lf 1695903) (lf 1695903)) (lf 483379) (lf 53332555817045) (lf 16846119099)) (node (lf 50029725442067) (lf 69823350956091) (lf 123710025113761) (lf 3350935)) (node (lf 1335331) (lf 1630279) (lf 15638241449) (lf 13087473688)) (node (lf 32438613270563) (lf 1728595) (lf 1085498367650955440) (lf 16107618358)))) (node (node (node (node (lf 1335443) (lf 123158187999296) (lf 1335443) (lf 1335443)) (lf 1941677) (lf 121510599237829) (lf 1859795)) (node (lf 1466515) (lf 101717107859607) (lf 121510733455517) (lf 4686022498755334094910)) (node (lf 6375596055) (lf 105015911309487) (lf 15504007331) (lf 3285391)) (node (lf 1368103) (lf 1794253) (lf 68726792233005) (lf 123155772080156))) (node (node (node (lf 1122313) (lf 16912449603) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 794713) (lf 16443580633)) (node (lf 30238650343447) (lf 12953526425) (lf 1826911) (lf 3326211)) (node (lf 18143888220177) (lf 12953575609) (lf 61029808365607) (lf 12482723847)) (node (lf 127005875298467) (lf 7315496973) (lf 9298240007368016167084) (lf 125355600674856))) (node (node (node (lf 9887797121270329483268) (lf 17046683727) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751766697) (lf 8255168603) (lf 8523833435)) (node (lf 48380659310600) (lf 16980074653) (lf 1144036915530023070) (lf 3277083)) (node (lf 106113677893785) (lf 5704884293) (lf 7047274597) (lf 1966215)) (node (lf 15637749927) (lf 1712209) (lf 8855513644349823500462) (lf 138550008840236))) (node (node (node (lf 3288473613) (lf 139653278580836) (lf 3288473613) (lf 3288473613)) (lf 3691405331) (lf 51133398294557) (lf 8389607532)) (node (lf 120409073885339) (lf 69823350956079) (lf 8302034753247350751392) (lf 3260747)) (node (lf 441380254091886627) (lf 5436399625) (lf 7449976939) (lf 123155503644696)) (node (lf 129204361732267) (lf 745555) (lf 974931) (lf 12482797626)))) (node (node (node (node (lf 872488965) (lf 138551351017536) (lf 872488965) (lf 872488965)) (lf 3154468903) (lf 9003002018649834406084) (lf 2072821)) (node (lf 10537345171) (lf 855785096552530070) (lf 123709890928797) (lf 140203773386943)) (node (lf 14966595743) (lf 140200551833775) (lf 59930162520133) (lf 3187075)) (node (lf 56628003282983) (lf 1794243) (lf 132507057873069) (lf 138548935098396))) (node (node (node (lf 22541666230281) (lf 14227767375) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622125) (lf 53332287332377) (lf 16376463576)) (node (lf 3691175955) (lf 67624193450027) (lf 6510338079) (lf 3244301)) (node (lf 53330676293661) (lf 12953526449) (lf 4353927054535982596134) (lf 1597575)) (node (lf 8486322024707295297670) (lf 14832738501) (lf 69826438324327) (lf 139649252048936))) (node (node (node (lf 9961593105864873607174) (lf 126458065109076) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833297) (lf 16846135515) (lf 17114833147)) (node (lf 119307817394327) (lf 16979959965) (lf 436900847076180000) (lf 3227943)) (node (lf 123708011454621) (lf 6778560517) (lf 132506789404901) (lf 17046757502)) (node (lf 12416589993) (lf 12396644407632502292496) (lf 132507192107217) (lf 12214362166))) (node (node (node (lf 5436088337) (lf 16913399932) (lf 5436088337) (lf 5436088337)) (lf 12282388627) (lf 53332555767837) (lf 16980599021)) (node (lf 17594132414476) (lf 69823216705591) (lf 1013430876934635680) (lf 3195229)) (node (lf 11476983971) (lf 7046995977) (lf 7181459499) (lf 138548666662936)) (node (lf 1053937981860438178) (lf 14698569875) (lf 1007667) (lf 116560715481146)))) (node (node (node (node (lf 73735) (lf 15033172035) (lf 73735) (lf 73735)) (lf 7449468967) (lf 531476438982475798) (lf 16980549845)) (node (lf 10470228114) (lf 106115288719529) (lf 139103053717709) (lf 140203706269886)) (node (lf 14966579351) (lf 9371806279240076607646) (lf 59380406698052) (lf 10469212167)) (node (lf 88858040197222780681601030) (lf 1679437) (lf 132507057823949) (lf 102265856147496))) (node (node (node (lf 92919001391241) (lf 15301640271) (lf 92919001391241) (lf 92919001391241)) (lf 35737416605713) (lf 123709622493337) (lf 15571026104)) (node (lf 100615985504407) (lf 4501284809600976371738) (lf 8523603999) (lf 3244303)) (node (lf 53330676293649) (lf 581699) (lf 131407277777063) (lf 14228185172)) (node (lf 26391030841352) (lf 663631) (lf 132507192090855) (lf 11543273516))) (node (node (node (lf 1695889) (lf 125359358771296) (lf 1695889) (lf 1695889)) (lf 132504104607889) (lf 14698569883) (lf 17114816747)) (node (lf 14564139161) (lf 1564735) (lf 123710025212121) (lf 3244331)) (node (lf 123708011454609) (lf 125908377247941) (lf 132506789404841) (lf 100065759117336)) (node (lf 15637749897) (lf 132506252353681) (lf 132506789224625) (lf 116560447045686))) (node (node (lf 14027071633) (lf 1499191) (lf 68725718556701) (lf 2089087)) (node (lf 1302559) (lf 96114251522628260181950494) (lf 6778806307) (lf 3211615)) (node (lf 11611218083) (lf 468422744456331272) (lf 9224444023324234498218) (lf 100066027552796)) (node (lf 59926672416781) (lf 51132995625029) (lf 549504032302579762) (lf 16107651130))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885549120) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686315) (lf 50583441154116) (lf 2056419)) (node (lf 5570256915) (lf 105015777091763) (lf 139103322218715) (lf 572024230804963390)) (node (lf 2080595991) (lf 140200686117047) (lf 15772459235) (lf 3342691)) (node (lf 15302197410) (lf 12175328519692063703106) (lf 68726792429645) (lf 10469629980))) (node (node (node (lf 1237127) (lf 15436636262) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 6510288981) (lf 974951)) (node (lf 17044108140563) (lf 12416639129) (lf 9298167940976811344028) (lf 3252619)) (node (lf 35736342749209) (lf 4362584096) (lf 9003074085041039229124) (lf 11543830572)) (node (lf 100617059377319) (lf 7315497029) (lf 139104127590605) (lf 13892911144))) (node (node (node (lf 24740957888517) (lf 1966287) (lf 24740957888517) (lf 24740957888517)) (lf 106114751783081) (lf 6376104027) (lf 8389615707)) (node (lf 48380659310614) (lf 16980123835) (lf 140202699612319) (lf 3227927)) (node (lf 106113677910169) (lf 1728707) (lf 1071984270166769830) (lf 15435874311)) (node (lf 11879653543) (lf 1695943) (lf 140203773485287) (lf 125355869110316))) (node (node (node (lf 1695919) (lf 126459138850916) (lf 1695919) (lf 1695919)) (lf 417827) (lf 68725987057755) (lf 2072701)) (node (lf 50031738724379) (lf 35738356211759) (lf 123709890961617) (lf 3162443)) (node (lf 2886000675) (lf 843847) (lf 16175145129) (lf 10201194520)) (node (lf 58827831877675) (lf 696403) (lf 1085497268139327664) (lf 138550679928886)))) (node (node (node (node (lf 1597587) (lf 125357211287616) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 14832836821) (lf 1859763)) (node (lf 1728659) (lf 105015642742935) (lf 139103053766813) (lf 140204578824415)) (node (lf 6375858207) (lf 140200551866551) (lf 15772442787) (lf 3309935)) (node (lf 30239321546787) (lf 1925325) (lf 13429720636300764741676) (lf 125354795368476))) (node (node (node (lf 22541666164741) (lf 16913031292) (lf 22541666164741) (lf 22541666164741)) (lf 16040583343) (lf 6510288921) (lf 16443580601)) (node (lf 2080579607) (lf 12416524441) (lf 6510338139) (lf 3350935)) (node (lf 35736342732825) (lf 12953575601) (lf 61029808136231) (lf 12483354682)) (node (lf 127005875364007) (lf 14027432133) (lf 9298226494919463764140) (lf 126455112319016))) (node (node (node (lf 95118293082253) (lf 17047347326) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833321) (lf 4501428942933745877018) (lf 8523833403)) (node (lf 10805780631) (lf 12953428125) (lf 1843297) (lf 3326235)) (node (lf 123705863938201) (lf 6778626117) (lf 57731273498665) (lf 16912449543)) (node (lf 101716705222823) (lf 6510223437) (lf 9372026984762365821102) (lf 139649520484396))) (node (node (node (lf 2214731785) (lf 16108011622) (lf 2214731785) (lf 2214731785)) (lf 3959840803) (lf 68725718605853) (lf 8389607516)) (node (lf 981871590655615122) (lf 69823350956063) (lf 1013431976714764448) (lf 3293515)) (node (lf 1368227) (lf 5973270537) (lf 7315742819) (lf 125354526933016)) (node (lf 129204227498147) (lf 679955) (lf 974899) (lf 13087752250)))) (node (node (node (node (lf 4630618117) (lf 139650862661696) (lf 4630618117) (lf 4630618117)) (lf 4228243499) (lf 6376022039) (lf 2007269)) (node (lf 14295441555) (lf 828762948696850582) (lf 139103322218701) (lf 140204511707358)) (node (lf 10671579287) (lf 140200551833759) (lf 486445941139456068) (lf 3219847)) (node (lf 56628540153895) (lf 1925315) (lf 139104127639781) (lf 139648446742556))) (node (node (node (lf 1677860873) (lf 14228774996) (lf 1677860873) (lf 1677860873)) (lf 35737416622121) (lf 5973385241) (lf 16376463544)) (node (lf 3691241495) (lf 549473243359494186) (lf 69825498701855) (lf 3326221)) (node (lf 35736342700049) (lf 12953526433) (lf 4353900032388126785574) (lf 1105999)) (node (lf 1384489) (lf 15906480325) (lf 69826438291503) (lf 100067101294636))) (node (node (node (lf 1187975) (lf 16107864148) (lf 1187975) (lf 1187975)) (lf 106114751733905) (lf 14967070931) (lf 16980599019)) (node (lf 119307280507017) (lf 105565599924380) (lf 436900847076114464) (lf 3260711)) (node (lf 106113677861009) (lf 55531042086981) (lf 15638257893) (lf 85772107743256)) (node (lf 15637815465) (lf 132506252353741) (lf 132507192074449) (lf 13087719478))) (node (node (node (lf 10805715081) (lf 17047617662) (lf 10805715081) (lf 10805715081)) (lf 12550824099) (lf 68725987057741) (lf 16980549869)) (node (lf 50579682598938) (lf 69823216705583) (lf 1859683) (lf 3244381)) (node (lf 15235080355) (lf 7047094281) (lf 16040960235) (lf 139648178307096)) (node (lf 1417261) (lf 981901281160872082) (lf 811091) (lf 123157785346106)))) (node (node (node (node (lf 188423) (lf 15033983072) (lf 188423) (lf 188423)) (lf 7449600047) (lf 531473140044840982) (lf 16443547861)) (node (lf 14228324498) (lf 106115288719513) (lf 121510330736797) (lf 1148555359906676926)) (node (lf 14966841503) (lf 1581121) (lf 59380608049220) (lf 10470088732)) (node (lf 88859811120685952419553286) (lf 5436448837) (lf 132507057823917) (lf 105564391079976))) (node (node (node (lf 83572548509830) (lf 15302516836) (lf 83572548509830) (lf 83572548509830)) (lf 35737416572945) (lf 14564368537) (lf 134155989614776)) (node (lf 711652314142883974) (lf 12819325099) (lf 105785658228184424664121374) (lf 3260687)) (node (lf 87046200935750735069642768) (lf 680003) (lf 131407143526567) (lf 15033171975)) (node (lf 57177826205734) (lf 647239) (lf 140203907735787) (lf 13087637548))) (node (node (node (lf 1302663) (lf 126458870415456) (lf 1302663) (lf 1302663)) (lf 7084346957107568115856) (lf 16846119067) (lf 17114816731)) (node (lf 119307817394313) (lf 35738356244535) (lf 123710025212113) (lf 3178801)) (node (lf 8264866511433774596240) (lf 116561924366530) (lf 15638257833) (lf 102264782405656)) (node (lf 8560118009301034123400) (lf 1080987069898670284) (lf 1085498367919587536) (lf 123157516910646))) (node (node (lf 14027202705) (lf 65424633159703) (lf 68725718491165) (lf 69827243663423)) (node (lf 2214846491) (lf 106115691405495) (lf 7181492323) (lf 3244383)) (node (lf 15369314467) (lf 468422745127436296) (lf 1941613) (lf 102265050841116)) (node (lf 26391299309580) (lf 414379549934633028) (lf 2056437) (lf 138550948364346))))))
set_option maxRecDepth 524288 in
private def p2465584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1a4fcc2dd050127de05880c893eb029420f49f38b8215024f8c50d0c2527be2d0867a91d70a7447549ed8c561fa24f5c35111e527a62b3863c93cf19244f2c4790cdd1bc6378838693c70f9c4ea49e1886a03324efc18d053518fe155863e83a70a540e9829a93bb0f4c1bf49db85ba0a6a4ecc3e70852268a4ebc4ff0a0222524eac4730801274e05680a90d4d27460c68296939f0d444d249cd8bfe22824e5c1a31195271e1b38536933310ec31c491f8872260a44fc6551066213c4b9885b0bfe26644328657113e247c32c8609138e10544d983af09d6045426649c78caa266443289730876216a4ccc65513321ed44e389b18ace21da35dc6bb00a9266632a89990eee26c44e4c43912f5271e32a85ff0c6e26643bb865b10020a9415587e9102e271613589c385be2706058862b050526fe1d785e6933319544b9885b133226e440b49bd86ce13e429949b9855a229a4ccc65b0caa2004132897310b617fc4dc87b5114e10fc15386350fd20b7c4578998937710541a5851a937319544b9885b136b0abc45349b18caa25cc42d89b1136a229c3bb49b785ba0ce24dac65512e6216c419884f123e195c44f8123137226d24d8c1230caa213c32b883312e6216c44f891f13621ed415782ab136d26e6098813b12ee1e5a4d8c65513621fa415086551066213c48f897310b6195c44f812313621fa415389b78eee205c09d89b590ca10ec4d9c6090bfe26ca4d8c1b7024619544278657106625cc42d889f123e09f44d88777136a21944db8797026a0ab440b49b78caa25cc04d885a936b18242ff843d136526c60918655109e195c419897310b6227c48f86090bfe03044d887970262219421d89b389ea0ebc20a49b185a60ac24d7c1ab052526b62ff8636935717ac28d46eb8dd60e1a4d4c12f064d269e01d81c4934b13e428b49a386a2100a4d0c4750801267e26880c692e719d44b9499d831a06fa4cdc4350276031a4c8c239065526061a8851b0bee100a4b9c655130221b44c885ff12e618d41a8854b0a3613e44ccc873132f156c43b499588ea264e219898a92e718cc4b949918bfe18e44c7c425131b0d4446f498b86a2101a4c4c13b12f5261e219898587ce10024c1c13112f5260632a89730ac221da4b9c5ff0c6a25cc4bfc42511bd25f621b897b807603324bcc2a7088218e24bbc2d3102d25ce30385ff06960d444b9497586a2146a459c8b30a4d25ce293886c92e3068c14946ed8df21aa61c386a90dd925be0c982f10501226e30d86070a0e226c33d496d814a031a4b5c6710be214624b4c54b0a3d094602d8251063a0ce24b3c01f00420a124b2c5190be219b24b1c54f12c3065c0df495f8c260b041f8811701dd25760cb85510381256e30b89598ac218da4abc339098a24fa371c15704ae0aa419c42fd80aa0bf435f870d0dc52556262869c92a716fc2c985de92a316f42858540929f02f4034494d89821a5a4a5c15b09e925261f884148493092403449478b22141c2934945835615124a1c6070d31250632a8902927f09741258068927b0f74279493b80f6088c03449398cd61b9e2f984008d431a84373838682c7190c336416182c201640b1468b87ce1072344c68b0bd21a2249bc64f056d17d62f785f50d0d24d62f8851a91e711cc4794933829a053c4064931845a088c0ef492f8c4a0bd4141492d8b6a1a0a495c6e9070d24a6188831300d1249e407859b10252496259868692470c3c14a492183fe08142b881ea923f195c32c839a923b0c241858068923713e428d491982de077a26dc47309b5245e17f8294922b069c03449138c2a18d2488c24903bd243e2828526921b118c33d41e183c215f2485c317052924261db83b50cf5241e220863e920b195433d490190ea21dc32a85a91201240e2e086989203186c33d48ff83061f2a47ec6170c7523ee16f832291f3198416048f78c86162433648f58c9219ba479c4050be619ba478c1a304e60a5a477c15b08820382476c3070d3118fe30a863e91d7069c181829882270884089806891d3091c0d381de91cf091c03448e583be05bc0c448e388f203e2470c6430d09237e1f3840291bb17043bb46cb8e2e1b2a36dc7170db5206e40d801291b71cf441b806891b31fbc397801291af09640ef48d58caa1a5a296c52d0d091b5e38686d691a7155c31a48d185be228a467c11901dd233602a83870d761c5c37448cb85260a5c08d80be9193158431a48c78aae18da462c2eb0649230e21f863a918311d409a84d4917f04bc19548bd87e2184a45dc1970a6922e62ea84f0916f11f433748b584c622ba447c307111d1b0e12c814706711abe02a86af0d85223e154830b04b201a401e888e915f18a445748b38696100a458c263115f065c14048ad84b600f40ef48ab82760c9a454c2a7114f10fc30c8638914b0f7427848a384720c8a450c5670c6d1a9e00380550d461c5c35d46a5800e1a9c352489f891612741cd489d860e0c3c16b489b890e125c1cd489980b2016c18c489789f2146244ac007070e1a9438986ea9127124c33d4891873212a2447c1df02de06d2446c3dd04b61792445c6490cd9222602a82410d721c5436f48878cba197c1cd488582a6051403448838aba06ac0ef48818ff21fd443fc35107fd0e5e1cb801290fb18ac058842f083d21ee23484af09a9) (ReplayFast.packedGroup 6 0x168c118867b0bc2190444f8a938b66188c3424a9185ba0b943bb8973120522ce1f386150ee615842cd86350cf6109430388b2951f152c546c4f912e92a2e2128a7e9513119423886f0950f12b41e684f0924b188c49241b9837221643ba8a8588562372541c629032e153c540499f81620f9c21a899e950313e429b499f8e7a267c2004a7f8aa6260253dc5610bc129ae27784ad0d0d29860b9861291bb02c452241b994c223743f587f50ebe098c53b82dd14d6185416887b90fe21cb43f982fb05f20b4c3bf8a7b0fee1ff40dc867b0cae196446c83d714ce13c20dcc57f037129ee21a8a65026211d435f80c709aa03dc36680a9096203aa53bc263138129a625884b71199299601a813901992376530861511ba29dc16e82f5113e19ec2bf8a6510b61a6442b859b0b82214c44b885494cb0bd430a889f0cf615fc16e826b14f60b445348a65037318ac21580b114fe0a1406481b904092996169857f113e18543c9859b0f1e225c5324a7f88560f9c058840101e6031a53ec3eb01520222534ca690f9d29ee5348816808b08ec022820494f32184520885e94cb1e4c3cb8a650f2129de13589c094eb1f043e585a114b129ce007870494e30fac2004a6f86a229b62a9851e94a30044007871491bb18543b588dd05ba0bd43bb89730cf61a643b9857f0b82166c3b888970edd2376135876b115e1dc438d87730ab60da431583e70f46063452888dd0a8d29962ad85c10c6e0cb434c4a6184c629843ba89c30ffd298630a8a610fea1d7c53287b904720c9416e82eb14d720044b98a698d36299e256873c94cb0b543bf812f064e0bac4b987fd0b4619ea531ca570eb5298613e831f0562098c4e182df0c2a098c4578a5f8ee2296c3b94a5d80aa1c3c2dc4a5b8ab618da52cc00f00221b9252bc2390649295617a862504d624bc523828091b3004400788d894a7004400787068f0b00443c24a518c9e1a142d98549149f13dc2fe4a478326291a526c9c114971cf4524c2dd095a1a6a495c2f11255291e0c789d2948b00ec0644a438afe1462520c6151477156c31a4a398c4a0a02495c26b0326078c14085e9056d23e62e38540911f11e409a80f690671e943d086a6905f207441c873f0d4d20ae1ee84f4904f0f742f348238d5e1c0a40fc5c70a1615f2230c66508c1206e138830f11f1201613c827707291f5e13382690d491efe13182828f47098c1404785801e1c7a3b2c309111d1cf63158a3880271d3400947398e821e8a39ac7510f091c9e38d87648e2f1cac38b47158e661c5238fc73d10351c4e3a487128e0f1c7c38347058e8a1c12380c7550e011bd639186f48dcb1c9c372439b8e720e6a1a2c02b06890da61e3836887371cd41cd401180220e6a007c00f0735004e41580128f47207c0094785905e004a3b2c76500251c5e3eb80128e2b20140094713904e004a383c78500251c1641180128e0320cc00946f58f46004a372c7bf00250e561ca8012868b0d140094347868e004a1c5c38b00250d0e1a1801286930d2400946ad8dca1ab2367c6e50d9d1ade37286b6870f1c041c340558e020152003c701000d140e38985028dab1c4c36a46c78e261b1a377c71712551a8e38b86a28d831c5c37a46b38e2e1aca35cc7150d71140e38285028d7b1c1c28143878dde0e1a02ac6c100a91ae635c80548d571af402a40078d56001a356c6ad000d2456151891493a7007c4e9425180b20942374c3c30dd1275e1a089d6912f153c44b4a39885628ea51ac317146926ce24889b291370d2444d46c385521b0a497c26b125d23a614e88e891df0ab447741a1804206820cec021033902e600f80b8833f00840cf45038682140a2ddc3c30b7516e61e185b8897f0f0425f43d5877a0f52500c3cb140127fe1878a38939b0aac4e6493b879624ea469c61711a50d7e1a1835e80830094020403f804a00fa1f0c3c507c10f7e1e283de817f009c05f41b3805206ca2e6c3cb0b9906c601481b0836b00a40da43f7868e0fda1b0c34306c10d8e1a183628b9f0f2c2e7451186921442266c3c9099913261e484c889970f242654369868a0da22e8c3cb0ba1231e30b88c6808700940214229845227fa51fc4f90a6928f6183833894770f9c058841c8d7f1afc02a4a398cc21a7a351c6a3000d28de0cb81c08227130c090407b80f6044a122c255048a01a2385c18d05091ba61c385b90dd21c5c3854a35898a242c519c60b0d35115622a84510d350a46443806904e2009c0148290910f1fcc4434a318c1a18242be4a2f8b7e1a62516c3b10772178a515c4bd09722332368c0550d721c543684a298b66178218ec05b00b20c72513c5c70d3128961e483c509e5288e00480a08e1b0e241c884a88d7f1c3435f49438b82250c4f94a218fee12cc4004a1f8b7e16542f14a1d88c626124fcc18d13f1286e373866e922b0a5414980bd122928660a6815b094d285e2d98684942b0c141818068942716244b54a11858a1df24aac91d12a9239e12b88e6941f1a7434d83cb0c1615e414981ab0b99283618a831700d10f8e1e283e2941715fc3384891871e2242504c3cb078a1792503c3e7083d12ae2c48868894f12ac1c684a6940b190c3374a038a0a27ca443c72f00d11fbe33087ef110d280628285070ba127fe2bd81f4928b18044a249fd87da12bc20d49fb8c86)) (q (ReplayFast.packedGroup 6 0x98c1758282922f189c1f3836716720dfc20d8463150d1ace1388916809b03dc07c8109009a1acc35d4b6586c210525b1c49107ae13d24a7c485098213ba0d7c29f142a0a4c14a81af129d240e2c1890296c30fb41f78894857b079415e44bb883e10841f786a509752d7e1398275068512ee37584bb0d552d7605780ab0d4d2d6e32188b716b52d0e1318b4296b70b3c3bf45c98b921a625a2cb4509dd2d662a883670c4e0df41bf834b079a149c2ef84f716af16cc2994b558c4612cc34143658c46106c1b2868296a70a84545860505292d4601d895c969f162428c4b4d8572021415b82b90ae203a436786f0969704bc4be4b4988d619ba5a3c55714c52d16256841a968718a45a0c0b10509298e28285450a82172c5314b3f8f8a2cf6167878c91bf10ac46f4b3b886e0cf419d837c967310ac4c24b3785ea2a52335c4730cd52cd613582f5115d2cce16787c28c07180c2934b318b66177a597c47d14092cb6239866e962b20e458a4b2b87d6100a594c4ad13f503fe17180ff064d2c9e10e8213037d03fe07f82b892df09ac4b74b0384d602b45814b258bee14da591c5bf0cba1a5a590c6eb09fa1a9258fc23705da0c9258ec6db0d752c6e11f88cc8e1309ac45746e185ea1a122c7c05504871b8412143878b1e0e1c3844b198ea620c44664b178e9620a44664b158e7e20744664b09847e2c22376c6ed09012c4e18382949623041c15c4b0f80760dfa15ec10b020e0af2586c9670e512c2e5588ad511992c2609b832a960f04dc355405380a60eea582c21b05092c0e17982829603212c008800f0e691e1641b878495e7186c2cd867a94e72bcc5394aff8476071257ec3d709e12bee0e08af9814a274257bc035025a033257ac5a30b562bc2579c59b0b4e2bc64238011001e004a539c869107e16840088a7295af168c56b4aef8f96166c3e34aed8f26166c3c74aeb814a0a52574c2dd0d312b9e3eb86ea95cb0b744ef4ae3806a2b8609b80cc95bf04d41934add874a113a56dc2e514ad2b6600f801d01952b5e2d488688df30d1c1a486128d530ef41e084d8874b10041d28402889f1aa437c848281cf0fa4073846d159a113a56ac33f0676100a569c12705c60c9a568c23705c20c92567c127021a031a566c3e9088e10020a0c6d102812b2e1e183c10d052b1e19f83410bf9029e0538ac70f651b063d386c0958f18543d487590f6210dc56386350ac22b264c687ac958f1ea43ac8615086e1e9c56187ab07ce100c1a583510f5a15842cd889b0a4d2b0e26784428d83004400786f48d7b268c3d641b985a61de2053c1b9014e1f9c42c87750ffe21d43a8884b109220b43a782651586205401d843712fa2aec064813b024e04dc097886b10c6185c2b0863507ce02ac201840106960d341a986bd10f21b0411882390f9a167c29385e7104e181c2708a0d0d351b06132832505c21aec36086a30906194c22581bd158b059c15d46bd8c9e0b943118685056e0ae419285fd042615cc0b5844b13ae1abc35e4ac38542256c55f4ac1801a02fa55fcabb10d526fe36a81a0920713ec28c41fb87d2119420040a78372185405387f50ed61f74132890310162a2c16882a10a961f0c42b895b0ab6214c42a803b09f2071428c82310afe07ec19c867b05ba190415b49038fea1dac30a8857106e240c3e1823914ae0cac16e82e50276227c42d88510cf61a6c2c985a109821e12481c5a305aa19ec3c58aa7113d22ce16e85b30d31029e0dc88b31206029a4c0ca8d0ff5029e4c089be8093011410282010092011c0534abd840a080402581e70d421ac24dfc185001a027a4c0c981137e15841688812814f09940f281e303ce1bac37886a50d5e0fac07180a701112ae63dd87b715170a8431b4a51901229424dfc2d11576203a4c0c61513020b44545880e930318542d4867b0c0e25fe2938635069625fa481c903130226fc55c82390f8e2aee21b8a7e9573152c4d349bf8a9615843e58239134d26064df897d0a9604bc16a878f086e26024dfc561007610dc16a80cd025e1e4a481c615137e240c118823915721f1c545ca8b0c692ae630a897d025e2abc33d82d50cae196454c87930f12179c1eb8a52920726fc48187f9156f00ec55a4903864a0b741728973007607142a8855310d2219c481886c956b154c0e24aaf85aa168c3c949bf8c2a2abc1188239156e16a433d86070cae19642938ab50fe61ff44df88d8956f1f2c3e0859b0bce19ec30386570cb2149c1d78a58956b16a433d82d50cae196444f82e503020c9c4d4870715321e4c3c4800f15670f5c2f34aaf8c2a0cac09d8127026e04bc55787f30ffa1fdc2cd863511361094293834b11bd2abe30a832505ca0b844b9867b0afe166c2d488450e961f2c35d82050c6a1acc21283e7155d2ac600f801d01912abe20180170752012a556c86105ca22aa1b2c3650b661502555c13b06552aa617682ef0d552a9e0978aa585ca0c9a551c35106f92a8632782e512492a7e05280c8953b0a4c14b811b1537022c05f4a99827604bc3c64a978fb600440078716952b193c49245cf8a82151411685ce952315041168a6382de06c2459c6150ebe1d74459876f0ee6298c3b082a10c6e152c2ad8a8d0ee1298e1f382650c2a298c3b886270a9e13e428c85fd0afe190433d4a638c2a156c5488a63064a) (ReplayFast.packedGroup 6 0x253e3f788010ff6188429287f511521d7c01d83310fd6186421d86350ac210c41b38bb10efe12545ed8123129e0f945a2494f824604bc5b1877f092a2d923f7c94f0fde048c152879d0a4a1fd44548bdb0ebd253e29287f511521d7c30c863908761ff43fb8ba9129e1e723f7c2a50f3a2eac31987fd0a4a1fd4454875f00760cc43f587f30e5e10c45d8877f17b604ec3fb87ef092a20ac5064bdb807610c40664bb1825e03325d5c5250fea22a43af86190c6a10ec4a787f697530a94450494f86621fac4a7823f046e04ec33e827d0e5a1fc45bacbdb015e2ec24a7c33117551fbe3f9843b16c6253c3f78a2f11b10cc629287f50c3203ec3ff82a116d226e421d875f0fee0cc45fe87b9059e1dfc23c813116ea0c1c19c824d17512ffe183893f0bb2242e476869d0c160474485433186621ee45fec5250fea18641508a8b0a9603ec3ff87fd12b6156c3fc8bd30ff52fee34e865f099128ce54d82988663048c29287f50c322da421d87f7054226e454580fb0ffe0cc4167877f08f22dd4519815f00b62ff4476869b09920e6454d8295053209cc5fd4bfd8c16197432f82950526132405f869d001a2fee29e81b30ace1732519c111022a28ca5bac43b16e9149629287fc97f3185c1528bf58aca18da4c0c0a5140d255e152855f128a2eb2292c525084a0fe407d87ff12ae1d7c15384410fee0f9c239895b1101255e29284251302255c3f58b5b0ff2185c31b82a50f3a2fd45fbc34b11bd2fd601d861701f61ffc50d847b08d6260439687ed0fe225f4571812717ea15fc2cf866d0f72191411c88cd037a086c1924bf596b2149c28287fa96b70d4446f49579302149407d87ff0fe61cbc1508a8b12b617fc3fc8b5b0f721624339816308e620044ab87f696b70a844c080c10a4a03ec3ff87f30e5e2fd45fb830716b620025fbc253067201f410685e697eb094c5458605054228545a9833905260444167806902be08b427485e4931f1f5c2fe49818ace15844c7879c92af0c1c34d84e312ad14964c082a5054e1e743af85250c6a185c4c74bf384620caa292c981054e1d7c152879d157614943fc49818c7a2e444c04bf186a2147a4c0c6390c2e1fe431e854b13012fbe2398a0497db15fc0b14b5f88122d7c3094beb85da0bbc4664be98a6e17dc20d4be781f6278c3ff4be585ba22aa5f1c2dd064d2f862af854697bf063429c4bdd8fee11cc502880097b700ec216813b01952f6625984b505f928ce519829497af150c5eac6010c692f4e27c8b4e97a310e44c44bcf86ce14e25e6c35f0a4d288621287f7087e1d7c510813b09b12f2e35c86b1009527461a5852684c309844e84bc18c962f025e1c13d06552f0632688cc9343106c2fb8532868b09d41398344916302c421789c10bf6107207dc9a10fd622c43af8bc301f61fdc09d87fd0c2a22845e0879c97930bac4554bc397860a943e889a10fd603ec3fb88b10ebe2f1e09d842f175d2f162b08527075e179c2ef82230ba12f0e4d087eb01f61fdc3ce88b10ebe04ec5e0c32b04721ee416a891f0efd28062f385df044628025dfc57f112d2ef623184d49777170434c86970a86047c5b6831891631ff430a872f11621fec2ad8a410c6e109421f82af054e0da43fa879d177629fc3fc4bbb8ab62ee62828bb795221512458cbb90fea229c30a87fd17721fd421f89a10fd60abc153879d0fa2154431481970c6a15843fc84f9176e22c25dcc7fd0c2a2ed43fc85610c6e2ee4157879c977318543fe8bb50ff215841fc859b0c6e0a9c3e889a10fd615445dc84f70bf2149c1af8909115e0bac44f4bb993421fac15387d10c52065c13188af176f14d416e82eb0b66200444f8698976b13e42a6897497670f9c20d4bb185fa0c9a5d7c0b1018d135e09a84d6975b157c31b4bab95561faa5d0c09b05ad26864d0875f174203ec3fb82d30efe1ff42b38ba9923e1e724d0c0fb0fee2e9c212843f0fea0f9c16989a10efd2e9e1568ba58c2a18e25d1c3670a65271e27c89c69743185431b82ab0f3a0ab43af8635084a2a2c46e87d0973f11d44c24b9d81621082292c5610ff903ee30a852501f61fd45cdc43b0c69263e55d87f881f7263c07d4b99845e17325cbc0b10f7d149607d85250fea263e4ec898f0ff1149629286151331149607d8525131f166c3fe45258a4a1fd43fc80fb0afe0d444b445258c6603ec29282a5055e157c3e8875f0ff6263c1db8360931f18a42498615082a0f94058843106ce107a292c0fb041a062a07dc6150fe614944c787f50876124c33d86590cae18d431c88d91366036407d809d001a076c0c34b9589d62e4e08a84cc91630abc458879c931f185429287f91726263c31a4b938ff2152c1a8851b09f21fec5c8c55b0ff92e3e1f383f9085222025c6c351171710144bfc5f70a351496292897f0fe92a1e0588a868a4b185421d84930cf6182420a85250c6925fe30a87f311361ff42b0897e971306dc1588b87888218d25c2c6150c6d2e0e13182eb115d2e0609a832a96ff065c1424b7d8262031a5abcb570d2d2dee0c0839696f314142a24b758fee10945ba4b77913e2bca5baca2109a92dce3e886490fcd03be16082c501dd2dc61748b6f82560c9a4f0c13b13c12db6115822d0d312dae3128a86917b186445e424984b609225b4c2a10c712d9e01886a6950f))) (q (q (ReplayFast.packedGroup 6 0x273a577c2a51811230e2ad88c294eb2b5c53a45558b36155256bc59915e9296656b8aee903f197440f48f98a1623e246cc7c114b11fce3f988d894c7198c5314c9582ea06ca649c47d080132462798c8f88a21332646cbb510d9322e4f488769913160c2dd4c8785be1efa642c05b0ba12df6058842f16f9320e2a881be8e130b7c38446a7807200cc3534c8186aa146a5a0c263168131fe21880c698fb213c008800f0e0131ee27c854d0a3131e60d585598ab22de25afc86b05a61e3a474c2cd0145232e62988ca8af314142a085cf071e15dc5e643698a0a110c1b485410b9e15e42bb8b5f0a4d00fe02d803f11d10c3613881a7061a0a4a045c08b069131de0c685449503153454049cb801a272a63ac3d309b131ce04c8726938f15344e34c718be61a1a637c34f06aa2252636c4b3124a17cc20d4c6b852e046c1494957984e255a634c57f145126962a689a498cf190c3414c658bc217941d9807d07c1318e330830f0d31318608e8a9a98bf18a45d14c5d84ea02fa62dc77d059e1eda62cc36913e5315e34c869718ab047c2644bf58c2e2fd2629c02700520a5a628c1a7062a0a4a4e5c273139525c61398970964b2c9420f41178c6e17fc34d40918122045a627c62105da31362db8684989711e43ab4c4984e609d439a4c47858a03ea622c0250052077a621c2650bf93106164875a987f0c242e28698987b0b243ab4c3b8afe179a61cc3cb07921a5a08ac069123a0ce408a869a986f1afc36688cd01d2194415c4117822e02fa61ac031019930ce2608c318cbe1a6a617c50b0b7a1522020c04101c130b623e8b38830f00340c34945975a157c613894498531514613c02b06d130963bb877514a7190c4f247898f12294a611c2710a0a155c30b85450b9e15040d686630af6184c1608093068d30262af89450c752c861b38623096614cc2f8868294c7196c3328b0093b700444ed4a03801e02724edc00f073609ec37c44b18c8a160433642a988d212c426a425789f62c82123c2a904ae091c50a8069017a0a6226dc46f09b525562e583090d31224e15180bd01c11fbe08e84c88dab1b5435547ed8c3a224a3cec213041e14d2396c0a513b515562aa850502a3186c293414382a2050c03446df8aaa280a2ecc5c10d2e047c34c433184ba24fc2ec895485b3030c19340fb81f61fac604879d055630943fa86190fdd03ee604879d14c61fc43f6872d01f61ffc19887d11812309c6118071048222ac16c424185ce0ba435786b90dbe30a423384770de20904615c6450b0a19b2614c6b90dbe19bc33986450c8e23342c68240984f30243ce82d91556298e3fb8c250fea186421d8a630c69309661182d906621f4431580b108560f9c503836b0805308e16c843106621f444fb82d8933318644cc4c2182460ce260fc473086a286a60ec42b13ed306e1758c198c4a2e5a60bc66f13f61a1422383ab0ada1bb260ac0b10195304e2b3863498230bac4fd4c0f855618f2606c3670841302e37e84be98130b64218803b066227dc3e84c0788ce11dc3774c058326063c3534c0384a6167c29385e7075e0d7a600c34b08292ff62ad8bf297bb10dc5ee4bf38b82250c4f985470a1a08ac0d84be78bf6107a5eec62901622f561b38a06977718942a2818d0f45230e5ea89f28a4b186446142d98ebe0b643ce85250c2e1fe415788a713b21fd25c4c56511f9149615786370aca149431c4a638ace1ff2440c66f0cda0eac23386ea8e5f0c9c31286430cde13444fd466988ce136e323866e85b31d7c16c82ad036e2eec33487f90e5e1fec2a884da8e5f0cc407d87ff0e5e234c2ab8369088210fc5318bdd0fe9136e19887d104c603ec3ff82ad0fd6065c45781bf046208e419087fd0f7215842cf85e70c6a2e241e68425087e1fdc26d87f48cd30cc43e8826301f61ffc2a98881087e2fcc334896b0a2a1ff45f38629032e25741b585368cd32fcc1a583310fa203ec3ff8463082a0f943158bfd0a3219a42fe4bfd81f61ffc2f885150cd92fce28d84f90ffa2f9e51d87fa9103144c07d87ff0fea0d4428d85f709f21ff43fd855b0c6a1094220888108e61fda5ddc7eb06621f4407d87ff0fda18042ff86190c2e18bc3fa87f90aa60d4449a851f0a36161c2c085eb09f21ff43fd8bbb10020bac4fd86850cde2f0e58f84470dd10b6616c875e9773154c1a8893516592e46192832b16e20b9c09e88cc85b306dc198872f06d20b643fd8bab0a4a2e4431e452581f61ffc220843f0fee14943fa4bab8aae2ee25b2c55711f92d1611f8bc294430d4c1a689d685b303ec3ff83310fa2065c16c862b0cde0d9c2a885f10a6d1dfe2b0863c85b30d9c2a880fb0ffe118c16c87f508e611f43fb877f0882053c214863909ea185c1e687f912b30d441bc42d981f6256404d82d892b3256445387f492b32d941b383310fa218ac1f3842912b21fdc0ad8a2108c62d12510ca210ff22e3e30b863892b303ec3ff847314421fe430b895896cb109422087f7087e2f9c3fa495992b21ff25abc4b5095e2332510c513171d253e2568b568a4b11cc5c743318a4a1fd430c83310f3a0a943f7c8a10ff90cc63fe80fb0ffe0cc43f587ef100214943fa88a90ebe18644a7855b0c6a10ec3fb813b14420f340b1857f17e6179a4a7c5250fea22a43af894f0fee10e419889890fd5) (ReplayFast.packedGroup 6 0x1ea506c05d141924a602e8928923b017448e491580ba2452148c05d0521091602e8244927f017449f489b80ba226a3b2c05d0ec901a602e8068910b01744424cb78276188c42688310ea617a42f7832b046e08fc07f866d0cde12c465b47a78c46205c3da8d1510e60b2c16a879719e221943d3886d112e15fc3f68b4b10b51e9e31185a919ba1fb423187a710b533c631180c119e1345631182d50f2e04bc6898a4110ed344e212897a9a2311cc43f4d0f8c561f4a686c62b0fcd342e169809c92131054484836099ff268c3f04caf85961eda653c2cb0f9106e64ca81b898730b343be4bd380f201fc0ef4afb8bda2bbe3d48aa38f5a2a6e21b89a29473309c577484b8abe18d2423c6190c69210e2af83c88b1f0324066810100e6163a331c50b0cc6329a41fc1230199097e105825e907700a42a2483795f60322404caa501f51f6e4348abb10ad1f0631a854b03891e9e2f6843708011e2652c87cd0b3e21d23b4c7e70fba12843be43a189aa0e8426c470d8942122c24e87888dab09c414b408b804e022a1e5c56710dd0f26152863a878f0aac5fa41a18daa06821e2c46314090e4e25988c087232a6c14a41b1816210c4522417582ea06c21c4c463019a048c0534065858e03ea02ec3c50796211c02e8cff107e01941c48769055e0a9c3d387db078e210c2f1823112c50e2602e8847078a0f2c2ef85e30a96159c11889a70f4d01961e48809071220ec1c88769088201921c8c84707960f1402e83c91012177c2ad8843071220ec1b385670f4e33fc41f854b00762d4421887db16022a8c41b4389908e0f2440483c500ba0f2c2f182530f82177c2ad88430a9633fc41f8bd310961c3442383cb078a01741e488090bbe159c3d38769007610e41c8839307120b4c3c4884f82620332386c84707960f1402e85df0ab6210c386884b1872213c3108615114e18e441b84251a0d1c3667f883f108e0f2c1e2805d079220242ef855b108613e42f182530f82152c5a743c980ba211c1e283cb0792159c2ef43c980ba211c1e283cb0f4e0f2442586151872177c427855b1086188438687db0c72109451c883b195e1da445488371a0f0f9c2598cfd86ce106a657c84707960f1402e85e304622aaa51cccff107e2664220883715761da2386c7a7108e0f2c1e2805d0792212c2ef855b108630e44278cff0e1a20fa1e3c8470ab60f1a386c367195d0f2638687a70fb6211c1e583c500ba177c2ad88430bc608c41e48b83064a32c4427470d8cce1e9c02e8847078a0f2c51c85e304621c3441d8b2d106e22a467e470d878a33fc41f83c9133220dc55d8769088213cc275814f0e19340e052842099ff017442383c5079615842ef4cfd95561da267dc1950385289616f8ade941308e44b145b184722aaa199c13d0d5d019e11881c480cb056c512405d80ca06dc2bf884707220e4c2d8883f14e6167c36886170ac233ec033805d078a0f241e5869d0c6e1794199825e8b6301941068513036e062a1e3c3c700ce0f2c2a085b10a1a06c2032c8470f4e01941278567141128e61c8839307920e241e586490c861fcc4ff884e80cb01943d341c7847a2332032c065108e159c0e38a0883a700b45c48425019602940e948c584c60bac51c4065908e0e4c1c48d030b5e33fc30b88090ac6019c03283c90796282467e8bf904621f6c18c88c51a0d34263778235047a1aea683c69d109d340e42383910726340c5394c398caa30e2681cd03108634162bf8c7a9a0715742d84d018472080267ec80900ce0174504823104be2ea43ed88c519f933fe2b18259141133f642786611871337e1358cde99f7058c4274cf98216031a67bc8570ee6307c43045f98bf217ac14044ed892a13b267ac86f19e72e0c3f24cf18f6a33be5e8877699db190c4924ceb984e1522674c4b313f5339e3f088671706203a672c7b110d2153c4374ce38aa621a2670c5e90cd9277601c89dc99bf0bd451c4cdd8c3619ec2d482d699b7122c24e8a9699b311cc47a4cd78bca0ecc2f04cd58ac2185c500852699a716fc34e421f8d0e087c3414cd180aa1c3a667c6070d35333615684410c79332e2c48670945f19745174cc982e60612663c5891989104e2098526998b19243384cc38b262a5a660cc75119932fe43682eb0fc132f623b867299770b243c54cb985921fd265bc587196b119c4664cb391ee1f0a580c61908762da24aac5470a82181c28688ed12aa06c2368c59d0b222c0214fc29f052904fe368813e99630b7416f869b0cc203ea657c4f90c4a065c2a785368beb17d44574b7f84c618a45bf4cad859203ea55fcabf10b132ae11e89d299532f243f34ca783e216542de857c994b11d44c34ca388820abc4f44ca18c6a18e42b382b088c303b423046038c1a180a64fc6171515327644f8c9b8c3a122c33d4bc58b3a2f12637c03718dd3266014802b0a8d16c61e383cb0a8d16b62d6838f0b61325e3158284822b30e408a45798c2e15e25e2c617178931be21c89dc98db0cec6374c098c4631b25ecc3c117b12d5e1e08b56980b008460248b18c5622c25aec01f16b928ae1e08a2a81cf194c0734b618c461a0a534c3c114d12d2621389e296330cfc5b04b17909a2c6257ac845162d272e0db80a690671c8441942bd8016272a137c26f057929f63238b4884db09b453e49cf8a9a)) (q (ReplayFast.packedGroup 6 0x1af600b86390c6e157c2ad88c7027610942a585e90f6221a468d803b10ea0cac480896486d3042c065427f814a07860c682dd0531005e00b82a503c217b461386271536290c0e48d2083c3005c15286bc802f030400b82b1063e32dc0f083690182005c158831f1576348a0f0c369002e2a4421281e10fba214c01d855304fd0da6060801705620c7c1b48d2c937f217c31487de86d3005c1b48c27168d1af60f085ef8c561f720b9c32d0d35005e548842503c217b400b81730d7a1ea20b9c173002e34bc67045318afe24120b9c01703c217b45778017152218cc0f08369184e33743ed4017802e33c400b8a911a5a18cc21281e106d217b4670840115622b8c56a8403074a0d2c699847308fa11ac4df8d17007625f41a980c9024e17bc11882391a2a167c29385e7104e05cc30383cd09c214c434d8713001228322f7c0a5007617a42f781c5037a15440c68841015634d4293860f05360b7418780fb186e085415b4d358afe167c68a8d01040a08545e549bf818233dc42f855100761ad43e2859f137e0712699cce10bda109420084630c46345c5bb89e499c3078469449bf8462179c1e685318aa20dfc29881c08d6b08e40e24017952218cc1b480171a621ec200bc505152218cc21285ed1a66100c1a58527002e15fc67040178a0a18cc2f6842508060d2c2938513054209f400b89271029005e28286330bda1094201834b0a4e15fc1d285290a262b8c3c482390402081400b803b169606f4025821502ce26fc35a4d33952218cc0f0836910ae34c66138cdc954717042a1427f819209fc0e04a9183c217b454887a91546234c6784a918c6a07845488d271a5234be55d8b749a53189c42a4d278ac2345a687c7c305aa1e2a486c90d08012a460f085570ab61f6a0f0c1e115220a941558d0e952307841b48d290c66309c65b8d2d00762a446918553038206342a385c11a4d2a466968633184e14142a286df15220a844094d299a520784696cd2b054230a2695c627102134a631a81e10ab6349e40982a1132d349624989089a47203c1508d209a33203415087de996f1e7c1508be58c561e6a0f0c36903c218cc6138d19054a32dc4cb862714862f944a14cb5821632d268cc36903c21094319843b1a32328409d897b19e1346618f80c10562309c66e87b113122182480c23f046e161c2c080cb0cde02bc2338af48e5b04ec06641e1863e03040f082a512011c36313879083c30c7c06082b11a46345c6788d190c6a1c341b4854b0bd617a42f78b7512ca15fc28d866f0696118c20a860d0c2218241f8803b17a207140e08ca1031a1cb4091832116c620ac27a85d70d320c3c50680fb0736078415b472d864e1cb40624d239a3218d42a5870d0bd617a42ad8845105221a43d8803b038a08fc11b8c810a3619bc1a58463082a10c41f980c916ba05940094d199a3218d20e4c1c90ab1348631587e09a3f154c2a687ae9a371ec46718d1a9a3b103429381730c1e141c007839b0df1346e01d81c5176208e43c982d50f9533c631387ae9943189c42f4b758c4e219a52cc3f10d811c3618f836901821c3415289010c66309c4cb86271486250c16e88ab16e9290e31587e2932f18ac3f249018c6a32842af87e50c5221ba386c31f06d203041588a5912021c34319843b184e21843138cdd10bd1c361b486230caa18d468c854b0182290c5208cf10d320b741938325024604bc4cb85db0b26168c3868d1509ea08e43d54a438bd621844348a430fd934662b088d31a2f189c4374a5990ea29643198c270c4e21c466ec9430b820a2c2a34a598c6a156c4f2490182760da448084250c662964613865506560c9c16e869b095a1354231867b0afe33744a185a31a2a08e43d68c7b0f5d345631387c899bb17ac3d8886919c6146252cc42502760da431185130caa0cac19382dd0d3612b426a846316ee19ec3d8823914b1240631186350a960da432a813b01820cac19382dd04221a6434d84ad120233c43d8823916123372678c6350caa16fc2e9867b193a12742508a0299bb19542f588450e9621a43e585190a360b542bf83a70f2619ec231804d002e03e2480c13b0ac21ec411c84390f9613542318900996f2dd431a855f185318ac31387e296eb10ec31587de93cb189c43849978cf61fb42508a988f4f12c446643698c460da43e787a710ca265c3da862b0fd20a8440b8239134e152c31a843b184e216c3138abb007621cc43681bd0a0a31da3d3c623132e188c1b487cf0c4627943d3881693cb188c2d887b486d3188c1b48997854a27b21b4c62306d21e9e15089ec86d3188c3da80c10562205c1b489970c46227c43c827d109a1d4c432813b0f4e21b465b832b046e08fc5ba47a78c46219409d87a70aae239a3d3cd130c690da631180c105621ed43d3887906d21e5c4e8899710c927462f489e486d3188c40b8369132f239c31185ed132e1094319843b184e216c55d886d0a0a15e4201859f13a1265e4cb863486d3188c1b488e78c4e21ca1b4c62310ca307c42d875501820b2407d8cb710da14142ab8369051230a21b4c5050aae234c309840906d2167c301405d80ba239a123c05d048d280e02e8a0293b701744ed4bff80ba2ffa198c05d0661050e02e8142835f01740d7424980ba0922007c05d001d004602e8010942b017450a407b80ba) (ReplayFast.packedGroup 6 0x35d621f8d7517de294c3c54d75884a10fc6b982a70726356c55080fb059635d21c9c85907261e526bac7cb1a8e1e4a6b9c7a907261de26b7c43f184e0a9c2128d531abb205c406880b17de20546ad88129aa7354c43287b510b6357443c8bb9118e21b26aecd5b10ed354e2948d53103a1eac4288d6910c6190c430855b0bd635743e282c901f60b946b7885d0aa625946b8ca7d1ac316042c38d610d0935be2ad8d6b8a0a285c2a04d699ab621826a9cd691ad62fbc6a98d6d8f860b246b14d6b97de1ea26b4cd671ac6355e13882cd0592355c3e64d678f6635961668d63954203ea6b0cb1f0dd1357e10f86e90d0535760fb81848af3155c2bc4d5b8c2a296a6acc0950e69355e42c823909660c9416e8295014a1a2a6aac0950e3d354e0fb8d3d10a6155c6a8c5eb0309351e09a89909a870fc42304d3d8aa634c62c48964969b099417282b896232c445a645eb8a1a17aa692c61d1a4934a624e8c52996b08c40df4c53802232d2513c65d0cbe00420d0c021034124566a787968663197451342478356091c0ef415782ae051c03441d1855a110431c86170c0a056c6668307147a314c14981d1066215a22f4cb4910b514c63118878802f14c461489150a62005c2f44cb5801e1c9a00bc0170e1a0abc5d68601196a265a48ac531122a17a2693c6171191328600780110e092dd656f877893cb0b2c3cc4007800e1c3a4d5c55716f124566148c2717fa265a386c62b0eb917b632a869880ff177c03f85e08bd706b42a245318bd21c3400b89571a8e14c46518d168a63005c4ab8d47054a32845fc89b516ea34a42168d5113ca2e142a583511aa2279430a85ed0bd60ffc29885169203314c50689148e1b1c3400b89011a8e0a9c22088a90c7218f469486170a96350a480c5e91356349c15388c7115224043d84d27935634f24e8c441174926ae2ad8d308e1b26ac69389e5194217b43868d29085a2752386cca1002e351c4e8809b0e19349e00b8d47054e185445486371a52152c6938d439a862dd26a3c6270ee126ae6a3855b0aae152c69e88a912021eb43d4835113561eb2480c857120221a26a3c5e91a8e34c66988601196934c669886369a8f17a46a98d550c2e18644308d470f6221a45dc88569a8f351c3d94d559a7a0a9c31b4d53802e185431b82a71a621dca2f4c5e913d9354623985ed06a210cc1ff4d4f85aa1f3a6a2c2d50f6d27b631189ec8c4b1ddc312875c9a870d444d54b2d97de1dd2572c32515ca06f2480c5eb1a8917a62f48d4f1a86110431e89010ab6239a4bac55b0c7917a64ba8d43115217a43118b2c92eb18546a786371aa2239c46388a90a9617ac311886d12ea216a6a8c6151a9e18dc00b8d3b0ab634f26a7c017054e35026a6c9cb02462a92596c85b10ca2cb443c4d4b8f5235265f787b29a8f17ac42c886b1a8b0d442a9851a9a87005c6a0c6230eed34fe04d87969a7b005c3b948e78c46239a69dc7770c421dc269cc461152d0d1630781ab068a151213dc08d04f534de1878271053534d60d3806899c3186c24b8ce09a67003c00887389a5f167c696c011030934ae1ae839b001e00441a14d23859e1f2268dc5bf1a1b003c008871299e3187c24e8ce18b4e2412624c5090c25248e1388922879b0f341bf48378cc220da57dcc490fcd20de13886128d7b118436040178d7a005c30c86170bda33823f7c5c500d11af635e80170c021fbc65a8957132d1fbe35e862312ae27b235ec0170c32185c57d80170fde1af43008617196a1814671862b007610c441b87e4996b156c61389f28fdf005c31786bd0fde0a8465a89968fdf1af400b862f0c6217fc06082b10fde17043d880170c32185c3ed4cb5984e2fca3f7cbd705161a6235ec0170c32185c3118a90802f005c31c86230fde346c47386bd1a5630a465a8d29060e10942f68a9b16ea2fd4678803b0192029414a82990c163432690c85d1576214268dc0170c6e157c463855b1a361f6c57d4d1b802e1fbc31b855b1843266443047ef802e1fbc6108d1b19e130863f78c2113ca1af469580170c72109431b854b0bd600ec427870d059e34545a78d1712b62dd25a3c027168d30863f780171842346e4508d169a1b09cc5b681b2984330843f780170c721094678803b109e0b4c3864c218fde1af46954b4780520a623f7c0170c72133c0608443002e18dc31c84250d7a157c2ad88c71a36133c2a580c1168e1fbc3d885eb007607140e08021041e30845a788450b1d308601d81c5046220546868307184227223f7c80f1a42348c183860b0cbe0a54149853d0fde1a7268dc623113e152c06089011a4634b43cf862b1a361e6a696c5eb0a3215fc48284a1123e1e4a691c80f1a42346e18388ed0d3614f414c8293023a3172548c7b5152221b25a3c0170c6e156c480c62310ed1af600b85ed0d7a2d1c65a8ce1002e2d1c4804ce19a522a6c5ba4cb790a22a6c42e4cb5933232825a3c6bd002e18dc2f6855f0ab6231c4308999168e2a6c3ed87ac968f1f6c3d44aef90ba273c42f4a4390a2126c3c546bd802e290c45086bd1a2d292652483268a63118c2984a438d7a290c09d80170c72109431b854b0bd617a46788b7500762ec438681c50d6a08fc11b8d1505aa2b64065851b06760d3c4f2866f09621aa465a832695232aec42d4a438d7a005c480c95b1a2d)))) (q (q (q (ReplayFast.packedGroup 6 0x264465780fa9a8b12cc6d68d450f160bac5f78da114ae1e5407d8db585961dea6d6c4b31a8a36b46da4db786b6100a6dacc1105d6295c3e68da1195936ce42b8a411b6322d442a4dad8966351417582cd1b4203ea6d4cc271755369e1df8d809a8b034c3ee877d01a6302416680fb15b635126d0c64f0d0d28fe0cb8a3e9af711c43744a69887e29a26b9c197138d29a621280d314d21f7c406885105d6309c1f387ab0fbe21444d1885d1756357645a885e94d335742128d7b1aba10946b98d5d01a610945348adf05d604d43ee847509661352534cc270efa29a46d0433382560cca534c2eb096622d43c88da70ab629a26b4c2eb15bd357604d80d301ba35743ef87ab101a214461383e71ad2218c5c1885f10c2156c6d64d698fbe1eac5c18d6910bd359e1d5844704ad35760698d5d0f3e1e6c1758ced1acd357606980dd1b52202c2128d5d1b5f341c4084da9984e36bc6b28da909660bac5f788b510e229a42ad88749b5f1f746b28c089b5b098c1758a4f8c86293c5dd4dab85aa1f126d4c2eb1aef33b442c4a698f4629a43444d5985020a0c05a8c0494d316cc0c685468ae715cc5344d5386a21f1a604cbef0fcd301e17582e50fa126c64d88524922b301c35d40d39152034a0d1c9dd16ad034e0d1885b01a6245451c8873054e2e2464649878c92310a48ac1a310b621946bb81a310b6219421389150346205c1538c271aa524560d1885b102e0a9c432898708e621e42138873122a1ed25c7c2cd1001068e5c780d30346302415185251aab159c4094c099472202c1518b89101e2ed440841a381a62e3c51c81a3054630246ac85249813214451c82a3171221745da885e834710b45c782a3034614942b38d55014a30241e54d55854623c418dc0970025068e5c782a301a6068c6d4863c83472e3c0d1803d013610b45c782a30636355405e8069061a358a0d1c42d01362e3c151831b1aaa02f4052809518121c4c0d1886f0dab159c36a4d55854623c46aa4da58b6633aa6a5c0970e291b5612481de8637009c014805f00c22d1c36a831a971f2e3c4068dab10c61eac15380d31a962d9442e86390c3221446d2873f1072030407888f70f8a0b246c887f69b4b2cbc3c64d4b971e217c6a586170c3221745da88509a970a9c0698638971f2e3c6d58d571a95078668181e09aaf205404d8a530f01352e5c78dab102a2fbc4054b8f915236ac6a580d3054e2e3c5b28dab1aae214c42c8d6314a61e2c47b8d949aaf36ac5f782a7154203ec2138d56971f36ac6a580d31b560a9c5c788fd1b4a215442988591b5a13e42a78a5301f62d3c6ca878a9b372fbc4354b8f81a636ac1538b8f0ac2366c07d8dad85ca10b46d2888110a92e3e5c785689b3715846d2885310b234f43e182c91b3536966d28bef176a21aa6d5c2a701a62e926d3c4b3085a369a6cfc10b0839117622e83f69af30b343c5487b874221ec4664d3589f2153c5a74a2985921e6205cc42d0171260632d861d0c2517a61188a2887272fbc40a40d38bd20e4c43282a3087e216c2128b9f0f2e034c04a88f10e0125162b38b84872717a41518393128a217c4c088f1087e214469a8d590f1a2cbc5c2886293030d9c21f8851084a26026acc56710c10e4e21f85e90546109406988f10726202c6aa8d78872710fc2128d551b52367c1c9878a9aab355404a8013130a159c5c284731ab10e4e52983929b53159c42b84b31b4f23043c94d9f97de0e4e5c283928da71a8c369819c9a6b025439c41e1883617cc2fb868703c214da604c3670d8b12cc21040b9826a12cc1b3842113fa106c60485f307de0bbc5aa80b90b6a1b141d086ee91030d9c60446c7968e34d414c45e9928a10942f48817101a204421f8d07101517a64a285e910ca217c41c881d0f560a9c21f885107ce0d9c36388630c86220407d82e504ca2b6c0b18a05075611ac6d18d9f070d368e2da8684910310943d58b2f0f1a22046c346c7887e21441f382a710be1b1c07d864f04ca21844ad885d1b3f13e42fe46c790be0d9c21f8851054e10943634d6d92b62182363c7ab11020b2c3e245e9928a367c3638879087e17a2440c27114ae0b744c082948d8f368c212827d018210fc3d4885510b220d440c83670aa2294c590878b0b6a35b4259864314ae0bbc20d842107de02e436388809b470fe46a58da31ac536965f788709b47109415383f917de355e6ab83929b3f25142128d9f0f6a21cc153843f10b624562a88367122a08e450381bf04fe295a48acca512292be657c8a069b3f25142128d9f0f5e10fc68387a89b3f25146b28d9f1b4210fc6a387c30596358a6d0c43f0f15367e21284b31182341c3c84c95844a32526cec325064e08fc09f4d9b8f1636665298858867b0cf419f84b30835365e16487cc9b2b0b243e14d9380de04fa6c8c64f04ca2a9456880ff027e0b9403983249b1f128c63e4d8d86ce1e426c5c4b30d1136262fe82b9057613ec1708b1d963a07a26c3c2c90f89361616487f69b0708fc01c81c49b0312cc5d94d7f867a302200fc01f0046281a134c269017135be1da8d6e9afb08e40df421f843e23326bacaa10ffd35be1af8554928b35bc15189449adf35bc21f84251aea20346bdc80b1af32e7c3c04d75887e35d4432885b1aef32943cb4d75887e0a9c2128d7510a20f9c4d188c710b9) (ReplayFast.packedGroup 6 0x5a423a84710f020b343f5864f04ca24dc3438685043215ca0b4c43514ca07ec3988807080229c42fd85f30d0e1a1425b891f0f020b343f582b9126e03a410c86cb0d7503160698169018a1dac428885911560b9407d82ed05de20d440c873b1556294c502878b08ee119c6ca81c79856071a062c16903fa0cfc43186cd05d61f7c17280fb04e20b7437d813716120cac3d58071054a2bac06246fb940a11f43c6846b02c60eac17280fb05da0bbc58a8c2b1b0d1b363218685064e0c940b18a05042604dc09383ab0ada11ac58a46bf8c861a141938b1f1612058c50281270d760eac2b6841388d61bba19fc16903fa307c09d8aa501f622ac16e82eb0fce09c419f87b3054a0a54052899a867f307c19f84130f290cfe60f813b13221f345528cac83fb034c596876c82d3034c0b4876b10a204ec42b880910a204ec30a82cb0f8626443d48ba917921f720b4c61501a60cfc3b6886102d20b541658a990fee0b940fe87ab17522e5c3ef41fd92fa1db20b4c76d10c218543e286fb0f1a2a6416b82b30cb605a417587df175226443d541698c2a228c3d5856717521f7c13187bf0c6a0a041918235084a02b4054873f103a20e40668c35006e274c35f819902d21b3442f88c110ba32dc1a883e90a3a03ac0fe80f491832bcc6b785548df71db439f881d107203c416688c10fee193c1728265126e0ae40f281e30df61f7c3df8b0304ee109447d813713a61afc1a986cd07d6100a47dc8fb186a32aa37dc66710c21cfc41c8615175209dc3d5842504722b8c191812709071abc35f86fb0d9a0fac241840087d70fa41f580e89183218407882cd0fee0b94327876d10ba18544608abb0f552306132885d103a20e45d487df0f7e32dc1a885f707d214742c58b1089070e9422584828e5f36ac3c645f595320c9a19fc615067e04ec55280fb0bea0bac16582cd08261e4c3be877b13222ea43bc45f591560cfa286c357080d0cfe069833f05d61d7417280fb05960b343ad8757026a264407c8758882f128c2478c52867f034c56f8757059a2a543af40f9854a25143b940db867e0cec201881881a7105c06d872f10f2034c43285f5102e1fa44b387cf11ea19bc33988010c8a191c46087b50a1a0eb41648797026a03e2286cb71109a20c43a9850c92cf213441887531856259c23b84670d132dc434449679856213441887530cde19cc323858d11821ed411c8b908a1b14345c848c1855e26c2397c0db10b62194219872e8a1b08fc286472f81b6105c432887913c6216a344cd09172119362c486728c972dc461581c7172117d623c8d3e8a1b08dc58b441781a6036c20b843f0a1a0abc645450d887e1fa43da88771482349c4398d7310d9105e06d80d310ca105c40b41a58abe14340d24417882e0abc4a28876882f1fa442d8ca50f2e105c3da885b194a1e5c52b8d4e8a5f00e4602441785be2e3a09ec64305d604f43df841713f514b617588c513021a121c9c643027b098c17585fd0a5a231206dc0db072604f421f82af07a327a443040db827a036c15789e90726218206dc0d307261f7c4068851027a0abc21282eb01b623144c68325031a2174118856503bd0e4e1e88393027a10fc32543d1872604f4069843f055e27a43f2809b1ad210fc15789e90f250e4e1c9880b01a61f74175852f1aed0e4e29783930a5e17d421683d08beb034c604452f8bea14bc40582eb1aca2b7c3c5452f8c9a14bc09e82af084a204c6ad8dae8c9b14bc09e864b855e27a4409452f886617d41e8c2eb0f7e02dc2598da704c6259c6bf88c51b022494344864b0c9a087429783d11af6134a2fac13d055e034c2fa89e90fc919fe1578b888beb1f7421287e51ab6341c3f144138966109c46041a5834a151209ec13d101a1eac06987df05d6207420988630c862e0c6088163140a1a142b683ab178510664308a411ab9104e09e880d0f56034c3ef8a69170629e213bc6151192218209ec72f04ee355c09e42778bea1cbc06987d3027a2fa417a87eb082609dc6a544138e5e034c3e9813d0bea2fa417a87eb04c61e7c4088197012e1c542098a830cfe106414244138cb6186440785091026249c2b0841315e52fa63cf87d318e2025c38a8277152a1faa5bac42d0aa20d9c5f445f5827a1cbc3cf80d30fa629a42fa8b751482204a5bac61910222dd4657880e96eb098c1f2867f8a9e13e42fe867f147d17d6069872f09661e7c3e98b750be932be464881296eb18343d18689130306346d2472f9302034c6a28b7505d6034c4c08d4516ea2b7c397879496eb1f9c529877c9303034c4c0813d0f360bac04d8b74930304f44c08d6301360b2c1758a5715be1dea4c0c13d01a62604603809b0efa04d44c88cae84ef143413b498181361ba656f877c84ef09dc4c043d18b721ba438883d10d5d351604d813d827a202c1c9813d01a61f4c6a282f50fd6202c1668ca50f01352623a82cd0f01351609e8d4519da20522fac5f510213516069813d0f3e1f4c5348813148231c645a8810827b35143d48d4909663514534813d17831ebc52087b0827b3514069879b14d21ec43d482eb064e04f409586150e421e843d286350ac21eb427c8c711b4211c413185fd118a066c5e04da1886604f409582eb118a1a1c0cd8bc1079e134a6a2cd451ad235140698da114a61f9a6d0c135154a)) (q (ReplayFast.packedGroup 6 0x4fc2f488cc8f4f2e0c2a886dd951a1f821b2c3f90cfa15cc017868706ca1afe30a85610b36226c613852706be0e3c1eb8bc50bce36a41058d5086cb1d9c3b18719005e1dbc2a98351126a147c28d84f70bee13e43b88a410ab6109459583ff1b6e359c1b246878ae600bc30a867d07f21a1c2bc877312f233d2343c6150ee625e467184cf0e9620a43f2886905d6098c1a8851b126a17dc27e84fb16d6231428f81930d0e1f2c0f4c2cb01f60adc15c81e9010a1b7435284291b6d1a1e0c98351108a1d2c11c858b156a0c8c01c8101027e2bd42f4c46d08090416462819305d60c943438685047e043452e402f820a00bc2f487750f660fe455f86bf0fce36a45a888708d7f0fe455f85610c2e00ec55d8c270d7e14142a2818d11be06f41a582390f12243a35fc87114f20fe455f85610c2e00ec55d842b14ae1e245ac45e98ae6041401787b3088217a43f382eb0d7e21ac46988b510e11afe0178573020a1ecc2f487e705d6309c2a983510a3613dc27c88710f46156c63b45e991f60a9c4ad855b10d62ed4438402f820a00bc2f486be8d7b28a43bc45e99362185c2b087a71362158432186bd02c615fc34285e906491af62b989b10ac2185c31a84371436118c59787790cfa0fe417280fb02c615fc35e852714d30d7c4e5c38f17891af6306850714020f5c27086bc936310dc56446bf805e04142b9875908821afc3d6861711a625e44d8879a8d7f15cc3ac84410d7e1e6c4d8855b0c6a309c4e549b18f5e26061f383928d7f15cc3ac88fb0ab618b65da87ae805f0414316802f0ab60304321831f15762bac4c086bf0562231c31b8c2713961f824c0c43715a91afe017855b0c86309c35f8505118e15042a285b305121bec34246bf95761d0c35f82e501f609c437dc03b086e25f419086fa805f0c7c21b8abb007600bc67386170ac230744ce87e2805f26c455d864315d600bc30b8980936300ec4128551167500be21b8abb130200bc3a383e70d7e2cbc3c8856105ca03ec2018163069615fc293850913470b240c2402f886e2ac4017498190ce1d0c017462d820a268c30b8573099e18b42ad89b11301249e1e089269303185c3218c2713961f6439487e113022cbc69e8d91195a1eda4e5c60105d62eea4d8c55b0ae6133c47d87190ece1dbc5978d9111ee264e3ab8c4101f518b608289a30c2e0c7c31689d919cd18b608289a30c2e15cc4e588fb132618b44128bb51041264e4208bb5107923ee22082a70c7918b608289a30c2e190c2b9854b0c5e18b44d88993165e29a43c7814f02c62814231847b08d613bc52b88fb070d29a63218351176a35c428f49938c2e181416e82e5052a03ec0528b2f132629a44334993885234f45da899315030b243e449b193621dc24d1cc270ae62a041f3842915ba156c6d486350882268a56ec64307ce2bac2b9831f13b2339c56e8ae506821f5413185fc95d70f0c1e08b6095cb190c0b18a0508f611ac52b83870ada1a1256ec56105d62e1c3ae4a818c8615cc4bc83e70852272c2ad8637134614142a085450b660a3434289790ece1c645978757099e0b9407d827118820bbc1768b2f047226446c98ae49347268c3b749cb8ece1d8c32187711396144c5408163140a11ec2358a57152b368c1c34a818ee229e617280fb04e229a616e83670aa210a41f385fb083e1a040528bdf053528e65f68526939715444d8ca8d0edd26765f68b5893270f9c6c6841e930322dc3be4967854e18e2373c127160d041643a86e70f621d2c4228829020a1afc17682ef140a11ec23586cd0c2e155c3d3c1630afe2fdc48746cd905221143a587b110d22c243d34105908a1d2c3d88573099e1dcc59789670dae1b3415387e5020a304236bc7b110d223dc36b496785ba0b9417580fb0fca09c415381ad85260a540d680bb002515e66138578924f30443ec46e790ea1ec4373874b108a20a44378b830fca0a9c3b9802f8d7e0b9407d8271005e0c844be402f940a11ac23d832b026e2aa45f584ff0c860f9c21585fd0fae00bc37dca9f15c91b9e3d886e719e9041658f8327020a3672373c7b110de1b9c43a874b108a20a42a886fb01f60b9435f46fb965e1e4c13886fb11fb0b243e547eb8f1e0b243e346e78f6221d437385730ee6110447e854b0fd523ee2b684ad16c11fae59787930ee615cc2678095002609cc36b86fb8472295c16e899d05251b9e3d8887519ca15cc2678869165e34c436bc7cb0f2621143a582c91b2203ea364c5e50bce164c2e8456393b221aa25ec4970cf507862208a38833b13e41b383e704fa17f40f08a81189e099c36486d7033909a630d85630b36226c293426189f22a0413085fc83c30f9c13e81e10bfa281c25e82688d9b11045b246ad88822e222fdc3e7085233f22b9c67d07f20c7c06244b7826e1aea1d8c1910d590cfe56e86e68433083c44441fd86820cec28e882082d308e455a40c581a603143b0880d101610d40b489e3102905a60b480d3018a20343b0880b086a204c0fe879f0c2a2ea43e982f50fd6196c4a28d491026159c30a880d080e264c1a5880f124e2bcc2aa852719aa0ec428381d507c232142f041fd818a199c069880d10161d8448f8781059a2ce423187611396048c4e44169818a034c3b0880d1016185440981690f3e2ea44cf87d282d310d4398880314ca) (ReplayFast.packedGroup 6 0x5c017831f0cfa1e8c44d87dd01a6214c47f885911fa0bac00b802f1b6523fe00b802f11361f7441a873b0cfa0c7c06988ff11fa041632182eb002e12c4082826891ff005c017867d063e034c5c188fd91fa1ea244dc017005e0a9c44d88530efe215a44dc017005e0a9c44d897510ad226e00b802f063e19f4069889b11fb328c42b489b802e00bc42a82a70cfa0c7c06989d110b220d439d84cf0f5234d43e1889b0f16364465c489b8a9e13e442c8819106a1cec3df83ed07de146c19f84b1032231b23d1c441002e034a05cc7a301721d6400b802f0ed6186431a85670ee51e8e05c87590f461dd400b802f0ed610ec3b680f90eba35a444d8756918b1dc40d28c7291370b34550875e8f47005c017876b08761db405c875914a61d5c3d182a5057a31ca3d1c75d05d633b205cc31f036e1e8c44d877501720ac4462877f0ee5231605c875d05d6005c017876b118a124c250876d15be1d5a462c8fd120102e605c8017005e1dac30c88c4817323fc483876d04fa005c017876b0ece1d8c3b888fd094202e43ab48fd8ede153c00b802f0ed6186447e4907802e00bc3b586190c6a152c4628017005e1dac30c849311fa24063b888ff94821dca47ec76f09f226ec30488fb977e19ea44dc7a31135022e284808a90f710b443d489b802e00bc3b586191136231646487729137005c017876b078a18643b387630e321dbc3b98a3b0aa634f43b8875b09f226ec1f285fb0ebe30f43dfc5530c86005c2fe85191902136c258858715cd1e8e00b802f0ed610ec3b687bf0c661e8c3ba8aa10ebe0b343ab82cb1a8e1d6a3d1c017005e1dac21d876d096627ec00b802f0ed610ec3d1876d0e321d8c3b38643184e109443d87710a0a15042d98b5490f7154443d8477140920ee41d8c2290f70d9c59089fd0b6a27745f547bf8f7e256c3b947bf802e00bc3b5843b0eda1d9c3b18aa10ebe1dcc3df87751ab60b343b88757170602e23dfc017005e1dac21d87a38eda1dbc550875f14a61d5c69e8c408047008c010853688bb03c405140938126117237cc0110df10d661ac84068f130b346da41c7846a071a2fdc017130d15e631485fa884f109c2bc46d18d5221ea356c62b1ab1074e15281d28c77189c5ba429d802e310a123c29d048d18b630e8908827b188c09e42578682095a2fdc54f147d15e63118d808ae718ac6b9452d854624021c9c017190d0d7e31385fa867f189c4e34269802e1efa130c0170f450896289878883d3166c3684175844a05d20e4c463080904ce099832a833b2ca4277413f8be60cfa017c02f027e0724134802f04c204fc30b8ba903d20672134c573005e04fc1308ca303d21dc40e4c8c7184e0722130c3f90cfa04fc0f4857910dd07a609f802f0ae619f41fc852903d209842cd826884c315cc09f81e9005e328c30b8ba90726306c017857303d2328c09f861717520e4c3f3802f03d204fc30b8ba90856286c23183e70c8622dc3be85290aca0d7c27b86350a5a09821afc5650c2e19f41fc89cb06be28e2296c02f0ae607a409f86171752159433e860d0a0e14b45f68a008a5b0f5c2708d3887270e4c3ba41e9805e04fc2b2857303d214b43b98a87005e04fc5fc87e48a5b0abc48341e9805e18ec0f482a50c5907a631d8437005e04fc296874b108a20a443a8a1b08f611ac0f488fe8a5b18ec21b82dd05ca0bac07d87e504e20f9c1b3852c8c7700bc31d82af0ee518ee2b9813f005e1ab43b9426984d2226c534413f805e15cc09f861513b218ec433886919462ea43b78bdd0fc118ee4ec813f0c2a00bc33e8bad055e0a94462876e833b2a1c3f1413f805e15cc33e813f194606743b7863b10ce255c462463b8ae600bc09f8ca3033a1dbc33e863b118b1f8465f8b968c77067443586430ae600bc09f8ca30ede20f44108743054a27a42128a1b08f611ac1b3863b02c62a540f4c64318561bbc62781e9064d18ee017813f054a27a41f384251752181416e852d93ea0a520cec13f033a15cc0178ca308272d6c3ba419d827e2d6c0ce4261988603ea0f0c36713ea09820cec643005e15cc65181e10c0206743b889570a5a1d720cec573005e328c0ce839393021d720cec02f0c8606dc15289e9084a15340ce41e18ae600bc651856717521d74175826307ce0e4c3b88c27149d04fe017813f0c02181443a88690c86078454387e50c7621bc3218829108a1d2c4628c4f064e058c50284b103d2161c20948c58c860b9407d88b711ee1e9e47e879283c3190c01785730ee61a1c43781e10a5a1f92343cbb510d118ee2af82a503560a4c2a182dd142d04fe0178869027e2ed443789570c5b2a1c3f2413f90d200bc2b9877308820abc09f8bb510dd12de53b87e686cb306c3f341e9824e12da09fc55f0c7500be2b9867d07f200bc09f86bf03d104fe09f87ad16b604fc2b9802f0eb211043d681e9148218b20f4c7b1027f04fc2b9802f007610dc55d81e907f219f435f8687019a048c0608667025e0d943c74687859a17a65d8878e83d300ec21b80c10cce0fe40f480cd024604bc3c983658936029a0f4c2cd16961e4a09fc573005e185433e83f90d0e1afc1b2844112f2290426787a70e8e210441288670fc6154c1a8893505d6098c28d85f709fa13ec5b588c50a3e064c09f81e90f9104fe1a88239156a162c19180390202))) (q (q (ReplayFast.packedGroup 6 0x13ec502433b8aa60e143e0833b0682146a3e0c431099e005c49383f918321f9450b887b0fc50e1601d8d3d099e005c49383f905d6301c3ea87b70fca10c4164887b176229a20cec64300a60e143a18821107a067442e86f70cde11dc27dc4670966190c00b844996aa357c2b68162833b02142188449104220f4342878f092a10ec00b832702460672224c08505ca03ec21d803b0c322ec43c782c90f8e08e43e04385984e014c2248085070a22ac042803b08622ec41fc886109f6156c2f5878d147f026439c4385810a00ec2188bb10aa6280432183f905ca0bbc17680fb090214a4535813b065608fc259866f08ce29e456c8a3f00aa0e1438785b916c129e61de84d8947f28fc5f54a6b9a7a1f1447ec2c90f19120621885530c86005c27d866f08ce0cf447e8481108123f62a9813b065608fc17682ef140223f43a388cd147f16044b248fd8f7e28fa27dc431103a20e450b885e8893014c21d84cf0c86021400b861907f2280469e855311fa26a4535887b078a1f2c41488450e961e4c5028449059203ec1328aa511fe049c09b84fb09fa362422586ec94d702144d485530c8634f4500843b099e005c30c83f914d6125453c80fb04ca2a9447f8a05024e04dc2fb834109f613f427c8aeb0dda1d1c2258d8894f30fe426784310c8634f453c48fd810a00ec69e82e501f62a1c43d87cb08622ec447e4a878c8634f426783f914ba10c45358a7985922bac3de8a170f9129ae21887830f0e29a650b879094bb00ec2188bb0949f2f9c4e04a3f885e12cc09d86230c86153c1b38b210b6a13641e783d313fa2fac4924a39892a28a620a8099068527d633e89ed0f561e6c2598c1093031f544fa881c90f7186421d8a3a8f7f008419f46f78c4221ec674448187862c8441c4447888e0fb420d4053810a005c017885910a6014c3d4848110aa255c37b4481802e00bc3d48857002e00bc04284810def306c3ee4481802e00bc27c854d11ee1f0c12785670cfa0c7c0628819106a133c04282a513d21094240878b059203ec05c866392ca161c2244481976200b40ef846f831a0cfa029c017005e214c42b8085103220d439d8a2910aa156c502805308de1efa029ca0110ae190c69e87c3103220d400b867d063e031426780530ad6198c37680fb08962d32029c0170cfa0c7c06284cf106a20642a98a010892215c3218d3d0f86014c28f857f0b021bb422284470f0a260434140538f16118c40c88350e76133c1a5835500a61204222878489031bb424084fb131e1bda029c3d70b4a014a514c431002e00bc41a881910a619f418f80c5099e285a4c7c017131d285e2a98a0100762ec422481630b02005c1b38a050dda111c20d444992ca28142c084490dd928062a9834f0b0e147a4fac2eb1249271e0c68260826708fc09946858c86005c0b1866f09b61a141d5856d14ae0e1a237c2ed05de11bc23f84b11636136c09988cc93030f5c598497587ce10a4200489b84ca03ea33fc54f151902e6327829c810b19f418f80b90f46021433f8085113602e44ba831f0cfa18643d188c9063e19f43d188d310dd25d605c889b010a19f418f86190f4622a44648cf30f6124264648874920f186446487b0827b0fcc5bd41059a561052042c31f0cfa02e43d18105010a21ac09e87ad035b0abc5d2413d810a02e433e831f020a21ac3d1813d10ce2904434413d8172226c09e8085820a02e404280170cfa0c7c0698ca3055e274443a40858172226c082867d063e1e8c0d688a9010a2f043d946ad954a041e0918a6a810b0c7c33e87a3002e19f418f80d30c321ab407d8c070c9e099458682b9056e242451d88710fc6124c1308269010a041c2a9818f002e25bc30c8a3b1082099456389069213099415b82b9002e2c34563861910ea21143f2849304c209a44b7818f010a041c671890791fe13ec29781c50daf08e411f8b1c8a5f00cc29746ad802e19f418f80d30c321b5c51d8871108220943f1865b059a0bac13187ed0f2215fc2d187c904d2011411c80b7040a011c35646d790ea211441487e50cb60b3417582630fda1e4c671857f05961f2c13480450a3e02dc1aa86ac835b041405c889b002e19f418f80d30c321e8c27c88a9035a1ec43d986d7120e1fb42d18ba0920f195c32c89990d8203645b148ff853a0f944dd46d78926196c3f6857f0b42164c36083f1180214720d6c31f09f2005c33e80d30c321e8c2a786d711fe153c27c88b50fce06b424980fb1376193c1f2829c9203168466148ff916a1f9236bc61905d6301c3f281ad8fce196c24987ed137616842c983f1152d041605c8105035a005c33e831f01a6328c43441ad8172226c08280170cfa0c7c0698ca3012e23dc3e5817d0025041605c889b0cfa0c7c30c87a3020a06b44338a3b10d106b63d6813d8c320c7c33e87a30a52259c67341058172226c33e831f0c321e8c09e81ad147622a43d787e30e8e210408241ad8f62005c33e831f01a62114414874b10de04143f282a7035a1b5c3dfc643002e058c26d8d608daf133c36b41ad85ba0b943fe8271035904f605c889b11521efc09e879a8f7f13e469a854f170602e444d867d063e22a430c87a30f6e0f144dd83e50bf603ec39487d5002e249c1f282c90f7e1df247ec2c90f25226e18f867d01721e8c44d8617002e00bc46488569137) (ReplayFast.packedGroup 6 0x185421d8ba5054a13ea19ec2a504e2255c19e886e8b7b005c01782eb0a631f74152894510ad118600b82ef805e0bba1f1c7ab0f6210ec24987ed0c5a16842c98a5885df1ea401d843108c1031606282cd086227942dc8db4818b0bac062879b007610c45d88c38818b10c416682ed05de031409d84b315b226443d687a50f421de445f8bb1047a00c406383a109b20aa436880ab04ae0dcc2c1851c818b0b3406287ab15322642062c67d002e10c429882710cb6185421d8493059a1fb431a862d0a960fc406287791322048c27784f5099a0ecc2ed805907c50316218812f13221eb406288428a6300bc3d4803b08c32ec46bc44498d5e06943364447838e0caa1eac46703490d9601b8ae086bb058c5028c2b07561bb20d2c58d0b0a1bc209ec6b90de60f52062c2dd06ce13e419f8533031a1a04681829a80a7021402980c5027a218c0d28d7506ca19f42988863184e10e41528c7904e221c4440833d86ce12cc21c82dd1a060a520d2c0c5034a1eca0f4c8ab10c5069604280c5027a218c0298d750cfa14c4017885910c600ec21c813b034a21c40f48c150fcd07a628285570c2e234c1388875067a243c23081e8867b0d742048a630c250696259867d0a6210e409d874f105a21241b3855109b22c841e783d30b6a22044fe8bea827b03140298617027a216421d8908827b19f4298802e818b014c04280c5027a0cf45fc867d086227b43df844719da309c17582ef05da1f543948a530efa11243f181a501321c5a224c643027612cc337846708ee33042da8b54888f306c3ef433d827a03140298085067a0fe421888d3088e11242e744618cca22f2223c43107f2111a19ec13d018a014c0428425067a03ec17285cf05ca309c32184610aae1414549854088c30b942de433d984e109433e846113da1efc5d589f5067a1f7c5a8885e88c3309c2128643002e11842e785bd0aae35aa2e7cced0f5516f645580170f7e190c39f885f06ce15441938c4d026e049c01d86b90de60df41bf8163074e0f52230c4250b9e309c1fc86430892155c28285410b6611845aa87aa88c3309c2ab85050cfa0b7433185410b7a16cc30b8bd1002e190c3c68163140a1a0c2bf8463095a243c20484611a55112617682ef002e1efc32184470e421e843d587af027612cc1b3866f13fa11dc4968cc0888f173c5e88446867b190c09d866f08ce11dc00b8ad9067a12cc00b86430dee1122223c0170f7e207442f803b0aa20d9c1be8163140a0e9c22386ed0ada13fc29945cf94a61eac2dcc03b176104f602980c5027a02142e78a770c2e10ec2b283c90b71173e30b843b0aca0f2417585b991921f92276c31f05b504f6062843b00a60214060831f0b7203ec09e82b10efe2d9435a413d954e10ec30b867d119213b43d8879315b61f2c61385050aae151401485050aae185c21d88c90bd6173c09e8a3889db185c21d88c905ca144c3d8886f108a20a434287930aa20d9c01d82e5002e0c9c09189fb086212b41e684ec8d6b33d43d845b9818a014c21d88d30b71198e2828557107516e630b843b119202143d8886f007615442188bb10d6a1e9a19dc0b1149d031633e831f0676005c062433b80a6021419d80fb05ca005c01786630b721ea2331c017005e0b94321861715b61f0c42b859f184e15843318d6b10a9198e218848180762d6219dc017005e0cec24085b997f230643ee4481802e00bc175838597f21f7219dc017005e133c3d4838505d60cec3ee4385802e00bc40c88350c86144c3428c1702c50cee00b802f0f5200ec30b819d184e1584464842517621e2c4ce88550bd6268a0cec017005e215a029c085033a0e143d9805310c604ec404886310d632a4431813b04e20a945f189af052611bc4384053833a0e143d98053010a0cec1b24385833a21ac042805300760e14431813b08722a945d880fb0f2a0cac11c8d96870b154c042803b08622ec43ca8495070a0b2421d861901f6193c43a887b10e20f1627c88fe870b05a43e6419d80a6021433e819d078a0e1404284310f5a005c152833b10ba12cc67682dd05ca03ec13889af052a219c0528c0c878b06740298085078a1f04240801708621efc17587d50e521f7c35e86630b7123f62d285e68f8323f460c843b0c321f0247ec43b0c320bac3e0c79b09f7304c3f243c5833a014c1e284fa8f7f190c56544fb810a13ec4d480c119da1eac3c682a5057a28fa27dc0850c8610c4575801705ca03ec27d833d103913ee13882dd086213ec3df813b15b21af42dc47bf8f56217c15289ae8d7b04dc2598c7489f71efc47b843107f2198c3e284fb176223f2331c54d06ce005c09d84b3164227f41d084d90b6a0f4c5f543c5833a014c21d8643010a186442184f90a9a23dc35e89a90cc603ec1e288fe8cc7186433146bd810a1f0417286bd01f51f0619d87a08d7b005c21887c1108613e41b3854d0d7a249e1e18532908710ec30c884310f62ea43d748438f62210c43745b985da0bbc321801700aa1c3c0b184b10b0e16e451586828f830cec39046bd899e18641fc88f709f62ec4331c7a717521af227dc54d09f223dc17682ef0c8600c401b8889155222fc331898e86770a944cc419d80a6021433e819d06760e163f08cbf18310cee1fc833b070a12066768c190fbd0e16321898114020bac24087df0a52)) (q (ReplayFast.packedGroup 6 0x144455429589322bf2028c05300a20a5443c86150d1603c40298051052a21e418f853f0ac60acc16b85a90d59158e02982950d1604bc33187e900a221e440082cb0f9e04bc2b1468b852a014c3cb853f00a221e416682d50cf21f3c029829510020b7c3f4805107f203043458123014e2fe4356cb5b10d91a2e0298563932221dc5d487b48a7f10ac1f3805300a20a5443c897312190a5602982dd052a25cc34d84ad002e158c09d842b07ce14fa2b1c42b07ce014c16e829512e61a6c25685ed0c2a005c02883f901821ad4091856302ee1004231868b120a029c0528577054a1bb45d48a350d5905de34d85ed02ee024408e82cb103602fc00682288d6b10ac02982dd052a25cc34d84ad07ce005c29fc0cd08360dac46f41778d3617b430a8271124634dc152817705961ba4114853f0d69158e1f380170856014c16e829512e61a6c256841d01621f7c6198563152e33844ec87e08ac717b430a8577143a19ea29ac49b05ad0d9642f894110c10a5602883f9018214d4305866106ca0b7c3f38b3908c60a540918562852b10ac02882dd018e029414a82a50df1158e2b180a68a6b14d4028868315f51be64be87b28ac72fe42b1453585ba014421583e70d061f9c1fc8875002e1a6c34c84ad0b66170420e8871014a0a5414d82a5031a1ecc374861710d613e42a785348def1fdc16f87de8de7168425189048ddb0a942218ba48dd31a6c374829a8d5b255c35685cc888f0e6c22346e996da06cc0bbc00d02ee184c22b83f68da3174c33d45bd87d21002223c00f0df10d9632a86610ffd014602980510ea6213441880170b7a192417082e307ce10ac62183a50c920d94336856f088d16f6029805105ba20042de87e904e21b4437d87b48da30a944ab8bf9052621cc237886c8b7b014c028801707ce10ac35c8c1f109a1d4c17380b1080211ac39e80c7097e04dc411436586ca0e82028c3f9018216f402886d10bfe307c4308ba90f561afc22186348da3014416e842b002e307c430869b0d3212b42e08bb306ce217a363c2390aa2269a1edc3db04aa23f235fc5611a410146028866101f60b8417185158c82198407d866d0cde11ec1328017158e0f9c21586bd11be310c2b785150d02111e53e8b0b070e04dc22346bd8856007a35cc10f1b3d1ad640d8093106d1ab602d82a518a231743634665820633e2028c05105ba16f434d8c33077712b41c887b107f2309c3ed86170776231c28285570a8a0a24309808f811e0fda1ddc35f10dd0e465fc836393b221a2028c2dd18661a6c34c84ad0b8216fc2158a1b08fa0d8c028835f0f210d8e007801106be1c4a028c2dd0d32170434d84ad00a20d7c3a4405187ae0b742de842b1436118c34c85c101820e4434d84ad07f213ec028866506c60eec2bf888b01f609c41af86fb0f5d19962158a1b08c616745fb83ba87231a6c26282a5175218141c845cf8ab627ca2dec2dd0b9e0b7c3428649116e19b43be857f18661cac3f286650cba2a5c1eb85bd095a13144ec835f0bea1f846d487e28ccb19943f24685983e1f7a341c26314991a061e085208b9f03ec33085cf05ba292c332c6990b821a6c256835f0fc5198e2158bae8beb09242b385e68b9f1f945338cb08b7b0f5c24c869d09e2171444245b980a20202290c3bf176513ee34d8699098a1fba22dc45b119d11862c68672879322dc2f98c92874329f425888cd08f6161c339438580e2222219ecab317990bbe0048726838f30f43ad419d85020a0c0cd819913a5041e23d838681eb0c9c1928127038d03ae25988b0818b03ac07a4053820e03140298085033a0cf407d82ef11560dce53b87de85df0a944a282ee867b185419e8ba9059a29dc37487de867b26a41668792833b067408380c500a6021421d8615182610ec5d282a5055329dc3f2419d820e03140298017005e021430a89a90f160b3407d82651382095a083c0c500a6021408382a901f60674311802f0f520cf41b983778c2a0b9219ec7b1033b06745508aa714ae1cba177caa110c1067630a867d05de067430a843b092604143f685970a2629cc1f884150a4618d2082c6090cae196408242ef8d7e0b9621d88c885531184172865b059a1fb428989a915d9041e0628053010a0aa407d867d002e00bc17781070f520cf41b9caa10f550cf6267843b09260f8c32b8659067a1b02083c107154a04ec54c82d515b61f1219ec3d7172a26ca083c4cf002e00bc32782a9067a10ec2498107064d0cf633380c1154e290c6a642ef955a005c0ce84930876193c35642eb8efa2d443c842a988c20aa4172c2cd0be90aa632d80c108760b343f68d2505960fc415485a10b26280a154c2cd0f621e4c3e5812f11450316029808505ba0b9417580fb018a0bbc32d8017005e0e141548431067a1f7c09d84b30fca2ef4579433d8cb6124c57987e48553005c01783850aca196c30a80c1054a09c416683c9052a0aa454c842512d90bbe042805305ca03ec062801705de196c30a82cd067a1584464859b15e60b2c2068cc90a4d0cf621887b10b721e4a154c61508761fb431a85a70b2e148445e8a0284af1f745d48856818b0b3417580c50b7a005c30a84fb08622a6412b8ba90679095e3f087d90e521f7c3be84b3019a00c406383a105521364055825706ee0dcc28d433d85d61f9419e886089f7) (q (ReplayFast.packedGroup 6 0x1f9c3db82dd01da1f842c487e50ace309c4a18c7b0fc503b63f2842f002e04ec2678c270dbe1f8c1b389fd06561f9c3db87d90e521f54395801f0fba08f411a80ed01f62dcc171844881db0b7433e82b30cc20bf434c869b01fa13240768805117a0b04284822883872f1c0b3c01f063e03040e1825f003e059c07d89c502ed059e00f816710b20eec4314167803e05dc00f812302ce1f0c3e28619092a10ec00b84ef109612b43e4843103d702c460641678cc20acc0b38a7704c6005c16e88610d3207ac2e0885d052a217a0f5c565003e214430c8cb10c6a12b42128c2701620a14210818d06ce156442f416794ee04dc093801f05ba0b9c1908cb10d3216cc0b386190876044c425854b0ace159425581eb12ca219a0f5c5650ace12ac2a5866d0be2317a0b3c8350e7617bc35d826301621b6c12d88530b120a141008c2b02ce07aa12dc4c51866159442b85c50b7e236c3c2825b0b3a209a225c9c501f50eee08983758ace21d214ac58918f50a36610885685131a642d98c5e8387007c18f80c10386097e3d487ab056226620e1c01f024205da0b5c7c30f9605ac3e241778fba1f7c3f2816b8ace044a090c0b118fd044e30c8b9a812713e462f408f8bae13aa028cad714ea164c3e5401f80a2007c029887680a3014c00f80510a7e2192028c01f00a6014430b86ac80a3007c029805107f20c7c5d48c270f6a2a442b0895b12fa048c097879702d621cc28289510a8215142e1828905160a3404786130126016408988a5052a122463e411388b21332049c561184e14142a085c312a21d540348093052a048422f8c7c8127158461385050a82170c3aa806912a2130c63e859d04be0cf2047c755011e01a404988a5052a114c63e409388ae1332047c0930226023a0b5c137024e00ec21584cf00a621343a9855106ce070c11b837480a3007c029805114ee1fa2061c82b0185007e0b5801f13b2084a0b5c16b16b6007c30b886882d7007c0b5861716b605da0b5c3bb16b6007c30b80170bfe0144410883d0e8a0f9c21580c308960c3c07d864904ca261c200846308d611f423d878f056e054c0b58575114a1bac256835f0a05112e00f86170bfe1a6c34c84ad0b820d7c43343bb803e185c02883ba87fb2aec3cd43cd8afe273a154ca770fc1084e30a861710d507f630a87e682ef307c42e413f832205b2061ca0d09f501c62d084bc803f007c09786b4803f01440bb801f11561e3200fc0c304260b340bb866707f2030407d86ed05aa0fe421580db002e1a0400f826500a204fc09d899b13c207ec191807107ce02ac05783a5186e08d411b8798827f0fe406d80510f8a1eac57188a3024e04fa0bbc213018607f40bb8463167105de029897307f20c7c060890502ee0b5c2d489d90f1d05de1878176827f099409f82b70572078c24141fd8186014c16684cf002e199c02880fb04ca07f4414884507ce10ac1e68b3883fb0b3407d8265093624142bf84cf002e199c5bb83e708562ce40fe83a50d020aa21e6c3a5055304fc2fe82b7057215d4225844e827f1944329813e844b33842cb89da842701441098a770ef9084e02980c312e6014418f8225079a128c24782a9042616fc5918c550d310f3602880c300a60aa45bb83bb94ee237c1a887e0867711c42864225833a0aa2109ca77152d067624d8905059a1bcc2c9819d13b605142608c330632171446a41e984c609943e8419d8936241416686f30b26276c26088b911a903d6315833a8187014406181e901ea21d400b874f00a2309c5d4837b0f6621c40ce82390a56228a0cec3f917521ecc55f8561007610ac1128b5881eb014425b40c387f203040ce80c319ee0fe460f8ba90f561afc31a8425183e1cfc41c881d00a2286c5848327064a11ac23d8127046208dc37388cd027a1914336857f0ade17842e080f510bd041e263869a81eb00ec2a8838107fa084a061c19d0186041c0288327024e0c9421b8a1b08d611ec61389570f6203d411b88c70aae14142a2828b186614541dd869a8187067408380c281eb1ec411b86cc818703d415286370c72152c2128051064e21bc50d8463002e0d9c1f3812306be107c25680c3079a13c2295c13708561a040e1c367007610dc26781270aa2070c0ca83748087010c0404107984e0dec5d480f58856005c083868101e9041e41287a10aa200ec59d40f580a20c9c09b8127064a10ac50d847b08d6005c35e83e701ea041c11b86e7119a1914336856f0806084e1a9898e820f005c35e87af11120d9c109820f020e14ea1bdc55b19ba18da1bac37d06fe0d3409e410794fa17c427c84ff0cde041c336419d833a0dd40288a770d090dd618f8375184e2ff42b385c10b9e32644a18be1111a181c0d489290bb20c621bac7e500a229da0cec05106ea1a1421b853f137e217c40e88390e7e098c13480ad0152067413080cd0332066c09b882f06a60dea1bac05100a6133c6148375024e29dc3ea87290fb21f8c21b83e706ce0d7c50388df074a2b3425f80ab06a6275c37f86fd0fae1bbc32285fc86f7101c23d813d070214ac1bd43759852014433187e3064610dc3ec8729099e014c1ba8acf06bd0dd61b383e7086e0d7c5038c35019a237c1d28acd015600dc1ba89d7097e1e7441146b580a20c9a0cec03700620672345c123122d158e18782928a7f) (ReplayFast.packedGroup 6 0x2a8a0f8c1770ec2204c38a816517521f4c13180170e62201c401842f096602c453b841d050a031c064821b05f60fbc09c8b6682ef1d844098567002e1cc440388170226304c5d4880d084a1f4c6138263016229dc1428b7d018e0b7410d86650f0204e44a1805501322044387871509f211640be87ba82e320345be87d282c71e7c3b0816305ca20320b1c0170e62201c40184391392247c53281290f02026438a8509030205c43dd8163102e349c208840b0a4e16740bb41638c86058c5028c2b0756119c268821e83a70e341cc85ae8387154c5a7419f84721ec20bdc4b118561f1a0bbca2714c105b608880be82d70434134410382060da2097c3c319a216ea085c00d02f6116c160410985ce08d419240fd803e02ac04080fd0f521ec430a86550cfa168c48287ed193a127436085bf164631542f640fd810202ac07e82d50c2a07dc08482a517f22ea44ab899910d21d2c422886f153210c40b580cd18fe0b7401b80af067e0864191410981fa0b5416581090fca0c843c941098c2a195433e85a30ace093c4828c9d0bc212742df89da81fb0b5407e801f0f1610940978baf0fba0a945fc895710a621540b580cd18fe0b7416c40fd974a076c48940818102042c07d80fd0ef204bc0b640fd8102042c07d87210f4a02ac0fb81090f5604ec21780fc824310243014109810205dc3d68109092a042c07d81090876186431a854b01021ecc0908649078a210a0bbc10908760204483416d88621c843d280ab03ee03f2085c0810242042c3d680170f620c3c33086990b6617043d78d1f1379042e0408121061e19843d9810901560b243bc87b1025e158434d8113095a042c3d541218102042418f80c10f360ac44cc8bc70f55020608480ed010204820b5cc7f014a05862378298824310c407d80ab03ee048409d80cd003a1aa407e41218c320a944508c208103042430c80ed054a22844cc80ab063e0304159866104e20c3c1868923135e25c4164809102c22a6440d81f1040e08242e689ff023a0a44264838d117a0f7c28881d3010103b609080ed01f602ac0fb843102d61ca43ec87df027603f20b5c0ed0895048607680fb0212186421d8c13138a1f92076c0ed0212048421d8a99084a19840b5877d0fce1f7c524810a82d72a645d741218212186460980ed02d604845e387e482432a6409087de82d7042430c863503b6266208cc13b175d042600f88590232007c3d480ab002e206439d883512ae2fe442a88530a9a0d9c27c8109025e049c09b878b059203ec3248265130e0fbc1f6833f0a66320410e86bb0d961a8c0748ac48213007c3d482a5086202ac39d883503ee042407d80fd81fa0c9a084c10912450466055801f0fba02c41c980fb0242007c0978cba821711e421784d48213029463f40fd85c60b841958385019903b616480aa80630d54018837c819713e42a68288815703f405580ed063e042c3bc812f01961ecc08487b10f5a195430c83e3184e10bc1bd80c70f5e227416b80a5067e09c44ef41098caa0c7c12f8cf10926122c360889d05ae17b434d857b0992046440d40cb82161ec433e80ab01fa042c07687790f321c843d087a504fa032c084843b0f55042e07e80ab01da186415286370a9626642188a9917f22ea44ab801f051a0f2c68b87cb10d213e41b380cd006e27f419f8533018e31ec10e80af0b06162c57a41098f32186469387ad0b120af207ec01f01561ea413e8531003e02ac3d487c317f2214c12d81c2819704bc06580fc818b042444740ab81561e6c3d88be5184e10c45fe87af06ce02c407a8421095a32c2055c10b01da007c1b680ab0f6e2df40b540ab825e185433e8655003e0c843ee87d50e521f643f281770ace304c2678017084a0eec3f08bb1006200dc06380ab015e115c16e8323046a2d7435786bb00aa099c27e87110d961b6422c87e3033e17042ec816d0d2e13240f281f9088a031222cc54d06ce31ec644853288af17b44a085b30fc6112627c854d17450eee67886550cfa166c0b38c9d1a390db630a877d0f26304c2128017016229dc16e8cb1128212b46c68420864304bc0904229814a09a2085c4ed01db007c076810b04521ea4250825f03150af663d87af184e0dea12fc67d16ee1ec2114c61504fa0a945fc8ba9170a18545d68655003e095c250867b0afe21a463d83ca8217042c060801f01da1e6415287c3057a0264372410b81da09f433e82290f661e94390810b0f5a162412f810b0f5a162400f87a90226152c4b2410b803e1ea439087a10f4a09f433e83210f62158408987ab0276032e195810b01950c863d887210f4a007c3d4827d0cfa1584089825f81fa1eaa114c0ed003e0a941148bf904b6186445084ab10e9096e42c858910a508a60768229054a1864450899904fa19f406082bd147e21d43a5884501fb222c07e422981da007c5fc88530387007c4ab8c7b10a9042e2c6858504ca192411e82350cde119c07f88cc819716342c2842f0276005c11e823516ae136419382fd021610841b680ca81fb2aac217813b002e08f411a83270cda2f6417e85f31b3d03b600f80ed0caa185433380f1063e03f43cd8769059a19ec2bf81c30fc21f946138c7b0fc625042e085d9063208ac5f041c382ce1f9207ec0fd01d9059e32a8af281fb0b3422540ed82ce04ec0e1879b064e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb5a112c2250ad10f8e29a8904844b03dc42f859703b608921e2c86f00a621cc32a80f710be1f2406185a30fda21542208d2707890c1611785d08187030c3d78771060a204415580f710be0f8c4cc885487c7030c3d78771060a20441558bf50789030e061877101ee217c01d83e310aa2c0420487e287c71dc406183e310dd1026186877087c72aec01d88670ac2327c60e87e2861b10c44fb40c38ee203dc42f8811003e2154061849514ba1e42061c0c302462f6c3b840c38ee2204400f885501ee217c029843b10e6030c07b885f13660c32061c81100a621cc07b885f0ee2007c42a843b036e266415884310ee200ec07b885f0e92033409180c310dd0f7e058892e87ab1954183869a879701bc1bf43bb855e2fd2170c2e305c2245447a43a982ae0354475420582622eba07bc86f040a0ea43d783bb0f2203dc408891f132a1dc44dc8854877703dc40882d310e203dc4088d23040a0ea469e87ae875303dc40882ab040a251445088710c3227ac42a43858c2e15845454205840a1e441c2885501ee20441698871058a33643fd4385840a1e4404d88670ac203dc408861f15161f8c3b882d9087223743d7420590ce03dc40882050f5e0b66155895a840b08146528854840b03dc40885610266247c3b84133855a149207bc05310e60e143c881350752215416c87af01ee219c6938425087e25ec3b840f7899e014c43983a910aa0b643d783850f2204d44e4877111521f8c68f8619108220943a380f70f920eec43883270962136c500813316e20b9c46640f7826a08e41028903038a06fc19180390066086c1748c05119a11a407280f6877721cc32a85a3120a327424e8d1b18ad0ea61c28ca50f210e161c287fb077621c41d48cd910a90eee1dd83a910aa014c43986150caa1bcc1e28af30b362f3424785071a190f164ec886687770ea442a85610796219c3d7843314fd0ea604d805310e60b643d78bd10ee10e161c2809b00a621cc1c282d90f5e1dc416485b10f910b660db89b505b10e1642a801f0ee20b34438847308660e143d782af17ea262c433439387ce0ffa1c2c855003e1dc416688711772219c1b6c95b01ba349a136c47309a5038e071826c86d306ec064433d8b263432190c59703b63432186c65f0cba3432182c05301fa21ca16cc0fd0ee10afe33783d50cd908364988c6483cb14f42b441d1855a083415f89b903a2256c42941d1855a079442d82d9060e2d1c61382e503a20c0c5ff8a3d028e055c61f85c517f50c0e1568b470c7a2d4c06a80bd127e0ce2172c55b0b82255216cc7a90fba098c61388af17fa21520f2c7a903ca1f7416c855b1b610b6613182ad184e22bc42a86370c022eea0f2c2ad05b218546ad89d116d2214421284b303ca0b4442a85b510a212cc3d4873b106a1f0c163813f0fe9079600b868d0c9e0b1c3fa413f84ca0d9c27c8553002e0af40f2813e85b3216465988590cfa094c16c82cf055a33b4428844102b6252c19c8a2307ba285216cc253055a286419c82cf06060c1425388db08820f7464842bf9372215a106c2bf13720ab442b82590ace328c61382d919ae17942f083e100b62f4c01e818d1232083417288530b5e0cfc4a8885485cb231c5fc81b485b3328c42885b305b20ab42b38259188a273461f85c102ae1d9419c42d99b16216a15fc2ad0c2a26d44508856857b146c1a783551632106a148c65d0b910a361cd8011001e0d0c1a38414840b162c10283a90a3d099e11c8ab684bf193c370425b8b82318a11ac4b50841089e30a85610776349a105c3670aa2005c0cb8263192e02dc29b853913ba2c9c27f812e81330d9c2a8819704c6005c45782850a6e257417d82f9016a14043534037811a204c04c880f0ac2185c01b8d2701ba18da01bc20b0fa600dc406880b133e1d82105c0371026026440785610c2e256c31a82a70885026604c820a843f1924505421d831a1a6416e82608433186431b420b93b2202a01bc08d101600dc4ec880e840f0d9c218803b002e153427c80cd0a6603241be837f015e0d3c03a8b27027900de01b808d101500de4098617099e1cc440383f907ce10a41038ca31752005c3b080a30fa602c40788263183a2ebc53b80370d722c140a042078f3e204c61382070fa62eac4088b510ec208262208d26840f0fe440985610c2e25e404f800d040e14140c2859f04160cf2103c61712f21d843cf88110aa200ec214868b12f906260ef824f0311076e0ed8b99186507ce2458d2883e3197c4a641db898223520c3c619175105de40d8c951a6d05c6029885b003e1dda0b1c2bf044e07ca046c813011a05c404c880f0ac218640b18815041205dc32b86591a5615520bbc2090c0e195432b8659139629420b8c099101e10fc69340998c320234289818b030e081c3cf408d9aaa023204bc43f1749023630c808d17362032046c08d012e00340bf880f0c3207c204bc2af0a49023638a8099011a205416d818304160834407881301321e0404b8619002e159c0bb8a53101a178443d85b308922042046c7150c32086404c8781012e1d8404681cd03b62e9421d8a9d02e1086604c8781012e1d8431a863708760a940b842098b3619ec20788c8840f081c04e8813087e22a451d87d30ae62042103c1f70e62201c04d87610aa600ec0e281c1041e10c42c741f98aba) (ReplayFast.packedGroup 6 0xca24dc5570065123629487648913157401944838abe00ca0d9c529036511ee29485cc836b14a40da446b8a9200ca234c5470065117e2a1803288b3151401944498a8200ca208c5c10065102e2948510878b142c019433d8a0a00ca189c5290ba10b06441803283eb156c0194189918e00ca075c00b001203ac3a681890e460b040fa840a85df112420841f581d6002c013802511de0f8c17740eb81d61d32077c02b005226aa075c07100ae018402f8313078a030400580090e720e3c1c6827d005600a40c485a50e460cf40fa874917fa156c3aa854500a603ac59b86070c1e1ccc16e80ef110d0f1600580090e721c6c1e2871f07ce1d3421983130b4216743a88d110e890f16038862b1372034c1e2874c88af06243a6431386261d32225c00b0012014c07e8700889310ec222c619055618e2208c00b00121c7c0a78733181e15944ec8744829f002c004871f004a009c00f871b055e03840a780a0881f0b7445a440980e209f45a88da90e910f8e01d830d00e10c4e1f1818908121c8a0c4c00b00120c4c0c4840b8e2a014c3aa44098a9600ac01485510aa61d245bc874487c7018402f805707c6102446d840b00661d54029873306261c8c038840f026615842b98744881f1d54029873306261c8c19e80328817015c030805f0812236c30c83e30eaa014c39983130e46002c0388a3b1372109446e82ee88130f8c3aa80530e660c4c391800b005600a420487490ab61514300850514b61d141568abb05dd10261f1875500a61ccc1c780610a521744189872300e2065c2b98cb514f61d121f1c07104fa00ac0c4872317fa00cc1e283e3055a256c1d5874487c7002c0c4872300e200ac13e8bfd0066027c17743c5805601c413e818917fa00cc39182c10016002438a838d00e2017c13184c9196222ba19ec07100162d441774189805200940058009036e159c189871501fa1c6c157895b03110c4e2b38029004a0aac46b42c18582349c3a2802b118600cc18983ab0e46002c0048715067a03f4157871a875715cc038433d8582349c3a2800b001226644ec871e862701c4012800b004e23bc1778b510e460b6e15589e8858301c401480250016002421d84410e3e0bbc00f8733058200cc5a88723055609642b381de858301c413e802b0b9e2ff4300822585562282104c3e7085221fa0c7c46b0b79044e2d9869c81ef123424f839a813f00ec51b408f85820b0c0fa40718e56002c0048071011e1c0418382a1168d023e04780f70c9e01c439580290016009c0048b0105421ce414c82dd1249023e038818f013d01c600580090e2a014c04f800b00121c0432a87150e56018402f80570c2a023c15382a505de1c8c00f88db00e21ce409d832713220b7437286990e9a168c2df867b193a12741cd407180ae018402f801f11b6002c00487010caa044c038874c811f027c30a872b00c2017c02b82090e82023c4cc88da8413002c00487150e9a1cac013802905320b7404f800b001218545d4872314ae1b9416a8adf0e0d063e1698a22811f00a4005802712f20bbc00f873305420c1c14c407189261874482843b00e2023c2c9839a813f1d440c7873304121ccc395802700520a64183875505ba03dc324806100be015c0058009013e236c58089250e71027e012802700120fe45a4809f11de1d02104c2a10e5506762b68532831f002c00480530e02063c1778751010203dc324800b05de19b433783ab17a21d0402b806100be007c46d81130a962b4c5848ad10e82002c177873700361d3409e887b00660d9c2188b0e831f1d4407b872b0052002c0138009054e0a5c30289790e72018402f8057001600244f38cd90e0e026c46d40f78e56018402f8057110e009c0148d370eaa002c004827105360bfc029871481871dcc3d88b510fc900ce0198811018603dc156818f10ce1dfc437418f867a00cc40889b9018503fe08e804081ef030c07b844110bd00ce019820910cd00ce0198871033a1fec3248265018621043a3822505b61ebc68f89650b0222a407f8ad10fc60b7c1928261056e063c36b42db844a26d4061422590aa030c07b885f044a328c4374225806621c40ce87fb0c92099442088250e8e1ebc68f80ff15a2360c1d0419d844a030c07b885f10de328c330886f01ee217c061819d029e00cc43887490412219c2208d1f1502284c231882b125213ea104c86f018603dc104885e833b0f1418f803305b6030c07b885f0e92014c2208873062624a443780f710be030c0ac8749048a0f740ce882b143e1a542608a2d1a190f1606180f710be1d2443780530882328c69388730f5e219c33084fb18661a640ac85bf105634342488855085229fa19ec9d910a907c621483c8833b056449e408f890a07c4260808e806706740198ca686430fc43164033806603dc42f84930c3a030c21e819d0cb6014c4da811310e61fb4190862d0ad20fc4038833c864303dc42f822719c20c82019c19d0cb6030c07b885f10aa014c220861512f22e9448987e3055e152c3d78239037e063c0e280330852030c07b885f08822e9415787af0c2a21cc42088250e8e29fc4338d2719c2076c686856b0b2e19ec2318a710b7a101c1a6889483b70e640ed422580a621ca0cec3c503ee0c7c06180f710be014c220861512f22e94439889f12260abc1f18225033a)) (q (ReplayFast.packedGroup 6 0x219430a83510aa6147c28d857f0bee072448240478776011a13bc0ab10a2006400f876d10c6185413b885d07161eac1578395914221821c5c01f0eda005c017886507160a9c5c28ba50a9610941f38351126a21840f081f4871706dc3ef8a0910c20dce61384fc84ef214400f876d027e0eec3d582391ada0a9c3ef8209832e320a09fc33d0312126c61382a7055e155200cc0ab10a2218c406801910ca04fc15682091ada2172104c2ad0c2a18dc1a8820908c624142bf8968827f218c055801910ca1db444f880d10a2185434187df08862da200cc8510032011e4ec885c803320340328851008e203430a82770eda0b4416986790f8a1e3409f833d003109de42882ad0312118c39f883908520f9c3278265002e17f41af83ff14e212e4510404786e6203430a82c701f6181c32c86571a660b442d382d30f8a1e3400cc80d00321db41568d6c803320341e387ab103a20e421b803b027e2bdc0c4849b1a32149c52a834b008e0062055c86304ee02aa1b9caf310c109de029880d06e626e413b876c86e7014c40682c701f626e43b6805310c215141ef8d1886cb0bd403243498556140a13bc053101a04fc42e886104ee1eac155894484ef1cfc41c8206827f20341e387ab0076257468c8d6c8157218c43282770eda02ac16a82d1101a03f454c8bda8197309c26140ab90ca218c13b834901f61db444f87c5019620340558239156e0e2c42e40cb8eda032c1b9869a819712b430a876d06e61cfc41c838b10ba032c5458b690a9610941ca87ab120604fc1b2439597522182065c6150fbe0e543d582ab0196140a1cac5ed0b6615e41b2438b844e21821b9c2dd060e0dca1a4c2c7101a219413b876d01fa218416582270f8a099c42e4277937210fc4da88a9101a1eac3ef83490f8a08e44308277097a258c42e434991521f7c4da87ab1372203421f82cb0dee10621a3c1b705560abc409877300a603f443b434385560fe40528343084a10fc21d877310c202bc05883470fca152c2b2848311d621a4313836706920e2c43a839510ee0c1c50785ed095a16cc4d0439589f21acc3fe836709660bdc4fe85370a6606342da8299010201ac57a834f0a350bde32782f70b6e1a321c5c79305561acc3fe89e710c10d2643482d310ea0b3c3e584ab18f50d1e05887e50c322a2a1a1c44510ad0bbe0fb85ac849312742458af0801300241d44247801217d2122c0091451082e00486d482af00240ab41af8012091a02ec00900b9053e004850c822b002408a414380122ffa07bc009028503be00481ae81d7002412440c780120d0a04ec009068d02060048a1480f7002403d407180122832034c00912510186004891c80bf00241224057801224ea019c009127d00ae004848c80530024034402782de06ca012c01f0e3e009c39a861d0182014c380802509420272013c667003e1c7c0298701010200a401380090052014c380801f0e3e1864060834706920e2c1ca8397051a027423184950e7204ec47a87f3106e031c05887168053002400f871f0c3203041c58395072e1094146809d092a10bc39c402580120e2c1ca8397004a1c5400f80fd0e3e0a3421280278876262439c40258182342a00dc5c506121a72005c47d1271002622b800b0012009c37a807104fa00ac009801b0e6a00943808227005213f2012c00b0012009c0298715004a26e4393402986ce2a0c3824025801600241f1401b8012002c00980270dea009439c80eb00e2017c0158029003619f426580330e4e2d4459b851101f60e6c529870701ee350a019c00b0012009439c809b14a61c1a00dc0090016004c01986f5004a1ce4038827d0056006c07787008067002c0048025085a1ce2013c05700c2017c46d8009001600cc393802700e20ab400b802501a61c5402986f50e7209f4015801b0866004c077c20b09f9009e013800b00121c54005800900a61c0437a807104fa00ac07784fd002503be005800907561c144ad8012804f002c00480250e72015c030805f11b610cc02b806100be236c005800907ce009439c8401144611cc01340338016002402b806100be236c37a803315761c12019c0090016102437a402785a61cd2012c00b00120094220872700ae018402f843b11b60f9c0388a9b17ba00ca012c00b001200940db80270e2a112c0a789b50e4d009e177802580160024013802501de23bc39383e387c61bd2077c00b00121bd400580090026002c004871500a61c040158d2709f60eac38240338e8a03bc01941db8a52076a182c5290609096e12d80328ad3296c01941778a5205da0fcc1f900650b96172803286f70dec01942eb8a520baa2afc5cf006515764a880328ab728ec01945598a521b222abc8c1006515565db80328a9336a40194547975600ca2a2cd5b0065150e2948aee8a8314a468f453f8a5234521a2c345006514f629488e68a7714a469d4331866200ca29accdd006514c62f58032848f091c019452b99d600ca28ac5291929144661780328a1b3164019450b92ae00ca284cbf30065141e4a180328a0b25040194503975a00ca280c5d9006513f65fe803289f7230c01944ed97ae00ca268c5291395133636f8032835f06bc01944c7903e00ca261c8f9006512f65208032896f27c401944a791a600ca0d4c1a90065128e2e58032893f171c01941ab8356) (ReplayFast.packedGroup 6 0x6221dc4e3003110662708018881b139c00c440989d200621ecc3d900310f761ee801887af139400c43d189be00621e1c4c500310f062608018877f0f5c00c43bd892200621cbc49900310e5624b80188717125400c415382a600621bbc4dd003109b621e8018843b124c00c420d888200620aac43b0031053e0aa801881db181c0d485010051024e0a7876701da1e94049821d100e00ec10682b1077e0ef4136883d0aa610c41bf426d80a6213424d8c270a6a211210ec20d0542053c3b387d907820efc00b8431173908360a7876701da1e940498189107a083431b8619157620d2106c09303ea21120a7c093077e0ef40a7820d10922e142a5849b174a20f4453842512b220d2106c14f012621140fa8525106a076c4268053100e33345f7801883b7309c16c41ad83ea156c20885ff043a13b20a7c2ad100e014c42682a701da024c1b9884481db024c24180ed10922e141578767036e0aac403805301fa2132076c1b70cce053c15782ab054a1d9c403805301da21320a7c0930906005c31e8503084a186434088348127024c0a785611089053e00b814f1079024e04981ad03b620f430b863507820ef4212843f088220d4136801883b7005c0a740938ece024c00c81db100e04ec1e083bd087213620edc09300321d9c0d683bf077a076c3d284390419076e1c581db06ee20d21c5c56710890dde30c844483b7006421c83c1077a09b2049c76703b6024c30c8617106a20f421b839483b70f0421d835f1069024e0ed8b690fb20f0c1bb8c0f0aca152c049883c86ef1d9c5a887a483b71d9c4038053109a03f42188376835b076c0d684310ecd06b60ed84251092185431a884903b610941c581ad0f490e2e1cb88490a960efc00b83c30c2a25e41c5439783b610b400c4395877e0ef42a6895883b7076c1ca8834829f13e42a6814e872b0f0400b852087171f640cb853886ef0efc1de820d807615441bf42078ace18fa0edc8490c2a081c00c843b0926083442689050afe076c41e88970f4a304c42241db892610ec30a837719e202ac0ed828c841b10ec0298807058e2c043f887d919be065c3d282ab1749081e1e086a907860efc00b89a1109218542a58635087e1d9c098813b0f0e0b4c403414f877e249a06ec7cb1a4e1f1a069c61911922ddc2b0849d091610344a38c7c808f14d42844019808e218400c820d0f5618640fa86370ab6109406e8c270eda00ec06680c901621f7c68c8531147e2a62023c86101a6158400c861f008e167c10687ab029e109421f84810ed9053e4308d2701a7217410687ab003220e439f85730fbe22a4103876c803321841cb80190f1a21440238d85072a203410687ab0566034c0a782a70715053e10687ab12b619fc42e40d3808e07dc59f8017041a034c0a7837b86e6309c1bd414f83ea18040a743978032214402381f70eda007c1e8401990a2006423e8397041a1eac693885d0aa60e5c6938b8d10b90f4659f880c872b2cf4023420d841a20341558395084a0f421cac019041a203415584090f1a0f2442886190729041e32f81068813011c10682cf1019083643080470306083442e4007800e16ea1d4c0bb1245083600b831f07521db406982af1142159c4da860110a22ed40a741c383660a4a023c1c3008e1f7c3e2820d10c10b662b486010abd0836454885100320a9c4ad885d0b120d4463d850b14da1eaa104c2710ac5070e3e2804710c21f7c3b681c317f2256c3d58d1900a608e44328c27007613342a881c483871f7c0e1801910ba16243b682090f5631ec285420990ba00ec6908619151605a440641c38032158442e856703ea34d43d540478f8a10244308019008e1eac0e1820d0ac207d469a885c8387011c3d581c305ba09f400b880d01a61bdc11c866104120f8a106c019008e1eac0e182dd04c6005c18f82ad026618f44288425184e0f9c649878d12660b1419c87f70462192417a84190bfa219442e84f709f2157a023c1c30ace0abc31e843f008e21420e1c76d0386158410683a905b22032106c263002e1eac3b6803b12ba0cf461380b10e1611620e1c76d05ba006442e8589041a1eac69a81f50aa6070c01d8c2709ee07041d5c18d08b1083600c83a90ace203415582590c7a0ce421281230756214400580cd0f1a00b410680f68757186463d83aa888b0aac31b44198c2e203415686370312152c4b0440984c609f43e2840900a6219443084190f5622bc1b9441980320ea42b3876d07760abc453885d0c6e21442c486010a86053a204c7c500322034204885d0b12111463d880d055609840c68483083111163e2840910ba00643d58d35088a07d4430444584c2063453b876d08870ab420cc6370c020a5a204c26304c206341e387ab115e126c19e845f0812219420888608813098c457849b04c2063419e845f0b66005c470801887c7104434c43df817a01021d5c56910c10ea60298865073706dc07e42c188221a5a083c061020e00a214bcc2708b109de1a5851e84bf104424482218d321a5c2f0807f023e01a41108071063106ae0d5834505820a5c0168a9e8393020419c40ab8c36165c482402f802e097a00cc0ab10a2218c30a8017003200bc00f88650eda09dc3e280470f56072442e85a9059604fc482846307160a9c5d28397884a26121c5c7df0dee22d20e4c017005e))) (q (q (ReplayFast.packedGroup 6 0xb742a884250bfe045c34c84ad0b660ade1b38226843f096415589cd187e045410f876b03a20b74371421f813e0aac5c288590c7a109412c89cd187e04540e982b70f860b3c3c584790262087c1838baf0fb9087e02c82ab04b20ce4161807d0fea087c12342b784b2273461f82ab022a01ac04f8b8510b20f1c42981d303ee162410a833900ee239210ac0170e76206416e8301060e1fd43ee81e90c922c0c1418261056e19c4054821508f2119c23b850885230a843ee82ab07d5027e2a5856703ea1ea414882ad05421dac04f87dc8523158442985670f5207d4197829102ae074416e8339028615cc3ee429185221f0c2b088530ace1ea40fa81d315862e94178439d828628f2197c2910f86158442985670f5207d42e283090bda0bc669a88588523159c3d481f503a6094c1488063003630fc15cc65f09010a46148812302ae27243b54291890e0ce420787dc83a7074c32f865d0f0a0efc15c82f1065e1f0c12982910bc605743478691003218cc19c42f18572074c32f865d0f0a0efc4e687a90bfe2a2c31b85df0fba0ab41ef84108573074c4e687a90cbe19743c286070afe16744298c27112e157a0e9cc3f098a074c1e0839d0f860cbc22741d3987e131434d869705e201842ea81d302ba0ae2262c4c50d360b0416e806106160c1c0e883dd0fba1dac1238b510f5113161e18033005205741ee84870bc6091c3ee84110d2a1ea419c82ad07bd113e61f81f70afe074c17883c3006600a40ae83dd0bca10442df86950f0a0ce42ce82ab10a6225c3d442f18d362c8c34b80610f0a17540ae83b908bd074e17881d307820e144ad83c705821f741f5c2ad0f520f7e5a8876a85e3195417882d10b42164c3e18785065e0f040b98b84865f0cbc42c865505e2174c2d085930d2e0f043c2432f8ac2214c14a81f485e3185432a8905072a11043c285bf16461a641e8832f0bc50ae622f844110b2118c2bf8cc505710a4603082f105861fd416888590c920a4401483c307d6117c1ef846314150fae030829100520f0c66983bf18621e121efc061052200a41e1825305e20ce42f3863300310a4612985c500360f041ce85e3077e0a443c2439d8b4a16543c242f184a6052c01485c500360f041eb8a1f0bc616943c240eb87861a5407585e484a3083431e424d849a0aac2f28cd707c201f4161825085730b0c3fa416f80b20f7a0a8c87702a221dc069886d04ce00ec30a881702de0b4c2128155109e1e5a0a8c89f0076030442d81711576205c436838502a2155a0b7c81710ee2da42ad815192ba1fa2082c3bd087a2a5a073c01704ca2c0c4cf89c10cc63074178806f0281029e30d86670c0e190432d86570cb2227c082867500a603ec0538183078e1594264880b10061eec0a88b8504ca0e741a582a5055e18d43e98761084a0b5c17a826901e202b415b82b90806101c0f383e907d6113c367850c814f041405384cb020a19d444f80531016195c32c87850c0e05444d683af066a179c42b40a7913e014c01b82d1014d038e1068638814f195c32c8d2d030a19d4303861b014e031c2938555093615842a5889f0cb603ec32a860b0c0e186c16980e302de0ab415080e7092b1c643b181e381321d720b7c0e70c721dcc266820c81cf00ec0e0818d0989038e2b087b0814f227c029865b01f6099400b86570cb234b41ce864102ca029c3cf87990e421e84169877902de0ab415087590f3610dc17a8b0301c6039c15b81e303ce150c274812d186905be4ad87b0814f195c32c8d2d030a155433a8105113e0b4c0b7865b01f6195430586070c36199c262849509360ab40a883b5014d13162688b35098a1f9415088ca898b014c262820d194a1e4a2aac89f057f014c01b409381260afa170c09305c1026604980988343024c0d0444f8126113a0d2c0930349150e04988948743024c1d0435d81260d7209ec093027914be049852e8a6b024c444452981261a22290c0930c950cce04983328a23024c636450d81262a22284c093186d13f60498bca89eb024c5c8424181260902279c093162113c60498b188977024c25d404d81260132277c09316b9050604981408093024c02444ed812623321c3c093070d13ae0498abc89d3024c58544e781261a82272c0930ddd138e04986f089c3024c35744df81261aea02ac09300a913760498a4689b3024c35544cf8126295219bc09313ad0bf604982fc814f0cdc05344cd86ce109a0c2c00d030913164b38639055a1f4a142ccdf050a02c43af4105898a227c0298105011913260298a50898b195c32c8d2b0c0e159433a8150820b195c32c8d2b098a15842b284c90f62041448f82d30f25041630d821d02aa0412265c56110ad132632c86571a5613142b089b90ee5131632c86570c0e05442d385a91a59130e3ad801f0f7513060a5802889730ef422244a5877e0ef4225449988ae01f422544978baa1a5a24ac49b0c6d0af604982bc83c3189c0f041ab891206aa17bc62705ed124e01086d2844f189c4d040d3844e034a248c62719f9123631186c4890f0a8451e415f899e057a242c4cf09490f8626783e08903133c264401989e6006222fc4f10031115e2778018889713ac00c444589ea00620acc159003105760ae8018828b051400c4149829200620a5c14b003111062438018887b121400c415b82b6) (ReplayFast.packedGroup 6 0x24448243318c2a0a9c31b854b0a7e0d9c26687cf12e61f2c4ad87c709f20a8e4a7835e81df1d6c0d6861503961f0c0b1879906621f3c4b982a30f8e19fc048867b01de11041ca88d88547072c3e1875b041a06b43e78ba5055a1eec30a805d0f6e058c3cc82a3027d0cc63ad820d035a014c5d387ba85470a8c45a422d860e1a6c34e860b0cba11ec1168292854732c4256835e835b072c3e187cd0eb61f2c0d682a30f6e083423983e7084a0a9c4ad820a85471d6c0d687cd03961f0c1068473084a058c3cc872504fa0a8c0cb83670aa20c861c98353069a18ac59289fd0a6e02d419b42a383961f0c1f384730eb6058c2a4820b9aa60ffa0d6c7cb03961f0c3ad81630f32082c30b87c705461edc19081f50c7a0ab43dd8053035a1f3a190c6170cfe1f1a151c2a70c7a0a3e5da81f484171f2c2ad81cb0f8618d469380dd0a96354c48d41cb8eb6186421f81cb0f96156c2b087c711521edc0b185730f31075e2458659064107362458948839710fc423416382c6159c3e54163855e2e1415782510f9a072c0b187bb039a04cc3e141cd8a2611cc6a984330725058e02981630f9d072e1dd87c682c70abc0b181db0f95058e1dd87c7136a2ed43e1415d8cee02443cc815d1a0a1f1a0aec50306920abc3dd875b0143014c1cd87ce812319dc2bf816301420c7c0ae875b012205e60fa87ca812318d40488ab882bb1f1c156815d12d22e12050c7c70afe1eec02987cf0142154c28f8d530f8610fc25e87ca81431f1c2bf875b0aa600ec28c87cb038213dc0c680a082c72efc3e3415d855a229c6a987c281df19e432b83990662127c2638697023e058c0bc800d096e077410e83f681af0c1c47682b90d3903460e68c3b0015033e06784c10671033e0ae8338817b23d407d40bb8bca179c2bb8304814310442954095874a2b342728c0a80bb08344b34013869e162c28b40098546004c05e80950012035c05080ef00ba121c29e843f084a02945ea885681430174105828f0671025600980a1019e0252050c0d1002502561518013017a017404a82ff051e077c2b3801301760a8c4da8b890c72028430a82cf06f2276442b40e193b22162009c2a311d6055c0e580e1084a072c21f80130419072e15181cb007a020414c401391d6055c0eb82a301de004c12c83850ace00fc4a281df031a0d1419f886c868b0cfc6cd40138026215a0ebc307090e075c5a94013854623c40098b9f0f250256151833911260172009c095002507762288480835f26543ca40ef835e00f40ee834501dd06be24181ae86f321ac3fc87c70956222a197c3a707460de20a4c159029200a204ec3f301390c6e02989728303060418d407384d2098405b8325064e083c039853486270fbc05a841c8603056c19c42f182aa21e444f821d0c3a144c17888770c6a176c33d42f182aa0874316844508960fc45c942e3902e0aac645415182a2227c30a867b09420b4c42d881702e21e8c4648635097a2a3c43641518b26054417887b482a30b8c44f82d50f9e2ddc436861502a219ec3bb82d30afe1e8c44b855a85e30b344bb880104ca0bc442d8187136a1fa44e1877685e30c7c00f8777055e18543d1863885c7123c6c7429f8352244214ac61d043a19ea148c29110b2227c14a429190b60a443fa8661052b1f7442d8579116622d2148c64909f2225c2c38581053a153c27c873b19020a1619f819109e1095e34c83dd00e1092e2df8b230786052a10fc153005108560d28cbc83a70e5433d41a785c62dba0a5c05f0bc5027e0a5815d005100fe01f82ad05420aac3b587dd0f522d4401f82a105561ea4156876b013e349c429803b0aa6070401f82a105560ab43b5809f03ea18d430080d5831a0a5a04fc7dd0f52024621288dc811f098c64b403f802e027c42d803f03ea06242b488530c0218142ff80d504a2309c3b5855d08b211240c6822d034e1fd40478b410fb9023e17f86b30a62024404741a78ed6005c1598265050a1f7428587a90076154c0e040d5813e216c01f81890a8a2164529878b10a623dc599403f813e216c01f81d105ba03543ee82f50fea0b143c581a706720b1c6cc815a834f00fc06a87dd034e1ea42a8823112c1035601f81a703a20b7406a8033049602f414f8161853209cc0d940d5807e0e1442981d105ba027c42d833902b605343c58a5310b218545b480d502c1069e0e882dd04b2159c37186c3067218f4128802901be24c466b83e10bc900fe01f81a703a61ea20d3c2dd013e216c12c8567067218f409182150fba095c5a986050c2a04441498859034e03dc014878b14a6057210ac425175e1daa01fc1d30f52159c12c876b013e29dc3ee803f042a17942f38577062508562b3863d04b22b0c0e4c3dd081207220e9c76b0076074c3c582d3059e21643e1895d0fba0e1414a885283a71dac01d855110320d9c5a884310fba0e14429837d067e03341aa8195032204b427780c8813f087c3d48291060e1f7404f85b3082215e4429832d12b5027e148806104ba01ac178876b013e074c2f0857f0602185410a88588603027c178830103a50a46178809f03a60a442ff8301958618d2148c30105220f8a180c2f1043e1ea404f863712b6045c30285ff10a630fc1f186990b6615e43ee8b530526047456081b285e3087c3d4809f055a07440ed863d0c6e)) (q (ReplayFast.packedGroup 6 0xa84155875d0eb20bd40fc88b50ab507e63ac80530ec205543b589d903f215243b741cf81d61ddc0298761058e1d7c0e7842502aa1dac4ad898d0edd073e30a8569040e2da40e78758842b18740e641f9839e0e1416a41cf966a1d72075c0eb039e0e544a9840d1225073e32a8af30ede073c2d0859318a60f04160857f03f2112c0aa89cf0ed507e62d0859318a60f0432a8496839f185448240eb81d6195430a89050b42164c2e98c5307821a5a075c463043a25d43b540cb8822122406582c11646181c32f8c5303f2073c66b40cb89121a4c07583c104be0ecc0658c5282cf01c418b86550b4608541ee829504ae052c3b5841105aa059c1cac44107290b565da876e842b08543b785a30caa19f430a890505aa1d5c4ca876b03e6327406e447b83e60f6e1a8876a842b0c1c038867d02ce186c16a87570ac22ea406983db0eb21dac10a8484872b0e546294375863e10b41ba43ad846208e42f383838b3e01aa1bac76115be11e409a8375095a13521bac0530eee0b7423c869b0c8219ba145c3e70802324c2318af30ee908561cc8b85014e06dc15883150516085465283c108821a5c579847a86d31594561891285db14340fd835909d10436503810d0129085e30e849d120906ee0db827d032e0bb42a482170376154c60e8852867b00fc42b42ed8c32085c2a58635084a02c41b442c9857e21da14bc86d00a6203a10bc217032e09f40db854919c5085e0ff8217006e014c3bb87a31a4e154c4364217831a065c2a58443052e0cf42a9876e842b0cf414b420185aa01aa0ffc1ff032e09f40db854883ff065c13e81b706e6338a025cc2705c90076164806a802b007c3b7400598560852001c00304722aac5a283251702042410d821705da06fc0ff82010aa200541d6858500961ac435b80050faa1d8c4148831054e076a002c4e70c8e024a001c239168a014c192832b0256007426f86db00060ccc5c08c2b06ea0bf400282158126191c10a84f4800b137c36d8005070613f44904375802e19241328374800700740018001002a248461582e0896f005c3248375958e0b820f0c1e10f660cc63f38053102a186421c8375096d07860fb87b300a6205430c82a116d20cdc19881e1123e1e52198c053102a309c3d98875070a0cc43f341e180d610fc3ba803b084a18643a7886b0aa60dd425b87e710ea15a41628367067e03ec1be81910c9e0d541a7889703c2160c27844b796a215a443a437580760a844fb87e681c30aac1ba86370426186407044ab8c2e2afa24cc18300d5121e2d984618bca335c03c444f97de1dac30c822480f30f845e9805b00f206d648c81b4849b159c33e854d11ee2c8403585b30499113607e8758879700ec3cd407580ea0f2a207c1090a4211dc230440984d60bd449b43ff85562e221f5c6290a7214dc2d98ae90bf10a8e313836705450f7e1838063023a05860b08b1285731a7415c869884a7094c0354393984e13ea1c0c3c1087a1264038869a84af16fc12b824a86f312744f742c388f2135a0a3c2c300d503fe02c814701fd017e1e184510d2a017c51684a88497165412542cb859601aa1b2c07105250d161ed806a859f0b3c03543378c32055431c432185a201aa14ccb5f101d09ce1f685fd089a1242057c367092210841f680af09d9087e14a86570cb2132444f40dd8b7e0374591415d90ea1ec430a83470c6d05160a2821e811b0234169880a811b0b4c046413185ea13cc497411f85d20a0a06ec699023e1202052c3a707460e02050c2731891024634783c30066178a035c1310f9a03740488c1f0f860374048842f0c321f2c3de80a10f3200ec19080a501621edc0ae8a8b070a0a842a581f50f8e0d9c19f837d031a06440ca8355053213bc035808082bb02840ae879886430284190879886632d442a340a18c321f2c04880a1044a1eea190c0dd012210bc522415d81ba0244217803b0e5a1eea098c09102621eec050879900a61f3c06084c30f86185406e803b08721f2c0698bb10ef612840ae8904841707d4613804682630b4c3bd809101ba04c410589c90f31082e30a820b0f6e2ea43e5420b866e02445be80dc82f302c41b2826881bb1f2c06e81790f320aac12c85670c7a10940aa87c307ce082c0c48d530805082e06e863d02aa1f0c21280910c4e0d9c5038bdd014a1edc5a981c9060e02ea0bcc7cb01ba0c7c04881790f8e185c2b08385157206dc0d6cb510a9105e63e5809102f21edc0d68abb0f86072e30c81550c6906b60488b5103e905e606e809115761f0c0b1c619026f05545b440ef85420c1c51e814300660f0c08b40dd812203043de87bb098602843e187990c32055431a854b01ba1f2c0fa803b0a7e0d9c2188bb1067e0df43bd819503220d2c1aa838b082a0f94066813709de107a06ec0910182130c3e1815501b902460e587c301de02442198320812305e43db875b02c61e6410587bb066203bc0d681cb0f8611d40488789027e1c243dc4321839626143e1420b83961f0c3ad81ad07ce0ab41988ba5084a05e43db80ef02c61e64190809104150c86156813f05a62e9421286150c6e152c3e1877b08ea0d9c0cb872506410cc60bc80ef035a014c3dd87b7058e2cdc3dc417981de06b430a81cb0f861d6c1538637066205e219bc2d30ef502460d687cf0c2a1d6c0b1879908c6) (ReplayFast.packedGroup 6 0xf9c2148061022502461b3843101220b7407a409196b60cf430c84310a8213e41b38a2f05121824330865f022603ec36083ef019e055425283bf04ae0242067c54104c602c464b819b033213e41b38c6f14ee0bcc64088328093309c172854113720ab4031803f019e18e410681070f66195402440cf8a8217fc0244077859e1de200dc0770f5a07740b6801b042621ac28280cf01ef1f845a8876e819f195461f850505422a2c0af80ce8037077418f867d003603dc05f87e105422da406785ff187d03de03b87ad03ba28bc0b6876f003603dc01f827519422d4415440f78ede18645b4855b01a32d443f0401b80ee1eb40b6876f063e19f400d861902aa01f41bd401b83ba28bc0b6876f007e006c13a80f71941006e18f867d017e1f8415080ef01a210ec00d40f7855205b403b80f70edd0aa620881f519ad09d66188c1f078103de5a887ac81a305b403b87ad03ba1dbc18f867d03b6033c03ecb51017d01de0ee82ab139a228416d8567067230fc08a82130c32109407b807700fa00fc3c780d103bd07760b6876f05ba0c1c154416d855a076c03182dd02da0c1c3d681c3916a1f820b6c2ad03b6159c0154063855a058418080630b8a0ae20b0c2ad03b9041e33e831f017e0b7402588b505ba19f418f80bf02c21eb44ad82ad020d058616e867d063e02fc53b875913d6074208bc57305c9041e53b875881af0e641d940bf806e041c1db82a107720f5418380d7001a171418181570739003618382a1184e035c17285c5001a05840b680bf147a0f7c0a1811682c30c1c0b0400d801a09d40e143d58f6a21b41e5c2a107aa15a40fa8619007e11cc55d877706060bfc4008649199632941e543d585420f543bb88a707af2ed401f43d5887200ec42787971a6a0b3a1dcc03707720eda1e5c2cf0f2d0ee60c382db00122b0a1dbc107006e1f841db82ab114218644f5803e876f041c3f087e9006e0ee419e89b90eba10e41db43b987fa1d741568bb503b50ede3cd80370c3226e41bd875d0796225c427858918b5041e01b895b1a4e0e141e384250f361fa402583950cbe30fc0838059076e16cc1b38551065a1a6c2568226876f00dc19682b8872b0e541d9c65d01b90e561c283c70f36256c156875d0796158430b8a970b3a2d6206bc3071216035a05dc0bb06710e4601887b0868f00441a341ef8a1e07bc2be43638fa61f7400f875c802b0054429434d98961dd21a3c00f00490d0e32f88bc86371f9c5a8877485d70bac3ab4025804a1c9a089c627083612b40898532802b005440742fd866e18e4106817084af0edc1dc841480d7095c035405f80be01aa0a5c14b00d5092e125806a8303060403541f783ee34b20c2c1f7030905ee0fb817a85af300c03542d5955e01aa027c04f00d507b60f6806a84ab095403541ef83de01aa168c59900d50b262d5806a831707dc0c542c18b2a01aa15ec5a500d5097e2d1806a849f16a40354243849e01aa01ac03515fd08d65da850a806300c430b8619045b0d8c42b421b99b20576656806a806300c440982c907361dcc0ae89b510ad05760ae803110260b241cd8773068e0eec31c8869084a08340c1c3e71a210576018881305920e6c3b98347036e21d40ae86150caa025c28183bb0a96215c434804989f20a8a018c31f006201243b9822d024a1e4a024c183009221a20c1c03100ca086a024c04901f600c410d843706a20b1c1018874809300c410d8437009201ac0c1886906a2080c1688874840711f42034049843600c4024887508fa331c10140498062086c30a80490d0e0d2210dc031063e1d2c3c982c501f6086c07387e484370e44018c33d00621f941a3850b06ce189c004877308620d0c19b8421091a12b410d4031867a0d0c30c834710521d2c13e8997078e0cdc31b8639136a0d24434854b084a1dcc1b38b4318de066c0cc8031046a1a941f7887c846b08d426c422d8ee608b44dc833c845b0b1407d82d310ea1dcc1168cd9041908b61a383ff0c7a21a42a58a8d090504960928202843708b443b412590262654092820380ca21a2092c2ad041a18f42a58ba510ea0d4423e8b8a80cb019418f82c903e2007c3b9861710ea0c6c09f83bb0f621544652836700ba1f94079c19707d5019630b881303e221d40248773055a3294071404985a201ac053861511be2ce41a684630cf615fc0328049078e1ec2024c46d086e20a43a5803b00920334119823b024a03cc57a81e7040505ae48f8772821f043c0b5417d82fa01aa103c0b10ead07760ab833880ab0154121409f813e30fc00d83d7012103e60c684688147271c22c40018002185405182a114bd028e00080f90c2a1d84029877706f61dca000c0a30ec21dcc168806b01d6185407c82a1174a2a2c0af853b0eee0e143b784f90a9610943ac871906ce12cc20d833f0322004c0008583112d000627880010579057e32a83d511da0f7c0ee86d08147028c3b78053113e1ddc3b980f90eb218540af8c630b7e059c0f988fa82cf2ed43b5415f81461dbc07c87590a9e13e4029889f063e1dcc30a88970afe19ec28d815f05ae12841ed415f80a61ddc0b385ed0b7e11ea051c053113e1ddc18f87730ac2166c0698b77044216fc20b80a280b7016c031815e83f3086c17e41cf8bee0fec28d40eb8ee603ac3bb80530ec20b1c3af8615039e)))) (q (q (q (ReplayFast.packedGroup 6 0x28bc32f8347077e17fc3058607009e003c00381b7056218cc0aa80150b3a149c2f385df076a088c013868f08be0a6c088805680c3013c00386990d3616cc256806100bf109402f40618036001c693876f0862017e2a882b6809f001c00b84f90a9e008c34c85b317450096085840a804713e4320866101f6225c14e854f09f2146c1d38017190213e42a7802306ce0cfc29981910ada13c200dc007001e003401b82a7041a0e4c2a88025009e13e400d86410caa198407d8709112e0a743ea87290fce16042c383ed07de0cfc2718c810761006e51786990d3616cc2e283c10786052401483dd088a006c2bc8a9680370ef42bc801a809f0094003820d07261544693800f054e005c3f08197009e1a642d98bce809f003c153820d1a4e1f840038393001a00dc33080438e1203ea012c20d0726349c00782a7000e0b74027865d0cbe1a4c348802519420efc021844b00f628b2012c025116a112c1df8a96809f0b74003820d0726349c00782a7001a0184027838f00d222d402f84f90aa2225c2bf858905461f9c10f87dc80bf001c006800f054e0834693839300c2013c03484f916460f0c2df855104960b041ee83d1044200a431781ed146226ec02f40698aa21f84031c36701e5018616e83c10d2e17140a48457087a070c02fc5510cfa13e41518290809f0b741068393001e0a9c003804f077e0242027c20d0726349c00782a7000e003401b80430246052403d822f062217942f180fb0c5e15fc4ed8897057a23443f0404385ba11140e18025916a041400dc9d90fb9001e027800f001a00dc07e801b004a017c15382af041a010c2a0879b0f52349c30c8635000e28bc03086990d36018c2e283c1029212e436040618cbe1b041df83bd01b21112003c061000e197432f8693094a1b02003c2dd000e018c0348697003217140a4406987821a5436083bd04ae111403d85e280c7175c1df869707821b02003c7a1000d018616e87a10c120fc4030869500c61b04003c56b06ce098c27c80170cfa146c1aa83eb050614cc0cc819b016a001a031c3bf077a111403d85e303160af2030c3f10c12184459184a5088d017e3b587590c320554609404f801e003401b80fd03ea0e4c1068c270eb2032c283402587f2003c0068037176a010c07e8759054a0d8c3b1867d0096017c21483e7004a19141af810f0129010e157820d1a4e1eb2012c67d001a00dc00780fd176a012c02f804301f6013c21483e707f2005c00a87590c2e0a940ea817f03b20d8c0128263051609e43ab85fd06be13dc256861316461a5c34d83f50b8a01a4223814507ba16e2021c6490085017e1098635041a03ac3ba404f8cfa1904330804301f5012e2b085670f59010e21483e706ce005c14e834109fe04341af401b8e320abc390400f92b60cdc00d863d0726159c00787a900572ed43d6400f801a256c19b801b174a0e4c31e85670c7200dc015800f0a9617fc302804310a621641b380f30fba0cfc0c6829306ca31ac0ac83dd112e00642bf85890d2a052a021c00d006e256c19b801b174a0e4c31e85670c7200ac007854b0bfe181400b836708522ed407987e100862be46be404380d6010c5b6814902de00a41ee8a1d0889010e149836502b20f74222801908a2017c1cb8ca080571814060801f01fa005401d8b51086205a45d8833f06c61e2c0c68365009e054c1ee82550085006e19b895b002e003401b8425041a309c00a82d909f2006c1cd801f01fa150439d881900760d9c1be833f069e0d540c88195112e2adc11f84ef033a12ea00dcc2705b20cdc4ad800d041a003e0b38014801b005c006802b0556018400d86171a4e1584212806300961544007838d0b3a335c2f385b3075e0efc29384f711760e52007c00d00c2006c2b0861700560aac04f85bf017e181c32f8a27019e003c06383830a4d02fe04f85bf001a018400d85610c2e00ac15580bf088e003c008860f018e34bc29340bf80560a841558061001a006c02580630c2e0ab418f80ef065a1a6c22a8905017d03be031802b05420aac030800d0036012c156831f0b3605cc05fc67d095a0f0418d80bf032e18ea04fc02b05420aac030800d0036012c03185611a4e0ab42f285e10b3616441c1809f0832033c34c81070635033e32f81f6813f1a7434b82dd0cbe024645a8a9680c700ac155804b00560cb401582ab001a018400d85610c2e018c517869b199e197c360859d0bce0ebc293406380560aac150879b055a1d6400680610036349c2128017095a07aa030c335005700344ad81db003608c412e803304b201843d6855100c61a6c1ef802a80c7256c00d82590f5a08c40ed85ff0c6e050c015c9610fc10036613802b036e0b9400689b907ad0036031809f012200ac0db875d001a0cdc4ec803e80c7027c0488c27005606dc17280c115760cf419b800d00c5027e613802b036e045a048c02b184e06dc1728573055a0a84613802b036e0b943ae806386ce154c218803b06fa0d5419f819503221f5406680c900ea13ba024c1b503bd00ae02482590556273445082db0ace076c61f81150c3200fc048802b00c5024602c8ac307ba273c2bf82468093309c17280910f360a84024800d066e03bc01f83cd013d0126048879b060e0a8402481430605024661382e50a8213e41b380910eb226e4024803f04ba) (ReplayFast.packedGroup 6 0x100423a82cd0f1d008602b8a570aa20b741f1401b802a001c006803701f6035c00d802110d600b43d68ca50f1e1bcc650804f091e0804482857f1a020ad452b404f81f6001c00a800d006e006c01687ad194a1e3c010886b07ce309c13284331042005c200846308e2119448282010bfa15fc11c84f70806157c1a983670aa22774275402d801e0abc4504021802a2d24003401b802a001c5a48212802b003c0068037002a186421f88a91a4e18d42ad801b00961f8402180150c32003c21f855b0c6a006c0258d2711521f841318661115e005430c800f087e156c31a801b1a4e22a43f0854b000e003401b82dd19621a6425685b3085a0ada00dc0150c32003c21f855b067e001c06b800f0c3210fc2ad88a9003600840cb8c7b0afe16043f38cdb120900860078619087e156c010858318f5008600789b5087e349c01084b10f65008612f81d7042e1b0200dc00f136a22a430c843f0ab600b40138367000e10b427c80170c6a152c640801b07de00843cd80b5083d00860038619001e10fc2ad86350a96005c4da88a9004e00b427c842d06ce320400d83ef0042065444b8491065e068a016c7a1032e1f5200dcc7b00420d9c21689fd0035009e0cc81910f35006e1978542802b003c003873b1032005c00a82af0776159c4a288a103b6214c42c85ff0a9a10b41b389fd00361f746988243004e06340cc81df005a05f41be89650e3e0d3c1aa85810106150a013c54d004b0d9c1f5401b801e00542b382af0776076c42988a10c0a14b423788ac802b005c40c873b001e001c00680370cfa1ea400a80fb04ca009442985531b06006c15381db085a13e444b833f06ce09cc030851b19020cbc2b68191032a144425d80b3025d006e3d4802510a619f400d4025802a03ec00680370f52003c4ad813f054e1c243ee40158f52003c330801512b604fc153855100c61f7200ac7a90cfa214c00a801b85220dca00ac00f054e096c138846f0ac5003e003800d006e0094013800f0ed62f443d4400f801a00dc00f80250ed6003401b80070036003c5618d2713d60052013c00d006e006c012800f000e0e6c5a4876a804b003430c8025004e309c027841103ea141c1bd844908d22264076404f804a03ec00b800d004e00dc00d80070c32013c38c87630eea1d74216836713fa01a40db806b0ede126444585850b1a14a2035c2df0a9a34c40394069801a00dc01280fb004e1864027875d05be22d422640278c322ea41bd802501f6003401b801b000e113401387190ec61dd402fc017034e2b445a288f51116138423b846709c615b427f806080af08e400181c4804f001c00680370c322ea45e8844c804b1864003800d006e19840138ba9061e096c1388a2f0d36015c02f8069003a009441b834307e6120422d811d02ed01a609d899101f9017e003800d006e015c09d80270c322ea4693856101fa2644187825b0cc21a6c63185c50706048405081b318c234da02bc661004e0c3c34d84ad18c616cc12d86191752006c003800d006e1d6402b805f1a4d015e3ac87750ede34d41ba81c6804f006c003800d006e309c01380570eea1d743868069118a10b407882b306ce27f4035876f0a9a34c44c9406b8ec61c64207849880d3015c3ae86610c320dec3ac83670aa203ca02bc619009f003401b80070736113409d82b11a2618e2013c619000e003401b802707360dec226891f05d5009e003800d006e1d5c00d83750ee9006e33e801b01a6005c0138c9d0afe013c61380010eba1dbc1318c7b082207d428289f908d1013e00680370046001a013c00d006e006c013804f0b420d1a013c65501ba001a00dc01b11d203ea00dc615000e003401b801b1752000400f80270f5210e401d80571586349a02bc01f002a099c5d88d0e804f185400d8ba9001a00dc000844d000e035c027800d006e1854013837a809f19f464e8217068d009e363825e80370acc30a8655000e003401b867d0036034c06b8c27004e10440fa85050a020dec23481a90631009e01382df116a03f43b781f31a0a2412013c75d004704ec4e480fc8037008c006803706c60b7c00d876b116a03f2011c007158612f200dc00d006e006c22682b10cfe256c00a401b801a001c1b48bb50029003e3ba801f10b1001e0068037001e001c0db801b0562013c0138071062a0f7402b8d27004600543b7803b086217a41c581450889008e00680070036013c01b88970046099c07585890ee9008e0068037000e006c0278027001e06dc158831700e20f7402b8069112e15fc125814b00461a541c084a5068d01a644b857f09f2005c5da876b04ce052c2d9806080af003c0068007036e006c158804f004e01c41ee8287006e18cc318815500ae01a400b806b002a13e444b80610afe16cc110406b85ba005c1d6806b0b6616fc34a8061088e13dc309845308be048c194406b8d2e08841e08591068d01a6003804f001a006c0aa8057001e18c431981b70562009c0388287002e0d1403480610b6608842bf859d112e0052034c38d09ee184c0c283f680c315445d1405782aa003c319800d000e06dc00d82b1009e009c03880370cba197c3488023068e01fc2ce8014809f001c0db820b001d009e0278a2f0036001c006803700c2197c1a383bf004e349c3b78015007610c41de883f0889009e00680370036)) (q (ReplayFast.packedGroup 6 0x12cc1b38b2105ee16d4020c9dd015d00f60198a050025006e007803700360cdc01f403586c20e341df84a51726111200dc9d912b6006c024843700260f243c7401b801e00dc00d863d184e10dc003803d12b61d0c01a878f058a053c07d80e70fc22a2c300804d0f5a0964020850a809b00ec2a880cd08b206340de80c9047608cc0808140807b256c01a800f006e006c31e8c270026001c3a1878f058a053c07d80e70fc22a2c3008437007a09640d58041839202ea01ec8210e8610dc3d6803b0382002c1d54035985a004a00dc4370026003c2a585610ace07d414787ad0e86208401d801b00170334064818f038200d4080819509c205040d2800a8037159c2b0828f0f5a00ec410854b086e004c019800f006e094c00d8049028e1e3c07d847d1926033466283e9024602941c383390ae20b7449b4033801e00dc0198337067a001c4ad886d00122d6c3bb4033800e003c01b80090eee004c019803f0c3215a4112807d0f6900ce00380090eee10e4009895b030621b200dc00f006e051c44d40138026003c01b800900360b6c31e81f500661dd43d9831b16d20cdc2554033974a006e0198013001e00dc0048155067a006c209403392b6084c31c8013001e00dc109886b006600243b7803b036e10940aa833d07ce0b1c1c484008067003c01b856900121dbc3d682db175205543f08bdd0679004e009803d12b600cc4a287ac8067004c019403d8026256c4354033801e00244ad876f123e0a62009c033007a0104026804f001e00dc01f80590c3215a42a0836700b60b1c07d842f06ce12cc17b864f0e421e8431084f90642004c20d8c8107de0fb419f82270926123463785b504de13b202dc42f0162123202cc00f006e18642b48009000e159c12c89cd030e0b4c1bc80790176016c2ac404f801e00dc026803f0c3215a427c803d0f66159c12c81870fce15342438c5e809b010401e8033001e00dc00d87b30ace18dc026823503f901361a8882d086a098c54d899503f60cec2f985f70f2a0b1407d81310a39010601e80090eea25143ac403d8066002401e87750a8a000424a403d8066003c01b8abb007e18642b4803d0092247c0204049801e0b3c01b4041801e00dc1908794807b13e455d8553007610e40db81e1011a247c38e84b306ce004c1be835506ce005c44b841b0b060a12019c009000e1ddc43c8945174a05443da842513061e5a007c00700a600240b88619001e22843da400f800e014c0048777006610e418f895b052e20c43a9803b0aa6003c5008965155622ac5848581046e040c33484ec8067001c00481710c320bf2007c00700a600240b8831f12b60a5c3bb803b10f20bc421c800700a605443cb8009109e1dda004c00f000e002430b85610f4618d2007c0090ac2185c1568636801b2fbc19e4009801e159c157800904fa001c0068053006e0b6c12c8133067a08345f7803302c200f42a280e0807b055c12c8049017600f41f0838f060a335a019c00f05b6083412c8567055e002413e80330672037c14f893108c100ce00782db041a09642b382af001209f4115822f08c2110a006c00f0ace0abc003886d128a149443c885b001a0b8c128842503050036003800f055e159c18f800c805b098419181bb0326071403784de803302dc08f4015847200164c8810906660012007c03301f600b400c800f0012001c00a886d009e21aa00ac03301f600b400c800f0012001c0268041059e013c3cb89950029013e17a8cd903a1013600387b310f215cc17a81f5138e110a020c5890c9219ac00a4033805a00640078007058a051c019833d008221b443c804d0f2d01060208d9a809b10cc2c4800a808323dc0d7403393720062016c0191372002400c82ad0a8a003c19e802d0f5a065c003886d194a337c623878e805b006419e82ad00372ed42a24019801e00240038037052e014c3da8553003205443cb801b10b60d44219847512fe100200dc43f0ae612f200cc007006e014c00c885b0c3210fc2b9855a803300dc0038053177221e2007c009000e08340078037052e014c3a988310f6a154c2b981f5097a156c43c86010c32216c1a8851b1b0603542fc82e905ce0e82007c20d001209f400382ad02b618f40fa801b060226e400783dd063a006422282c5058e114444884a9060a28b2007c2ad041a18f400d830105ba056c004822900810026004820d001e0ab416d863d0a9607d400d830105ba07440198009041a003c156815b05b618f400d8301005a001c1ee8019191e1112019c0810db900b602c811b0081006e0ad80330bba03fc00c400f800e00dc14b80530fd2006c147804c8013001c00781f5001200dc14b80530fd20a9c2a2802c809b0a9c006c7a30c79002600781f5000e0ab400a85690a8a309c3008017089216cc026800906060b7417f80fb001a013c3da83cb10f1013e32784b30d19013600387e917de07f2023c3e70bf500b6292887913d6216a010c04d15bd003e007801b800e005401b80530fd222a442d4015937200fa007c00706ce109c646400d9b3621b2003c00d000e00546138bb5001e076c0fa82af008d00361b6800e800f00540038433001a1eb401689e3042500360068037000e005400d804f004221ac1668ca50f1d008633088b700421faa027c015000e10cc2f989d500360054003843310d6) (ReplayFast.packedGroup 6 0x247c3bb87190ec6309425982c701f6026432782f503ea1a3413085b301f1009e004800d0542004c00780070efa1e5c10382eb184e07d4047818d08d216cc0138795058e00bc07d40278966005c633401b803600ac0048757004e003c19e82c7183e1e52015c2c5004f03ec0038009001a003c1508013067a006c013802b002e00cc3ab87970e3a1e0c21a82f504d202a4056896f19be29940fd850909ba11c41ac4033802e0b4c1678b0d006633643ba40339256005c21a8b0314ca036c270803310f2133c20481e705d900ce0fd8473034a24e2015c77d058a0b4c07d8cd90fcd009e1318a1103d1006e004845c8027003c00682ab000e1ed400980090eb210e4150879b184e02c424683670a8d004e00682ab000e1ed400787ad00261ecc52988f700ed004e00682ab002600241508759001e10e43cd8205063e02343bc4013801a0aac3d6800f002606e43d94013801a0aac0048759183e003e009801b0012003401582a1007a003c2b085490c2e0124020833d05ae13dc0a3804701f5004e009800f801e00ac013833d007a26c4007802b004e0cf455d800f001a00ac1508027009a0cf2013c00d00560a8401e80090096009c2a080f70f59009e006802b054200f4025861902aa005c007800700661eb43cd872109f210c41b38b430162009c20f83e507da0fbc01a843d077a1b042b585110a3500d601a841480670024006802b054200f4025801b0642010400b800f01ee13e401f846307160bac2b987290faa04144b5833f08620d9c2b58587032a064464084f1006500fe00d804b09f2003c0aa8619001a00ac1508017001226ec1f282cf05d615cc3ea833f08620d9c0ca8191190200ce20f8af709dd00ae00d803d001e0024003803700a605c401987b510da18640aa804b0a9e13e401d82f108620d9c5d8837d0f2e0d2c1c5841507ca17ec0ae401b8012001c00d802b007e00dc14b805305e205c201fc04f007a0034150802b001e0024003804100b200fc0bc879a807f002400682a1007a013c01580410036185400682a1001e00242a8803b01ee10c41b38b5115760df401f834b02aa08740eb84151202182414a40598fd22d443da404f8036003c003804b067a1ab4613804b067a0034007801b03ea0a84015842b07ce013c16380fb017213dc22c818d19be33fa027cb5b10d500ae015800f001a00f400d804b000e00240b88037067a0a8435688f70f5a013654287e0809718640aa855a805700ac01ec00d0012001c2b382ab006e072c0b8402b8036003c006800700560a8401b829700a6099c3da402b8036003c00480070096152c015803d1a6203da01ec7b50f361e84390843106ce00f2015c02b1a6a0342025c009001a0ac400d804b039600fa025c02b1a6a03da00dc00d001200cc01b82a105561524024801b008101262b08033006e0034053859b15e60cd42f3840d1a4d010618d87b280370034019803705560a84007800700361e6c3d087210f6a10c41b38bdd007b02c400b80f5083e108417c83ed06ba30ac502847f175e04b451540338012001c009817080370034150831f002e003c2a8803b12ba1ca4218836700260cf44be8a07020201d461681c1032a0502009c5610395003e004800f0ed618640aa855b001a001c3bb8053006e0aac3ac82a10929003e004800f00261dba007c00700121ddc0298037001e094c1fc800d05420aac3ac86250c2e15842a483830bc20b5c2d983670aa213dc2994013800e00243bb8053006e003c00982cf0ead004e00480eb0eea0034003877700a600dc155875908fa0d442a98a7f039e1012007c0090026003c3b7401380120034003877700a600dc155875905421d743b1871901321522007c00901d61dd400680070eee014c01b82ab0eb21624537400d80120034009803d001e0fe4561863d0ac227ac3b7400f8012003401e80330026003c01b876b0c3215a400d875d070a1dbc47b82cf14a61d5a00dc03300120034009803d00361d642a88b210b6a16dc1b3842d0966001c6a087630e32199c007803719da2cdc17d80fb058a0d3426983cf07a627f4276403d801a002401e83370ed500f6006800900361d643b187190066003c01b8429007a27643b7838503c500f6004800d002606243b783510aa600f402482030ead00f61a880130b12147a00dc009001a309c0198013001e00dc2b382db04b2113c0aa833d07ce006c3ab814f06720b7401e85690a161804051875c807b003c01b800d0012004c019844f05b6055419e83e700361d5c024803d12b61dba01ec3510b12269200dc00f006e003400980090066113c16d8155067a1094649400d8066004c0078037003600f447b814701f6279c0098033003600f4006800f006e012c01f804d11ee051c07d80410ef2061c12640418a9a188421c889714a616042c3871d0f0612cc1b382f7008101360078037002600cc01e88f7059d012e009803d13d6006a006c0130066006c00780370ad21864006403d8036002401e81f50ad218f430c8ac2807b00f4025800f006e0e1441087430066004c00d8551164216d42db83670966188421c8a0508ee0102025c00f006e0e1400d800900961eb431e8187158500f601e804b0c7a006c0048219158500f62a8803b00661884009801b0872003c01b8009007a11dc23c82eb058a03ec4ae87290faa))) (q (q (ReplayFast.packedGroup 6 0x182404e802700220f6402580290092017a01ac007005a21d403a800700fe01cc2c48bf0805b011c006c00d005d006600387b0801b00dc00a801f009e020c016803700ee01d4003806b10ea227c14a8019006a15fc11c87e504c601140064019913e0a542bf826d05a20b2402d82770429003600c800c805b020c01b807700ea09b40038619115218d43f2854b04c600646c1802c801b098c00b81c5037e064c29784e107de02d4381808901ca12fc006836f084500b600f804f09b612c45008af509ca0b9c11b802c810701cc040c9d900e901de03b8015006d01fe035839080ef001c01e822c80eb001c434406f8cb2326a036c07b00c901a6021805e804f015c013806d08d50136021833880970134025802880cb010c00d4063854e025a004c14d0011006e34d801a80bf1a6400d40598786006a02bc49f00350136185801a80970c2400d40498946006a021c307003500e632f801a804f197400d402584d601da00cc62b0031008e01880c2803b1f6c1c8400d8c560c4a002c0070061000e15680268003001c1c88025003a1f94021800700460004018804f072221d400f801d0fca00140128015001a021400d8513002e198400180730136002423c8adf05ba19a4339866f0be219141c383a3058612b434f85b30aa222ea002c19f0009000e003800110ea0e4400f80310046000c020800700c9000e0018056803b00940038391003e000443a804f00460054006808500360a9c2a8801d1afa017c01c401d802a0034042801b004600040038031009e0e4443a801f004a0a9c2a8804900e6185c03a866104e20074187820912460ea428a808b12bd01262398ca50012086c6be88f50073063410480fa804b001c0008875004600945a48072800711cc00680850036001c0cf88f5064a000c5a28991037a04ac0ff81f8804b126c003800110ea0e440188023002a0034042801b0a4a0a9c3f28025033e015c0ff80030379009600381810029008e017800d010a006c00a820d094e185c02e80070fca065c01186610c6a152c0124023800e0e4430b8015041a017425380fb000e012200ac00d00c1000600680230e3203ac000875d002a0b2c10080fb144a0022011c007072200340428023006a006c003813f0aa2195403187e48047001c011807300de0034042801b004604fc21680070aa20eec03986550402067c0e281bf032a154401c835f07ce0a8c25a84af09fe0e9457a4023801a021400d8655000e008c03c82cb11520eec2a480fb005e012638487e48047001c1c880070472008c21f88a91226129c2a580588047012400680850036008c6788347009602aa024c00d010a185c0038c9d009210fc3b940238caa185c075829502aa0124034401f800e1d2a006c00d00a6008c00d400d863e0304029801b01fa06dc00f8073066e0ac413e861902aa18d42a58007007600342538869156e360c0e082370862007c03980cd1762049c00481a107160594026400d80761d2c006843106ce0334571837d06fe049c1cf813c80fb001c43a407b8782006a03cc07900a6327403d807909160fc41278053003603f416a862d123e055203dc0eb00020804165875d001228943af40798c3a01e41a382c9093a19ea03cc2cb040203ec00482d1052a01e40008a250eb901e6168829500a6006c48f80fc809f001c4144015809e0b7c00a404f800e013a00ac0fb000e0e444c8813500120b3400a407785be0a0203ac05f01f501ce003885680e3001c169806f80ca0022036c1750af901ae0038ce280d30a542d3859700b50186003877280b70874136861d051901664b087e4809f295c1c840158fca20a400a8874809b0274122404b8942351c00440498c6a148c0e64047859e0022020c01d001100fe1628008807b026c00440358c2a0172019c38b001100be003839080570b4c0044027841a2e9200dc00710ed004e1008008801f053c004400d846e33ea004c793000f001c004800d001e004c01b80530ea620c43bb813b00361e5c01387b50ace0a943f4802b084a244c43c832b064e238c03682408057001c009803700a600340048777004e1ed415287e90232003a013c007002600dc029800f001233ba00dc007002600dc029815110f2005c00780f100121ddc09d875311560cac108801b0b622c2400e80fb04ca192456984df0d9619a425b888b0ae215bc15d85fd010e03a200dc00d001e004c01b8053000e0544004877710f222ac09d832b00360a5c41887530f6a0a943f48499047a090200dc00f002600dc003805302a221e40048777027620c43a9800d00361ed415287e911560cac16f824101f608f400e401b80a621e43bb88310ea616c44558b09003a03ec25882e08027003c0068009000e0a8415580130036009c015802f00661ddc21788dc8067009c16780070012003400782a10556006c013802b005e004c00b80330c8623dc3b78821140a02c4259847708ce2dfc0bd8d5e8067009c00d83f9063e0234004800d0542004c00783310ee900be078875d0fd21f8462d82d311ee0782015c00d0542009c00780070ac20b4c01587e90fce0cd4162864301f62d54634888a805700341558009184e0a84009800700561ddc38c87630132151a015c00d0556004c15081ac804f009c004800d0542004c007802b123e1d72015cc270026005c0078009000e) (ReplayFast.packedGroup 5 0x278c039400b8c9200ec01040098036001c01785510fca25844ae82310076018445a82ad001226da001c003063e0044002801500060ab407189b917de01ca001c01b0006001c18f802f0ee61d2c41485510076008c00b8073086e00a4005807c802f005c00d4023800e1dcc190807d004601cc21b83c9008d008e00d8003002f001c00a81370045000e0038773000600ac15080070ee610e4017801700fa190c00d8367096618ec210827f124900ae00d80070045008600d80cd027204a40e08093032a138200fc16b0721006e00d801f002a2a2c000401b802a00041a480208033009c00c801b03a5000e015891f0721000601b8001000500a60388002804f029c0014025878e000a010c5490005007e24d8002803b165c001401b8b4e000a00cc61b0005005630b8002801b00e40364003810201cc00182bf13720034023802f00d60c7c00f8061007607140e0820f0862003457b80cd0192040402a4013855a038a008c013006d0036006800300a600dc00a802f00e626e4030801902c606c40084015801a000c02983f9000e005400e8060801b003403a88f7000500360018053006e0016015807c8007008400680050006006c23c81470179008603e800d0642001200dc00d008e0012009c9b900290036009800d005e000c00cc91f00c1004e0028007001a000c03a89b90025005600380268027265442b400d805e003403a806b000e34c443a400d80560016002802f031600340098073006e227c03c800d00e6001c30e889f003219ec24e806f059603ec00b8af100c61f943848025078a015c0c680150c2607bc13d401984be0b44028824907e210fc3164013800601d44ca8013001b00bc006807c802b1834295400d806e003400a8075003e013c001803d00d625942c385810cd22d1456f8b81046e03142764011800e1f92006c019006e01cc001807500fa11cc326801f08e623d407d8041026a23cc195835706b608dc11f80208007001c018800d0022227c00d806500b201a4021802d000628cc00381e51709006e008802d003605545d2401b802200cc0758075113e010c00d80290069010e006804305ba00b40088075066e000c0758a77006b0ff43ee402d801a0a84008889f005a006c008803301d6001c3f28029805201d2019c00d00060042016c32d001900460028010805312b431580b108620c3420e842106e20dac4bf4011802200bc0068163000e1f940d8800d13720182008c011000e0074003800d063e0184013c12510ad00460068035005a001c17780750f62001c43a800f0066055422b807b00b2072c2a584450c32058c2c4851f112e0d2c20a8c270c1a)) (q (ReplayFast.packedGroup 2 0x460128015000e003c09b87a900121d646168004801f001418f80110055002e039802900f9001e002831f00220014003801e8013005400940058036000c0038015005e1544002800f00120a8402e804d0ee608c44d340058036001c0178551000a20a43a58015008e00245b4803f084a03ec00580611372) (q (ReplayFast.packedGroup 1 0xe0068003002a003c5b484251516152c150803b019a048c033804c801b000c00a800f16d2001c006802500221ecc013801900ca1b041bb801d0cf5) (ReplayFast.packedGroup 0 0x8015000e003c09b800b002a003c0028007001204dc00181f10ed5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465584 : (runProg 6 (evenMask 217) (s2465584,get4 s2465584 0) p2465584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h26 h28 h36 h43 h56 h58 h60 h64 h74 h82 h94 h100 h107 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2465584 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4064,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z1098 u18 18) u30 30) u150 150),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u121 Z2932 121)⟩,⟨Z386,(R (R Z1363 u28 28) u155 155),Z2351,Z3231⟩,⟨(R u7 Z710 7),Z1583,(R u57 Z2503 57),Z3756⟩,⟨(R u82 Z897 82),(R (R u36 Z1844 36) u164 164),Z2758,Z3965⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4091,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1163 71),(R (R u43 Z2195 43) u171 171),(R u57 Z3010 57)⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R u124 Z1427 124),Z2374,Z3318⟩,⟨Z754,Z1614,Z2568,Z3899⟩,⟨Z943,(R u37 Z1907 37),Z2793,Z3985⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4122,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R Z1205 u56 56),(R u124 Z2268 124),Z3105⟩,⟨Z546,Z1499,Z2411,Z3388⟩,⟨Z782,(R u37 (R u1 Z1678 1) 37),(R Z2641 u123 123),Z3926⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),Z2837,Z4007⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4149 u56 56),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1235,Z2325,(R u121 Z3144 121)⟩,⟨Z597,Z1555,Z2466,Z3550⟩,⟨Z807,(R (R Z1761 u66 66) u100 100),(R u124 Z2684 124),Z3945⟩,⟨Z1023,(R Z2059 u100 100),(R Z2907 u128 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 Z1110 94),Z2145,(R u121 Z2940 121)⟩,⟨(R (R Z410 u10 10) u137 137),Z1369,Z2359,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z719 7),Z1588,(R u121 Z2523 121),Z3816⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u101 Z1889 101),Z2771,Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4095 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1171 71),(R u43 (R u36 Z2225 36) 43),(R u57 Z3014 57)⟩,⟨Z496,Z1437,Z2380,Z3324⟩,⟨Z765,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2594,Z3905⟩,⟨Z950,(R u37 Z1912 37),Z2797,Z3990⟩⟩,⟨⟨⟨Z267,Z4128,Z267,Z267⟩,Z1215,(R u37 Z2281 37),(R u57 Z3112 57)⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R u94 Z1534 94),(R Z2430 u107 107),Z3427⟩,⟨Z791,(R u101 (R u65 Z1704 65) 101),(R Z2646 u123 123),Z3930⟩,⟨(R u82 Z998 82),(R u101 (R u71 Z1999 71) 101),Z2847,Z4012⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4154 u56 56),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 (R u26 Z1245 26) 57),Z2333,Z3166⟩,⟨(R Z621 u5 5),Z1559,Z2479,Z3663⟩,⟨(R u1 Z827 1),(R (R Z1813 u100 100) u107 107),(R Z2696 u100 100),Z3950⟩,⟨(R Z1046 u5 5),(R u57 Z2070 57),(R u57 Z2919 57),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4074,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1137 7),(R u74 Z2158 74),(R u121 Z2944 121)⟩,⟨(R u65 Z424 65),Z1388,Z2366,Z3252⟩,⟨(R u71 Z736 71),Z1594,Z2537,Z3825⟩,⟨Z921,(R u101 Z1895 101),Z2780,Z3975⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4101,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1182,(R u43 (R u36 Z2232 36) 43),(R u124 Z3094 124)⟩,⟨(R u43 Z503 43),(R Z1441 u90 90),Z2385,Z3372⟩,⟨Z771,(R u94 Z1635 94),Z2614,Z3909⟩,⟨Z964,(R u101 Z1933 101),Z2805,(R Z3995 u56 56)⟩⟩,⟨⟨⟨Z288,Z4133,Z288,Z288⟩,Z1222,(R u101 Z2304 101),(R u57 Z3123 57)⟩,⟨(R u74 Z574 74),(R u94 Z1541 94),Z2439,Z3469⟩,⟨Z798,(R u36 Z1726 36),(R u36 Z2657 36),Z3936⟩,⟨Z1003,Z2026,Z2858,Z4034⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4160,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1274 121),Z2340,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z652,Z1564,(R Z2485 u128 128),Z3670⟩,⟨(R u82 (R u65 Z845 65) 82),(R u36 Z1828 36),(R u37 Z2710 37),Z3955⟩,⟨Z1058,(R u121 Z2096 121),(R u57 Z2923 57),Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),Z4085,(R (R (R Z61 u10 10) u18 18) u130 130),(R (R (R Z61 u10 10) u18 18) u130 130)⟩,(R u7 Z1145 7),(R u43 Z2185 43),(R u124 (R u121 Z2975 121) 124)⟩,⟨(R u74 Z473 74),(R Z1392 u123 123),Z2370,(R (R Z3259 u123 123) u128 128)⟩,⟨(R u71 Z746 71),Z1600,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3895⟩,⟨Z932,(R u101 Z1901 101),Z2788,Z3980⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4118,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1193,(R u36 Z2241 36),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩,⟨Z514,(R (R Z1470 u30 30) u157 157),(R u43 Z2394 43),Z3382⟩,⟨Z776,(R Z1657 u128 128),(R Z2619 u179 179),Z3920⟩,⟨Z976,(R u101 Z1939 101),(R Z2829 u56 56),Z4001⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4138,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1226,(R u101 Z2316 101),(R u121 Z3137 121)⟩,⟨(R u74 Z584 74),(R u94 (R Z1549 u90 90) 94),(R (R Z2460 u64 64) u176 176),Z3505⟩,⟨Z802,Z1730,Z2677,Z3940⟩,⟨(R u82 Z1010 82),Z2052,Z2892,Z4039⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4167,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1280 121),Z2345,(R u94 Z3204 94)⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z1571,(R u57 Z2490 57),Z3746⟩,⟨(R u65 Z854 65),(R (R u36 Z1839 36) u164 164),(R u101 Z2740 101),Z3960⟩,⟨Z1079,Z2117,(R u57 Z2927 57),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4065,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R (R Z1101 u18 18) u30 30) u150 150),(R (R (R Z2141 u10 10) u58 58) u170 170),(R u121 Z2933 121)⟩,⟨Z387,(R (R Z1364 u28 28) u155 155),Z2353,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z713 7),Z1584,Z2511,Z3757⟩,⟨(R u82 Z903 82),(R u37 Z1874 37),Z2760,Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4092,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1165 71),(R (R u43 Z2196 43) u171 171),(R u57 (R u43 Z3011 43) 57)⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1428,Z2375,Z3319⟩,⟨Z758,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2579,Z3900⟩,⟨Z945,(R u37 Z1908 37),Z2794,Z3986⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4123,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,(R Z1206 u56 56),(R (R Z2271 u100 100) u107 107),(R u57 Z3106 57)⟩,⟨Z551,(R u94 Z1528 94),Z2412,Z3390⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),(R Z2642 u123 123),Z3927⟩,⟨(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),Z2839,Z4008⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4151,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 (R u26 Z1239 26) 57),Z2329,(R u121 Z3149 121)⟩,⟨Z605,Z1556,Z2468,Z3610⟩,⟨Z810,(R (R Z1762 u66 66) u100 100),Z2686,Z3946⟩,⟨Z1025,(R Z2060 u100 100),(R Z2909 u128 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4070,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u94 (R u82 Z1113 82) 94),(R u74 Z2147 74),(R u121 Z2941 121)⟩,⟨(R u74 (R u65 Z415 65) 74),Z1372,Z2361,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 Z722 7),Z1589,(R u121 Z2525 121),Z3820⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u101 Z1890 101),Z2772,Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4096 u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1172 71),(R u43 Z2227 43),(R u57 (R u43 Z3015 43) 57)⟩,⟨(R u43 Z497 43),(R u124 Z1438 124),Z2381,Z3325⟩,⟨Z768,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2604,Z3906⟩,⟨Z952,(R u37 Z1913 37),Z2799,Z3992⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4129,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1217,(R u37 Z2285 37),(R u57 Z3116 57)⟩,⟨(R (R Z571 u28 28) u140 140),(R u94 Z1535 94),(R Z2433 u107 107),Z3443⟩,⟨Z794,Z1712,Z2647,(R Z3931 u56 56)⟩,⟨(R u82 Z999 82),(R u101 (R u71 Z2000 71) 101),Z2850,(R Z4013 u56 56)⟩⟩,⟨⟨⟨Z334,Z4156,Z334,Z334⟩,(R u57 Z1248 57),Z2335,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z625 u5 5),Z1560,(R Z2482 u128 128),Z3665⟩,⟨(R u1 Z830 1),(R u36 Z1822 36),Z2700,Z3951⟩,⟨(R Z1049 u5 5),(R u57 Z2074 57),(R u57 Z2920 57),Z4050⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4075 u56 56),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u7 Z1139 7),(R u74 Z2161 74),(R (R u121 Z2945 121) u123 123)⟩,⟨(R u65 Z431 65),(R Z1389 u123 123),Z2367,Z3253⟩,⟨(R u71 Z739 71),Z1595,Z2541,Z3854⟩,⟨Z922,(R u101 Z1896 101),Z2781,(R Z3976 u56 56)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4102,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1183,(R u36 Z2234 36),(R u124 Z3098 124)⟩,⟨(R u43 Z506 43),Z1447,(R u43 Z2388 43),Z3373⟩,⟨Z772,Z1637,(R Z2615 u179 179),Z3910⟩,⟨Z966,(R u101 Z1934 101),Z2806,Z3997⟩⟩,⟨⟨⟨Z293,Z4134,Z293,Z293⟩,Z1223,(R u101 Z2307 101),(R u57 Z3124 57)⟩,⟨(R u74 Z576 74),(R u94 Z1542 94),(R (R Z2456 u64 64) u176 176),Z3500⟩,⟨Z799,(R u36 Z1727 36),(R u36 Z2663 36),Z3937⟩,⟨Z1004,(R u36 Z2029 36),Z2886,Z4035⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4161,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1276 121),Z2341,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z667,Z1565,(R Z2486 u128 128),Z3689⟩,⟨(R u82 (R u65 Z847 65) 82),(R u36 Z1831 36),(R u37 Z2716 37),(R Z3956 u56 56)⟩,⟨(R Z1070 u69 69),(R u121 Z2100 121),(R u57 Z2924 57),Z4055⟩⟩⟩,⟨⟨⟨⟨Z88,Z4086,Z88,Z88⟩,(R u7 Z1146 7),(R (R u43 Z2191 43) u171 171),(R u121 Z2977 121)⟩,⟨(R u74 Z479 74),(R Z1393 u123 123),Z2371,(R (R Z3260 u123 123) u128 128)⟩,⟨(R u71 Z748 71),Z1603,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3896⟩,⟨Z935,(R u101 (R Z1904 u69 69) 101),Z2790,Z3982⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4119,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1194,(R u124 Z2261 124),(R u124 (R Z3102 u123 123) 124)⟩,⟨Z522,(R (R Z1472 u30 30) u157 157),(R u43 Z2395 43),Z3384⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),(R Z2620 u179 179),Z3921⟩,⟨Z980,Z1957,(R Z2830 u56 56),Z4002⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4139,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1227,(R u101 Z2317 101),(R u121 Z3138 121)⟩,⟨(R u74 Z587 74),(R u94 (R Z1552 u90 90) 94),(R (R Z2461 u64 64) u176 176),Z3519⟩,⟨Z803,Z1732,(R u124 Z2678 124),Z3941⟩,⟨(R u82 Z1011 82),Z2053,Z2897,Z4040⟩⟩,⟨⟨(R u71 Z368 71),(R Z1282 u90 90),Z2346,(R Z3205 u128 128)⟩,⟨(R u94 (R u74 Z690 74) 94),Z1572,(R u57 Z2493 57),Z3749⟩,⟨(R u65 Z856 65),(R (R u36 Z1840 36) u164 164),(R u101 Z2742 101),Z3961⟩,⟨Z1080,Z2119,(R u57 Z2928 57),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4066,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R Z1102 u18 18) u30 30) u150 150),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z2934 121)⟩,⟨(R u1 Z398 1),(R (R Z1365 u28 28) u155 155),Z2356,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z714 7),Z1585,(R u121 Z2516 121),Z3769⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u37 Z1883 37),Z2762,Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4093,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1167 71),Z2223,(R u57 Z3012 57)⟩,⟨Z493,(R u124 Z1429 124),Z2377,Z3321⟩,⟨Z759,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u82 Z2583 82),Z3901⟩,⟨Z947,(R u37 Z1910 37),Z2795,Z3988⟩⟩,⟨⟨⟨Z261,(R Z4124 u56 56),Z261,Z261⟩,Z1212,Z2276,(R u57 Z3110 57)⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R u94 Z1529 94),Z2418,Z3424⟩,⟨Z788,(R u101 (R u65 Z1698 65) 101),(R Z2644 u123 123),Z3928⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),Z2841,Z4010⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4152,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 (R u26 Z1242 26) 57),Z2330,(R u121 Z3150 121)⟩,⟨Z606,Z1557,Z2470,Z3613⟩,⟨Z811,Z1765,(R u124 Z2688 124),Z3947⟩,⟨Z1028,Z2064,(R Z2910 u128 128),(R Z4046 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4072,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u94 (R u82 Z1120 82) 94),Z2154,(R u121 Z2942 121)⟩,⟨(R u74 (R u65 Z421 65) 74),Z1375,Z2362,(R Z3237 u191 191)⟩,⟨(R u7 Z723 7),Z1590,(R u121 Z2529 121),Z3823⟩,⟨Z917,(R u101 Z1891 101),Z2773,Z3973⟩⟩,⟨⟨⟨Z141,Z4099,Z141,Z141⟩,(R u71 Z1174 71),(R u43 (R u36 Z2228 36) 43),(R u124 Z3092 124)⟩,⟨Z499,(R u124 Z1439 124),Z2382,Z3327⟩,⟨Z769,(R u94 Z1633 94),Z2607,Z3907⟩,⟨Z958,(R u37 Z1915 37),Z2801,Z3993⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4130,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1219,(R u37 Z2290 37),(R u57 Z3117 57)⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R u94 Z1536 94),(R Z2434 u107 107),Z3446⟩,⟨Z796,(R u36 Z1723 36),(R u36 Z2650 36),(R Z3932 u56 56)⟩,⟨(R u82 Z1000 82),Z2011,Z2855,Z4015⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4157,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u57 Z1251 57),Z2336,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z635,Z1562,Z2483,Z3666⟩,⟨(R (R Z833 u18 18) u145 145),(R u36 Z1825 36),(R u37 Z2703 37),Z3953⟩,⟨Z1053,(R u57 (R u43 Z2076 43) 57),(R u57 Z2921 57),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4077,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1141 7),Z2164,(R u124 (R u121 Z2973 121) 124)⟩,⟨(R u74 Z467 74),(R Z1390 u123 123),Z2368,Z3257⟩,⟨(R u71 Z740 71),Z1597,Z2547,Z3866⟩,⟨Z924,(R u101 Z1898 101),Z2783,Z3978⟩⟩,⟨⟨⟨Z158,Z4114,Z158,Z158⟩,Z1184,Z2236,(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩,⟨(R u43 Z509 43),Z1462,(R u43 Z2389 43),Z3375⟩,⟨Z774,(R u94 Z1643 94),(R Z2616 u179 179),Z3914⟩,⟨Z969,(R u101 Z1936 101),Z2817,Z3998⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4135,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1224,(R u101 Z2310 101),(R u121 Z3132 121)⟩,⟨Z579,(R u94 Z1546 94),(R (R Z2458 u64 64) u176 176),Z3501⟩,⟨Z800,(R u36 Z1728 36),Z2674,Z3938⟩,⟨(R u82 Z1007 82),(R Z2035 u56 56),Z2888,Z4036⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4163 u56 56),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1277 121),Z2342,(R u94 Z3193 94)⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z1566,(R Z2487 u128 128),Z3743⟩,⟨(R u65 Z849 65),(R u36 Z1834 36),(R u37 Z2719 37),Z3958⟩,⟨(R Z1072 u69 69),(R u121 Z2109 121),(R u57 Z2925 57),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4089,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1148 7),(R (R u43 Z2193 43) u171 171),(R u121 Z2978 121)⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1425,Z2372,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u71 Z749 71),Z1605,(R (R (R Z2566 u18 18) u58 58) u178 178),Z3897⟩,⟨Z938,Z1905,Z2791,Z3983⟩⟩,⟨⟨⟨Z184,Z4120,Z184,Z184⟩,Z1196,Z2262,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨Z525,(R Z1473 u157 157),(R u43 Z2401 43),Z3385⟩,⟨Z778,(R u37 (R u1 Z1672 1) 37),Z2627,Z3922⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),Z2833,Z4003⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4147,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1228,(R u101 Z2320 101),(R u121 Z3142 121)⟩,⟨(R u74 Z588 74),Z1553,Z2462,Z3521⟩,⟨Z804,Z1755,Z2680,Z3943⟩,⟨(R u82 Z1012 82),Z2057,Z2904,Z4041⟩⟩,⟨⟨(R u71 Z369 71),Z1341,Z2348,Z3211⟩,⟨Z705,Z1579,(R u57 Z2497 57),Z3752⟩,⟨(R u82 Z891 82),(R (R u36 Z1842 36) u164 164),Z2748,Z3963⟩,⟨Z1092,Z2122,(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4061 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4068,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u94 Z1104 94),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨(R u1 Z405 1),Z1368,Z2358,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z716 7),Z1586,(R u121 Z2519 121),Z3774⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u37 (R Z1888 u5 5) 37),Z2770,Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4094,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1169 71),(R u43 Z2224 43),(R u57 (R u43 Z3013 43) 57)⟩,⟨Z494,(R u124 Z1430 124),Z2378,Z3322⟩,⟨Z764,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2588,Z3902⟩,⟨Z948,(R u37 Z1911 37),Z2796,Z3989⟩⟩,⟨⟨⟨Z264,(R Z4125 u56 56),Z264,Z264⟩,Z1213,(R u37 Z2278 37),(R u57 Z3111 57)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R u94 Z1530 94),Z2424,Z3425⟩,⟨Z790,(R u101 (R u65 Z1703 65) 101),(R Z2645 u123 123),Z3929⟩,⟨(R u82 Z997 82),(R u101 (R u71 Z1997 71) 101),Z2843,Z4011⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4153,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2332,Z3158⟩,⟨Z609,Z1558,Z2472,Z3661⟩,⟨(R u1 Z823 1),(R u43 (R u36 Z1773 36) 43),(R u124 Z2691 124),Z3949⟩,⟨Z1032,(R u57 (R u43 Z2067 43) 57),(R Z2911 u128 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4073,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1135 7),(R u74 Z2156 74),(R u121 Z2943 121)⟩,⟨(R u74 (R u65 Z422 65) 74),Z1384,Z2365,Z3251⟩,⟨(R u7 Z725 7),Z1592,(R u121 Z2532 121),Z3824⟩,⟨Z919,(R u101 Z1892 101),(R Z2776 u56 56),Z3974⟩⟩,⟨⟨⟨Z155,Z4100,Z155,Z155⟩,(R u71 Z1175 71),(R u43 Z2230 43),(R u124 Z3093 124)⟩,⟨(R u43 Z500 43),(R u124 Z1440 124),(R u43 Z2383 43),Z3328⟩,⟨Z770,(R u94 Z1634 94),Z2613,Z3908⟩,⟨Z961,(R u101 Z1932 101),Z2804,Z3994⟩⟩,⟨⟨⟨Z287,Z4131,Z287,Z287⟩,Z1221,(R Z2299 u173 173),(R u57 Z3118 57)⟩,⟨(R u74 Z573 74),(R u94 Z1540 94),Z2435,Z3449⟩,⟨Z797,(R u36 Z1724 36),Z2651,Z3935⟩,⟨Z1001,(R u36 Z2022 36),Z2856,Z4016⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4158 u56 56),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1253 57),Z2339,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z647 u69 69),Z1563,(R Z2484 u128 128),Z3668⟩,⟨(R u82 (R u65 Z840 65) 82),(R u36 Z1827 36),(R u37 Z2706 37),Z3954⟩,⟨Z1056,(R u57 (R u43 Z2080 43) 57),(R u57 Z2922 57),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4078,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1143 7),(R u43 Z2183 43),(R u124 (R u121 Z2974 121) 124)⟩,⟨(R u74 Z470 74),(R Z1391 u123 123),Z2369,(R (R Z3258 u123 123) u128 128)⟩,⟨(R u71 Z742 71),Z1598,(R (R Z2562 u58 58) u178 178),Z3868⟩,⟨Z926,(R u101 Z1899 101),Z2784,Z3979⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4115,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1187,(R u36 Z2238 36),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩,⟨(R u43 Z512 43),(R (R Z1469 u30 30) u157 157),Z2392,Z3380⟩,⟨Z775,(R u94 Z1644 94),(R Z2618 u179 179),Z3919⟩,⟨Z970,(R u101 Z1937 101),Z2824,Z4000⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4136 u56 56),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1225,(R u101 Z2313 101),(R u121 Z3136 121)⟩,⟨Z581,(R u94 (R Z1547 u90 90) 94),(R (R Z2459 u64 64) u176 176),Z3503⟩,⟨Z801,Z1729,(R u124 Z2675 124),Z3939⟩,⟨(R u82 Z1009 82),Z2051,Z2891,Z4037⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4164 u56 56),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1279 121),Z2343,(R u94 Z3202 94)⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z1568,Z2488,Z3745⟩,⟨(R u65 Z853 65),(R u36 Z1837 36),(R u101 Z2729 101),Z3959⟩,⟨Z1076,(R Z2112 u107 107),(R u57 Z2926 57),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4090,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1149 7),(R (R u43 Z2194 43) u171 171),(R u121 Z2980 121)⟩,⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z1426,Z2373,(R Z3263 u123 123)⟩,⟨(R u71 Z751 71),Z1606,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3898⟩,⟨Z942,(R u37 Z1906 37),Z2792,Z3984⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4121,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1199,(R u124 Z2265 124),(R (R u124 Z3104 124) u128 128)⟩,⟨(R Z541 u107 107),(R u94 Z1475 94),Z2406,Z3386⟩,⟨Z780,(R u37 (R u1 Z1677 1) 37),Z2633,Z3925⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),Z2834,Z4004⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4148,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1229,(R u101 Z2322 101),(R u121 Z3143 121)⟩,⟨Z590,Z1554,Z2463,Z3545⟩,⟨Z806,(R (R Z1760 u66 66) u100 100),(R u124 Z2682 124),Z3944⟩,⟨Z1021,(R Z2058 u100 100),(R Z2906 u128 128),Z4043⟩⟩,⟨⟨(R u71 Z370 71),Z1361,Z2349,Z3226⟩,⟨(R u7 Z707 7),Z1580,(R u57 Z2499 57),Z3753⟩,⟨(R u82 Z894 82),(R (R u36 Z1843 36) u164 164),Z2753,Z3964⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),(R (R Z2138 u58 58) u170 170),(R u121 Z2931 121),Z4063⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465584 ok2465584)
