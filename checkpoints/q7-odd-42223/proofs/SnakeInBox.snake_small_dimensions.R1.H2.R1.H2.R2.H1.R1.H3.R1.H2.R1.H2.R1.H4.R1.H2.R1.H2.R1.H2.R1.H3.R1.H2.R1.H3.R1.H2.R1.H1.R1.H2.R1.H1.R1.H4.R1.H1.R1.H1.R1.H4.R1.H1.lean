import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 126458199326806) (lf 286739) (lf 286739)) (lf 99517145063587) (lf 647245) (lf 974903)) (node (lf 1216014783430770704) (lf 10994736874783114616866) (lf 1761367) (lf 3244321)) (node (lf 47832447049751) (lf 11879686313) (lf 123710025212121) (lf 15301927012)) (node (lf 2080595991) (lf 17114341551) (lf 1049465172316979368) (lf 13087703092))) (node (node (lf 4630814725) (lf 8412526037914533249156) (lf 7315497029) (lf 999516)) (node (lf 10805715085) (lf 486415151055323172) (lf 48934106505241) (lf 3350935)) (node (lf 7896026205551422750854) (lf 3959840803) (lf 7181492323) (lf 125354526933016)) (node (lf 88521357631641) (lf 532528) (lf 7315497005) (lf 15033876534))) (node (node (lf 1122313) (lf 127005338443943) (lf 647239) (lf 17248821441)) (node (lf 10134659219) (lf 3288719399) (lf 6241869851) (lf 3211615)) (node (lf 7969714099905612644488) (lf 64874877337622) (lf 4353927054535982596166) (lf 15436316774)) (node (lf 1335331) (lf 11953940561512800755716) (lf 13503584176538449985582) (lf 12885549120))) (node (node (lf 7379382255801213173892) (lf 468400752277372936) (lf 15101206673) (lf 3244303)) (node (lf 86321931657349) (lf 35737416622125) (lf 69825364451415) (lf 3187075)) (node (lf 120409073868947) (lf 864792845495894168) (lf 7047274537) (lf 98967589650476)) (node (lf 55528357404707) (lf 1646665) (lf 1007735) (lf 15034024008)))) (node (node (node (node (lf 1335429) (lf 17047486590) (lf 1335429) (lf 1335429)) (lf 125906229436579) (lf 1486246157188972620) (lf 7986798647)) (node (lf 1302663) (lf 129204361732267) (lf 4353827965996922093590) (lf 3227941)) (node (lf 87421443301523) (lf 106114751733905) (lf 141302345474265) (lf 92369177608216)) (node (lf 14966595743) (lf 17114292407) (lf 7315742763) (lf 117659824472116))) (node (node (lf 13221568645) (lf 56627600613411) (lf 14832771277) (lf 572024230805094494)) (node (lf 14026940553) (lf 95119232770189) (lf 729113) (lf 3211591)) (node (lf 18143619768329) (lf 3557179412) (lf 59930162520101) (lf 11544002604)) (node (lf 123705863954585) (lf 12953526433) (lf 130307900350637) (lf 105565599039546))) (node (node (lf 40134926082057) (lf 127005875298467) (lf 1695943) (lf 3195139)) (node (lf 1220629) (lf 7449468967) (lf 14967070875) (lf 3318163)) (node (lf 7969822190145161560200) (lf 101717107974313) (lf 131407143297191) (lf 100066832859176)) (node (lf 2886000675) (lf 918844288368394372) (lf 16040911023) (lf 125357211287616))) (node (node (lf 95118293082253) (lf 101716168335497) (lf 6107619411) (lf 3178773)) (node (lf 702645114753925252) (lf 35737416605713) (lf 123710025195735) (lf 11275395112)) (node (lf 121506572230797) (lf 67074169061402) (lf 57731139051561) (lf 13087637548)) (node (lf 55528357437477) (lf 3837319124235667931144) (lf 1007715) (lf 14362001487)))) (node (node (node (lf 1335443) (lf 99517145063557) (lf 1925325) (lf 1007707)) (node (lf 1187857) (lf 129205167022243) (lf 118761685827734) (lf 3309863)) (node (lf 118208171548823) (lf 7084346957107568115856) (lf 8302034753247350751392) (lf 102264782405656)) (node (lf 1302679) (lf 17114259615) (lf 16040960235) (lf 139650057355316))) (node (node (lf 11074183301) (lf 56628540203047) (lf 15906480325) (lf 69826908110942)) (node (lf 7674638256168252833928) (lf 792728653582860428) (lf 119311441666201) (lf 3195211)) (node (lf 396334361072549896) (lf 12148056213) (lf 468429893160960036) (lf 12886179904)) (node (lf 123705863938201) (lf 1614019) (lf 130307497500845) (lf 13893058618))) (node (node (lf 92919001325701) (lf 8486322024707295297670) (lf 1513254010252525584) (lf 3285391)) (node (lf 29138736029701) (lf 11745452199) (lf 761933) (lf 3309933)) (node (lf 87421711769747) (lf 101717107875993) (lf 127558852591782) (lf 109962437656616)) (node (lf 11476967587) (lf 56630687899719) (lf 9372022478413690945710) (lf 14362894422))) (node (node (lf 918820095555379332) (lf 8560081976655523119240) (lf 6241804309) (lf 3277079)) (node (lf 1237015) (lf 97318524526761) (lf 123710025162911) (lf 12483354682)) (node (lf 990879889489084564) (lf 12550750362) (lf 128108608659625) (lf 117659287601196)) (node (lf 29140078338053) (lf 128107668906183) (lf 811059) (lf 15301640271)))) (node (node (node (lf 1089541) (lf 125906229502117) (lf 1925315) (lf 8255135803)) (node (lf 5435957257) (lf 59926672416811) (lf 5973401673) (lf 3309867)) (node (lf 118209782145171) (lf 3557187603) (lf 9445746396616225063072) (lf 10201194520)) (node (lf 35736342749209) (lf 1144019870952046750) (lf 7315742821) (lf 109963377180726))) (node (node (lf 1122439) (lf 96218610196643) (lf 15906480269) (lf 140754603065566)) (node (lf 3422724115) (lf 1062944631225090188) (lf 123159866572952) (lf 3342667)) (node (lf 101715094446217) (lf 30239925518358) (lf 1062977070777794724) (lf 1695900)) (node (lf 106113677861009) (lf 6778593349) (lf 61030076833839) (lf 126456320278586))) (node (node (lf 110511187435657) (lf 26940786663433) (lf 14027432081) (lf 3211529)) (node (lf 10182836929063844724740) (lf 16040452263) (lf 123160135155868) (lf 3285391)) (node (lf 120407060603027) (lf 106115288604825) (lf 7047274597) (lf 15033761832)) (node (lf 24741763391523) (lf 127008023060679) (lf 1071986469257216176) (lf 17047249022))) (node (node (lf 647185) (lf 1400875) (lf 50583441129540) (lf 3277083)) (node (lf 30238650343447) (lf 11879702697) (lf 140202699612319) (lf 1105999)) (node (lf 1302559) (lf 17114341563) (lf 15638241481) (lf 139649520484396)) (node (lf 88253503491431971867082756) (lf 8560226109437932765320) (lf 1867956) (lf 17046683727))))) (node (node (node (node (node (lf 141839281831940) (lf 139652339056726) (lf 141839281831940) (lf 141839281831940)) (lf 125905424130211) (lf 745549) (lf 8523800663)) (node (lf 1187975) (lf 10994736881380318601250) (lf 52232641372183) (lf 3277089)) (node (lf 10256632915856673923090) (lf 106114751766673) (lf 123710025212113) (lf 15436144742)) (node (lf 6375596055) (lf 17114341535) (lf 1925227) (lf 109963242962996))) (node (node (lf 9463472261) (lf 1368103) (lf 7315628109) (lf 8188166236)) (node (lf 14026940557) (lf 486415151055323148) (lf 5973401625) (lf 3178821)) (node (lf 1253401) (lf 3959840787) (lf 6913024035) (lf 126454038577176)) (node (lf 106113677910173) (lf 532512) (lf 13429720636300764741676) (lf 125356540198966))) (node (node (lf 22541666164741) (lf 127005875314855) (lf 778319) (lf 141304291655872)) (node (lf 10403094675) (lf 7449485359) (lf 6376087579) (lf 3244383)) (node (lf 7969822190145161576596) (lf 12282290327) (lf 4353927054535982596134) (lf 17046929534)) (node (lf 2617548835) (lf 125907840344261) (lf 16040943847) (lf 13893107776))) (node (node (lf 7379454313395251101828) (lf 468400752277356552) (lf 712787) (lf 3260687)) (node (lf 99516339658901) (lf 35737416622121) (lf 69825364418591) (lf 3219847)) (node (lf 981871590655615122) (lf 864792845361676440) (lf 57731273269289) (lf 100067101294636)) (node (lf 55528894275619) (lf 40136939708425) (lf 974947) (lf 125357748158536)))) (node (node (node (node (lf 1597573) (lf 126459138850916) (lf 1597573) (lf 1597573)) (lf 99517413531813) (lf 1695949) (lf 7986667575)) (node (lf 1433735) (lf 102815948431523) (lf 122060287959238) (lf 3309861)) (node (lf 100615582834835) (lf 12953460905) (lf 141302345474257) (lf 94568200896536)) (node (lf 10671579287) (lf 17114292399) (lf 7449960547) (lf 15033860148))) (node (node (lf 10000375941) (lf 30239724216359) (lf 15906513101) (lf 69827176611950)) (node (lf 11879587985) (lf 97318390243469) (lf 5973286937) (lf 3227975)) (node (lf 18143619751945) (lf 29140413874196) (lf 59930162274341) (lf 12080873524)) (node (lf 123708011454623) (lf 17248559289) (lf 15906676941) (lf 13087752250))) (node (node (lf 9740061028098951421956) (lf 127005875364007) (lf 1827023) (lf 3219847)) (node (lf 29138736029715) (lf 11879702695) (lf 122060556427418) (lf 3342687)) (node (lf 1269787) (lf 101717107974297) (lf 130857454854342) (lf 102265856147496)) (node (lf 3422904355) (lf 1026930679425286276) (lf 17114718383) (lf 126456722931776))) (node (node (lf 112711552868493) (lf 97318121808009) (lf 5839151123) (lf 3277077)) (node (lf 810733705035423890) (lf 35737416572945) (lf 140202833862875) (lf 11543830572)) (node (lf 121506572181645) (lf 549471593488007194) (lf 7047028777) (lf 109962706092076)) (node (lf 29139809902597) (lf 3837319128084159971336) (lf 1007699) (lf 14362992726)))) (node (node (node (lf 1597587) (lf 125906229469349) (lf 1794255) (lf 1007675)) (node (lf 2214731789) (lf 1053937981860438178) (lf 999917878962077846) (lf 3326247)) (node (lf 118209782161559) (lf 3691421747) (lf 9445746397716005191840) (lf 105563317338136)) (node (lf 14966579351) (lf 864793395251757214) (lf 16040943787) (lf 102266795671606))) (node (node (lf 13221666949) (lf 10846928735012546469922) (lf 13758931085) (lf 17249067247)) (node (lf 1204243) (lf 1062946280693907620) (lf 123709622395033) (lf 3244363)) (node (lf 396334361072533512) (lf 101167217803412) (lf 486444291670442020) (lf 1597596)) (node (lf 106113677893777) (lf 1630403) (lf 1067481769849749676) (lf 117660227125306))) (node (node (lf 110511187370117) (lf 1384489) (lf 14027432137) (lf 3293443)) (node (lf 1677893637) (lf 1433771) (lf 123709890977949) (lf 3211631)) (node (lf 102815008792731) (lf 106115288703145) (lf 1071984270166769830) (lf 11274936360)) (node (lf 11476983971) (lf 1468220762757857351) (lf 17248919761) (lf 1835203))) (node (node (lf 918828891648401540) (lf 8560118005452542083208) (lf 5570600981) (lf 3326231)) (node (lf 17044108140563) (lf 106114751783085) (lf 140202833862815) (lf 12886007872)) (node (lf 990879889489084556) (lf 12953542839) (lf 15638257865) (lf 15033794604)) (node (lf 55528894341157) (lf 119311039013061) (lf 679987) (lf 15302516836)))) (node (node (node (lf 1409359877) (lf 125905692565637) (lf 1925339) (lf 8255283293)) (node (lf 3288604689) (lf 59926403964965) (lf 729175) (lf 3326251)) (node (lf 118209782210711) (lf 3959873587) (lf 6913040483) (lf 13892780056)) (node (lf 35736342700049) (lf 1144019870683611294) (lf 7315742765) (lf 12214460470))) (node (node (lf 1237127) (lf 100616656707747) (lf 8707854109071898083468) (lf 17249067233)) (node (lf 5570207763) (lf 1062946280693858444) (lf 1794139) (lf 3178833)) (node (lf 119307280490633) (lf 64874877435942) (lf 1892455) (lf 14362574934)) (node (lf 123705863905425) (lf 4899512325) (lf 69826438324271) (lf 139650460008506))) (node (node (lf 110512261177481) (lf 57727649128485) (lf 15101206729) (lf 3326221)) (node (lf 86321931657363) (lf 1958063) (lf 121510666272924) (lf 3309935)) (node (lf 120409073885339) (lf 864792845495992488) (lf 57731273498697) (lf 125355600674856)) (node (lf 29139809902627) (lf 7896134315035445444742) (lf 1153052362329948336) (lf 13422420040))) (node (node (lf 385055) (lf 32438613270563) (lf 50583441129492) (lf 3326235)) (node (lf 47832447000599) (lf 12953460911) (lf 140202699579551) (lf 1695879)) (node (lf 2214846491) (lf 12953510063) (lf 15638241449) (lf 100067638165556)) (node (lf 88255274378863047984037892) (lf 8560262138234951729288) (lf 1040503) (lf 17047347326))))) (node (node (node (node (node (lf 1106053) (lf 15302656100) (lf 1106053) (lf 1106053)) (lf 99517413499043) (lf 745551) (lf 8523800631)) (node (lf 1302673) (lf 96218878664867) (lf 4353854988144777773126) (lf 3326241)) (node (lf 10256777031044749778962) (lf 12953460909) (lf 123710025179345) (lf 17046757502)) (node (lf 10805829783) (lf 12550856879) (lf 7449976939) (lf 12080242740))) (node (node (lf 10000343173) (lf 25841275035683) (lf 7315496973) (lf 884828)) (node (lf 10805715081) (lf 97318390292645) (lf 729161) (lf 3227973)) (node (lf 18143619768341) (lf 1482805) (lf 1876069) (lf 139648178307096)) (node (lf 123705863954589) (lf 4362469408) (lf 15906726117) (lf 126456051843126))) (node (node (lf 40134925950981) (lf 100617059360931) (lf 909391) (lf 3162371)) (node (lf 10403111059) (lf 3154468903) (lf 14967087323) (lf 3277151)) (node (lf 7969822186296669536392) (lf 101167352037526) (lf 4353900032388126785574) (lf 94569274638376)) (node (lf 2885984291) (lf 125907571875973) (lf 17114718443) (lf 117660629778496))) (node (node (lf 1207006482650996740) (lf 97318121824421) (lf 745555) (lf 3293455)) (node (lf 99516071190661) (lf 35737416605737) (lf 12913148743045081579550) (lf 10201653272)) (node (lf 981886983952621714) (lf 67074169126954) (lf 7047258185) (lf 102266124582956)) (node (lf 29140078370853) (lf 3837319128084159971396) (lf 974931) (lf 126457259802696)))) (node (node (node (node (lf 1204359) (lf 139653278580836) (lf 1204359) (lf 1204359)) (lf 95119098552453) (lf 1679555) (lf 1040507)) (node (lf 1433759) (lf 129204227498147) (lf 999917878962077846) (lf 3211559)) (node (lf 118207768879251) (lf 11879653521) (lf 123709890896033) (lf 98966247473176)) (node (lf 1302683) (lf 17114292383) (lf 7449960491) (lf 125356405981236))) (node (node (lf 11074117765) (lf 56628003282983) (lf 14027432077) (lf 69827176611934)) (node (lf 14027071633) (lf 130304007577741) (lf 123709622509769) (lf 3342663)) (node (lf 396334361072549908) (lf 3557064724) (lf 486445941139456068) (lf 12215091254)) (node (lf 88521223381137) (lf 17248559265) (lf 15906676909) (lf 109963645616186))) (node (node (lf 84122371432581) (lf 6715398561535624495238) (lf 1958095) (lf 3227907)) (node (lf 1677893651) (lf 1450159) (lf 1810525) (lf 3178861)) (node (lf 1270064574955216914) (lf 106115288719529) (lf 130857454854310) (lf 105564391079976)) (node (lf 6644129827) (lf 1026932878448541828) (lf 140203773485287) (lf 139650862661696))) (node (node (lf 95118293049477) (lf 6789194545579406164104) (lf 5973368853) (lf 3211543)) (node (lf 810731505810817156) (lf 11215841098488869093392) (lf 123710025195679) (lf 12080701492)) (node (lf 720662262378037388) (lf 549471593488007194) (lf 15638257893) (lf 11543371820)) (node (lf 55528894308389) (lf 3837319128084159954952) (lf 1007667) (lf 1835087)))) (node (node (node (lf 1597603) (lf 125905424130181) (lf 1925327) (lf 8523833403)) (node (lf 2214731785) (lf 1053944579064422562) (lf 122060220711062) (lf 3195179)) (node (lf 100615985488019) (lf 3959857203) (lf 9445746397716005126304) (lf 13087473688)) (node (lf 1826975) (lf 1144019870952112302) (lf 130857723322538) (lf 105565330604086))) (node (node (lf 13221798021) (lf 10847144907794660253730) (lf 15906611405) (lf 17249067231)) (node (lf 1543675923) (lf 8707655931444491223180) (lf 123159866687688) (lf 3260747)) (node (lf 119307280507029) (lf 1499191) (lf 486445941139210276) (lf 13423050824)) (node (lf 123705863938193) (lf 1613893) (lf 1957999) (lf 15033909306))) (node (node (lf 110512261111941) (lf 26940786663461) (lf 15101206733) (lf 3326211)) (node (lf 3556974613) (lf 16040452267) (lf 123709890863261) (lf 3244399)) (node (lf 120407194837147) (lf 106115288703129) (lf 130857387475110) (lf 13892911144)) (node (lf 93469629776035) (lf 1468229558850879559) (lf 1153052362330144976) (lf 15302418532))) (node (node (lf 918828892453707908) (lf 8560118009301034123400) (lf 6241853461) (lf 3195163)) (node (lf 30238247673875) (lf 11879702701) (lf 140202699612375) (lf 1597575)) (node (lf 990878240020267148) (lf 12953542831) (lf 15638257833) (lf 125355869110316)) (node (lf 55528357404677) (lf 8560262142083443769540) (lf 549504032302579762) (lf 15435874383)))) (node (node (node (lf 2483200005) (lf 125906229436549) (lf 1053962173398220994) (lf 8188166236)) (node (lf 5436088337) (lf 59926672416805) (lf 5973401625) (lf 3178801)) (node (lf 6715326495144419672198) (lf 3691405347) (lf 7181475939) (lf 117657945423896)) (node (lf 1297054836638023696) (lf 1144016572148727966) (lf 7315693645) (lf 13893025846))) (node (node (lf 1368199) (lf 127004935774371) (lf 1695823) (lf 17249067201)) (node (lf 1812127763) (lf 1433647) (lf 6376104027) (lf 3211601)) (node (lf 119309428007061) (lf 64874877435926) (lf 61029808365607) (lf 1835164)) (node (lf 123708011454617) (lf 6778626117) (lf 69826438291503) (lf 13087801408))) (node (node (lf 110512261243017) (lf 468400752277372964) (lf 123709085524113) (lf 3162383)) (node (lf 99516071190675) (lf 1450033) (lf 123160135041180) (lf 3342703)) (node (lf 102815008776339) (lf 864792845495992472) (lf 57731273498665) (lf 126455112319016)) (node (lf 55528088969251) (lf 8486430125394151096454) (lf 1153052362061512880) (lf 13893173320))) (node (node (lf 647199) (lf 32438747488291) (lf 48384015106068) (lf 3178785)) (node (lf 30238650327059) (lf 106114751766697) (lf 9371954918371161129118) (lf 14362402902)) (node (lf 2214846487) (lf 12953510047) (lf 128108474212521) (lf 102266661453876)) (node (lf 88255274414894044026257412) (lf 8560262142083443769480) (lf 974951) (lf 15034138710))))) (node (node (node (node (node (lf 1204357) (lf 15436873830) (lf 1204357) (lf 1204357)) (lf 125905692565667) (lf 876623) (lf 7986798679)) (node (lf 1433745) (lf 102816082665643) (lf 4353854988144777773078) (lf 3178789)) (node (lf 10256777044239291965458) (lf 11879686289) (lf 123709890961617) (lf 10470227992)) (node (lf 1319071) (lf 12550856863) (lf 7315742819) (lf 13893009460))) (node (node (lf 11074084997) (lf 30239321546787) (lf 14027432133) (lf 2089087)) (node (lf 11879456905) (lf 97318390292621) (lf 5973286937) (lf 3342661)) (node (lf 13745439023113) (lf 3557179428) (lf 59930162520133) (lf 11275567144)) (node (lf 106113677910169) (lf 12953526449) (lf 15906726061) (lf 139650191573046))) (node (node (lf 22541666230281) (lf 127005338427555) (lf 1712335) (lf 3187075)) (node (lf 84672462880915) (lf 7449468971) (lf 14832853147) (lf 3293535)) (node (lf 7969822190145161576584) (lf 106115288719541) (lf 4353927054535982366758) (lf 98967321215016)) (node (lf 6644080675) (lf 1026932878649893058) (lf 17114718439) (lf 15033958464))) (node (node (lf 95117487743109) (lf 128104447402149) (lf 679955) (lf 3326223)) (node (lf 99516339626117) (lf 26941055115281) (lf 12913288357382577569822) (lf 1278087)) (node (lf 86322065875085) (lf 67074169126938) (lf 7047258153) (lf 105564659515436)) (node (lf 24741763391493) (lf 3246987285079943315464) (lf 974899) (lf 139651399532616)))) (node (node (node (node (lf 1335431) (lf 139653412798566) (lf 1335431) (lf 1335431)) (lf 125905692598437) (lf 1794253) (lf 1007723)) (node (lf 927837191354318982) (lf 129205167038635) (lf 122060287959190) (lf 3227943)) (node (lf 100615985504407) (lf 12953460881) (lf 9445746397716005191888) (lf 100065759117336)) (node (lf 14966579355) (lf 17114259631) (lf 7181459499) (lf 126455917625396))) (node (node (lf 13221601413) (lf 56628540153895) (lf 14832738501) (lf 69827176546398)) (node (lf 14027202705) (lf 130303739076749) (lf 123709622509721) (lf 3162443)) (node (lf 396330512580509704) (lf 12416622741) (lf 486445941139456036) (lf 12483526714)) (node (lf 106113677893785) (lf 1153027619828400288) (lf 15906480301) (lf 12482895930))) (node (node (lf 92918464454789) (lf 8486285992611741450374) (lf 1712209) (lf 3252619)) (node (lf 3556941843) (lf 16040468655) (lf 761947) (lf 3244397)) (node (lf 1270064576834289691) (lf 106115288719513) (lf 1071984270166769830) (lf 13087604776)) (node (lf 3615787041520735256611) (lf 1630279) (lf 131407411994799) (lf 13423370312))) (node (node (lf 112711552966797) (lf 8560118009301034123428) (lf 6241804357) (lf 3227927)) (node (lf 810733705035423876) (lf 11215908654132681342992) (lf 140202833862871) (lf 12214919222)) (node (lf 8117288054694580748428) (lf 12550758555) (lf 128108608659657) (lf 13892943916)) (node (lf 55528088969221) (lf 110514274869385) (lf 811091) (lf 1835215)))) (node (node (node (lf 873787397950718084) (lf 99517413499013) (lf 1794243) (lf 8255266875)) (node (lf 3288473609) (lf 1417261) (lf 1777753) (lf 3260715)) (node (lf 118208171532435) (lf 3557187619) (lf 9445746397715736690848) (lf 109961363914776)) (node (lf 1318945) (lf 1144019870952112286) (lf 1941613) (lf 13087719478))) (node (node (lf 7231862348606289805445) (lf 10847144912193109418018) (lf 14832738445) (lf 17114718431)) (node (lf 1812111379) (lf 1062946280693907596) (lf 119311374549144) (lf 3293515)) (node (lf 119307817394327) (lf 30239992635415) (lf 130307497435301) (lf 1278031)) (node (lf 123708011454621) (lf 5167980613) (lf 69826438324327) (lf 125356808634426))) (node (node (lf 92919001391241) (lf 22542605918217) (lf 123709085556881) (lf 3350935)) (node (lf 3556941829) (lf 1433767) (lf 123160135155916) (lf 3260783)) (node (lf 102814874558611) (lf 101716973658265) (lf 1908841) (lf 117659019165736)) (node (lf 1351717) (lf 1468229559387799623) (lf 1153052362330144944) (lf 15436636262))) (node (node (lf 385041) (lf 8560118009301034107016) (lf 6241689621) (lf 3244315)) (node (lf 47830433718291) (lf 106114751783081) (lf 122610245099679) (lf 13422878792)) (node (lf 990879889489035404) (lf 12953542815) (lf 128108608430249) (lf 126455380754476)) (node (lf 55528894275589) (lf 7969930299079227113608) (lf 1876149) (lf 15436734566)))) (node (node (node (lf 4630683653) (lf 8412490009117514285188) (lf 6241755205) (lf 999532)) (node (lf 9731940489) (lf 216197523944275980) (lf 5973401673) (lf 3211569)) (node (lf 7895918115861830975622) (lf 3691405331) (lf 6778806307) (lf 15033630744)) (node (lf 1297071879269629968) (lf 1581121) (lf 7315693613) (lf 117659958689846))) (node (node (lf 1630343) (lf 100617059377319) (lf 663631) (lf 141304358772929)) (node (lf 3025491222364862709779) (lf 3288719403) (lf 6241869907) (lf 3244369)) (node (lf 6789122479188201341064) (lf 531454995955236886) (lf 61029808136231) (lf 15302099044)) (node (lf 123708011454609) (lf 6778560517) (lf 13503516619794991923246) (lf 109964048269376))) (node (node (lf 6198790635083801870468) (lf 468396903785332744) (lf 14027399313) (lf 3211535)) (node (lf 99516339626131) (lf 26941189365801) (lf 1826911) (lf 3252619)) (node (lf 120407194820755) (lf 833265998702641304) (lf 7047274569) (lf 139649252048936)) (node (lf 29140078338083) (lf 8486466157489704943750) (lf 1153051262549885104) (lf 117661166649416))) (node (node (lf 647215) (lf 58827831861283) (lf 50583441014804) (lf 3211553)) (node (lf 47832446984211) (lf 97318390276241) (lf 9371950412022486253726) (lf 1835143)) (node (lf 6375612447) (lf 17114341559) (lf 15638012073) (lf 105565196386356)) (node (lf 95119098552483) (lf 8560262142083443753096) (lf 974935) (lf 125358687682646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204624385f30679 0x8bc2a185f10675 0xc11381029027 0x192c32786490cde) (w 0x5a325c65f0cc2 0xee423c44198832 0x205e3d687b7102b 0x20662ba824304e9)) (q (w 0x206e1008211002d 0x159c3f282430ea1 0x694047481d8ab2 0xdbc15b481f836a) (w 0x82c10c85809043 0x1974370869c8433 0x187a176c08105da 0xd641d7469d8c26))) (q (q (w 0xc32b86549047 0x118418685dc8cab 0x209e16e83a0904b 0x1aca414c41b09b5) (w 0xc204864d0dbe 0x21404383929057 0x20be078833c905b 0xc9a418c3130651)) (q (w 0x193c3264833862a 0x1e6241ac0030c9f 0xc5418987ad0712 0x1924371865e906f) (w 0x87a41cc0030102 0x14ba10fc0070022 0x20f628d883b83d2 0x145241fc0690575)))) (q (q (q (w 0x74414a484188c2 0xca2421c2bb056e 0x7b41934845862a 0xc3402b8274908f) (w 0x204e30488129093 0xcea425c3b508f9 0x6fc047484d845e 0x74c128484f8356)) (q (w 0x42608480c684a3 0x2c2428c1f3064d 0x794193485380d2 0x20432b866690ab) (w 0x187242bc6ad0ccf 0x13343124859899a 0x1f8a42ec59710b7 0x15843f2485f8af6))) (q (q (w 0x218e0dd808e90c3 0x219619381d704ed 0x1354433c4d30839 0xaec05185de90d3) (w 0x150a435c5ad060e 0x634265486d845e 0x21c626f862890df 0xd9a439c5710a99)) (q (w 0x64408f48758296 0x1b8c3584877868a 0x21e604084090cbe 0x1d3243dc30b0bb9) (w 0x1d6243ec35506ae 0x1d4243fc74d037a 0x6f40a3485f90be 0x1b6434b48818966))))) (q (q (q (q (w 0x6f440246978cf2 0x1bc400b48838f92 0x1bdc40d48858f56 0xd643bf481b8f9e) (w 0x1b8c34a488786ae 0xc0418587668d2b 0x82c1a9826c9113 0x1b8c33a488b85fa)) (q (w 0x116c32085de8ceb 0x223e2d68305111b 0x126c448c46308f9 0xbde17b808e9127) (w 0xb3444ac187011d 0x22661bb808e912f 0xfea44dc3130655 0x227600b83b10766))) (q (q (w 0x227e28d85590a61 0x9c2450c23b0689 0x227c3e448a38472 0x229e3098620914b) (w 0x1834454c59f0c3d 0x22b61ec84909157 0x9ca457c4cb0839 0xc0413b48b18486)) (q (w 0x80c13948b38416 0x22de169808e916b 0x22e6180820f04ed 0xaca45dc2f904e9) (w 0xe0c04748bd8516 0x12cc28c48bf8702 0x167c31248c188b6 0x2316178808e9187)))) (q (q (q (w 0x22de1b88187116d 0x1ae244cc3751131 0x56c20e46578cae 0x23260d88140918f) (w 0x1442465c28b06e1 0xe3404748cd88b6 0x163c1b648cf8716 0x234618583ae8b1f)) (q (w 0x31a469c6b10811 0xe1c04748d582ae 0x23a46cc38511af 0x17b431048db89e2) (w 0x232625988c891bb 0x1f1a46fc6050679 0x238e0d788e18362 0x23962e582f90bb9))) (q (q (w 0x18b2473c06911b1 0xd92474c5e70bda 0x178431748eb8c2a 0x27c030462f8c62) (w 0x9bc13883510046 0xca42f9847c80c3 0x23b606a84a70c63 0x2661f4809907c9)) (q (w 0x13f2477c463090d 0x14b227ec18f0992 0x187a478c5850b16 0x15dc1ed48f38c1a) (w 0x1b8c32448f587be 0x23e628d852e91ef 0x14b2456c1131159 0x102247dc5f508de)))))) (q (q (q (q (q (w 0x23a323c6470d5e 0x23a167c0ab059e 0xbec04748fd88be 0xbe404742fb861e) (w 0x24060cb83a291ff 0x240e32081bd0a31 0x152a482c4e90915 0xe0c17d49078b86)) (q (w 0x242e2e385dd1213 0x18e4486c4ef07b5 0x5a487c5c70a96 0x23a488c21b040e) (w 0xcb20c4c1890156 0x158c12f491381aa 0x8bc12e4915845e 0x17a430f49178aba))) (q (q (w 0x182442649198a5e 0xf642b78550909b 0x247608983449237 0x2152431c1a910c5) (w 0x17a4297491f862a 0x12ac09749218c46 0x62c0b249238092 0xb440e98294924b)) (q (w 0x24a61178544924f 0xaea495c22b0675 0x194435a492d80de 0x79c13146518812) (w 0x24be2bf85de8d6b 0x20ca498c30b0bbd 0x35423e493383ae 0x24de2fe880e926b)))) (q (q (q (w 0x24e625380490265 0x11f249dc3b91121 0x249249ec5310bde 0x44c2484925818a) (w 0x250628d852c927f 0x10224a1c46308f1 0x18043d346b38d66 0x251e0718742928b)) (q (w 0x11ea4a4c31b1099 0x63c0b2494b88c6 0x253e0f68832929b 0x15024a8c0c302c9) (w 0x197c04049538a36 0x25562da85da8cbf 0x23a4abc48307d5 0x1512179c30305e6))) (q (q (w 0x182c19e495987a2 0x8ec43b495b81f6 0x257e111826092bb 0x11ea4b0c4df0929) (w 0x259619589638be6 0x20e24a0c3b91281 0xc9a4b3c0f901ea 0x17ac23d49698626)) (q (w 0x25b61ec854a92d7 0x25be29085231055 0x9b24b8c5ed0c45 0x4cc195804103ae) (w 0x25d606a813292e7 0x22561a282d71129 0x10224bbc5f71019 0xd4c19946b98d72))))) (q (q (q (q (w 0x25ee2e3854a92f3 0x12224bec0f5025d 0x1b7c352497f81e2 0x1b8432280028d4b) (w 0x1a40d681769303 0x2616306862c9307 0x9d24c3c8dd0651 0x15324c4c30d00b6)) (q (w 0x5c24c5c2410b92 0x5c064898d82ae 0x75c0ff820d1136 0x264614581d4931f) (w 0x264e0ff828b0561 0xac422b828f0839 0x5c027820d0162 0x1e5222bc0691326))) (q (q (w 0x26563d487cd0712 0x12a406a89630651 0x23a4cbc4cd12c7 0x171c31c49998de2) (w 0x267630686209337 0x13624cfc5e70651 0xeba26cc4dd081e 0xe0c04784dd8612)) (q (w 0x1fbc37f83590702 0x268626c81af0c7a 0x171c4d1c56d0a99 0xde448f87b4934b) (w 0x88c4d28806934f 0x1d624d2c33b109a 0x1f1c38f89a1134e 0x106c26b49a1932e)))) (q (q (q (w 0x26a62318488934f 0x26ae31085eb08f1 0x26b622684470bb9 0x18e2468c35911a1) (w 0x15ec2d285d50a06 0xc4c31d88510f92 0x1354269841d0b8a 0x26be4d087c30f7a)) (q (w 0x1cc2414c4111051 0x1c1a4d7c795135e 0x26c62e2841d09a6 0x143441186e5117d) (w 0xc2c31d844708c2 0xc9c0f987208a1b 0x171420e49b38af6 0x10d44d849b5886a))) (q (q (w 0xc4c4d985df0bba 0x18ec38a871b0e1e 0x2c2286c50d0616 0x6f441149b180ae) (w 0x18ec4d7830b0a1a 0x23a286c9a1132e 0x44c24749af8222 0x126c3e289b389de)) (q (w 0x252c3e249b7892e 0x5240a380c90226 0xe3c1c8808e9373 0x9b24dec0571377) (w 0xac016813f0686 0x171420e84d300ea 0xc344d884370c72 0x26e428385011376))))))) (q (q (q (q (q (q (w 0x1bcc4de8351099a 0x26ea280c7bd0f86 0x1f0c14b85010376 0x14061bf89b70de6) (w 0x1c4a4dbc30905ed 0x143431d850106fe 0x1ea2280c9a1132e 0x171c3e5450d923e)) (q (w 0x26e62ab85610baa 0xdfc3a683890a19 0x7944b4450d8a02 0x14043a68795137b) (w 0xfc1fe49bf8a1a 0x145c27982fb0072 0x27060de863f0966 0x270e374856b0ded))) (q (q (w 0xfd2430c8610ea1 0x242a4e2c3b10766 0x158438b872308b6 0x1c24372871b0ad6) (w 0x1d724e3c5570c7e 0x2186430856b0abe 0x27263a788690e4d 0x25a44e5c3790f25)) (q (w 0x17144e481e5123e 0x118445f49cd889a 0x1d6c2d285d5139f 0x21443aa86e91392) (w 0x272a4e8c63f10aa 0x27444e9c313062a 0x1d2448f89ca93a3 0x1d2c30983649397)))) (q (q (q (w 0x16942ca827906f2 0x272642a87551392 0x16044e483131395 0x243a4e4c9cd13a2) (w 0x25ec01e83b30892 0x171c31f856d0a9a 0x18fc4e7890a921f 0xf401f85529397)) (q (w 0x7cc0f2875a8aa7 0x167c4b88326939b 0x243c4e689690f46 0x25ea4e4c4cd1392) (w 0x15cc2a989cb0892 0x13144da49cb8b8e 0x270428b85dd0bbe 0x1d3c43f85790966))) (q (q (w 0x7944e687550e12 0xc9a43fc45b0c7e 0x265c4e4887f13a6 0x26844df850d0a02) (w 0xdf41bd808e8a03 0xebc0c882f68a1b 0x21c62da887085ef 0x21fe217842907e9)) (q (w 0x11742e789af0925 0xff44b6841d0a06 0x12cc1ec890510fe 0x173e2fd89368a07) (w 0x135c49bc4c50915 0x268625883d910fe 0x18aa4d7c191011d 0x6f426c49b58b6a))))) (q (q (q (q (w 0x164420e49bf835e 0x16462ee85df086a 0x21924e0c10b027d 0x1d7c1ac805d0616) (w 0x1c94406857910aa 0x1884312860d0b3e 0x236a432c4cd11ba 0x247424980590496)) (q (w 0xf640898503069e 0x1e9c2b984b11342 0x1f6438287251006 0x17fc30085cf0ff6) (w 0x20bc0a144938bf6 0x236e2bd85388a07 0xc9c2cb875f03ae 0xee4406862510aa))) (q (q (w 0x129418989ab076a 0x229c1b987ba9343 0x1f9c4d087a7099a 0x2672432c865099a) (w 0x3240a149a1899a 0x13344ce88649393 0x27364ce87cc90cb 0x13344cb850110ca)) (q (w 0x219610785388a03 0x14c24cbc2230675 0x18724e7c5ef08e6 0x20bc46449d18bd6) (w 0x20be18980c90e62 0xae44e9c16906e1 0x1354269841d051e 0x1ef444d81d70e62)))) (q (q (q (w 0x133445387a90f86 0x1c4c02e882e93ab 0x1d9c3e389d501aa 0x1e54300885d0a02) (w 0x275e1da8538905f 0x275628089d50ecd 0x10d439885a710cd 0x1d9c3e187bd13aa)) (q (w 0xcf2433c7c70a02 0x276618989d58c02 0x6c40a189db81e2 0x1cc406487c70966) (w 0xd6c43380d50e26 0x20be4178795064a 0x219e231849b08f1 0x26e24eec3d90915))) (q (q (w 0xc4c42349b988b6 0x27860df88be93bf 0x278e2e285a70bb5 0xebc28b84b306bd) (w 0x26b439c857f036e 0x279622d83050896 0x1d143ba81ed11f1 0x155c2bf85790b2e)) (q (w 0x1dbc3b485910bb6 0x134c43485c51212 0x116c3b786eb0ed2 0x272e4e587770e52) (w 0x279e2b985c70bb9 0xe437388c90dc9 0x21a439749e98076 0x229c1bc89eb8f56)))))) (q (q (q (q (q (w 0x116c18289e3099a 0x190419289e50c82 0x1b3a4e5c6411396 0x35c2d183c10d4a) (w 0x17d423d84210a4e 0x18b2367c46310ce 0x12b428b89ed89be 0x18742c186cf0ee2)) (q (w 0x133439481b710d2 0x1da422d864107c2 0x1b3e2fd860d0ede 0x146c44d846d0be9) (w 0x1d143bb877503da 0x16442bf85730af2 0x145c26284f105f6 0x12a43b8870b137e))) (q (q (w 0xc4c36784970936 0x1dbc3b1860d0bf6 0x19043bc87690dd6 0xf32236c9cb08b6) (w 0x35438343cd8762 0x15fc44785f88d9f 0x1a426d49ef864a 0x16424f8c0b1086e)) (q (w 0x22643dd4591938a 0x229c4e2c9850e0a 0x137c26289f113e7 0x26fc25984930a2e) (w 0x116c32084cd0246 0x16bc2ed49f1860a 0x27de32083ae93eb 0x1b3c4c349f9860a)))) (q (q (q (w 0xc941af89f9036e 0x137c4f946cf899a 0x27c4249851700b2 0x1b3c09189bf0966) (w 0x272c23689e513de 0x1334192864108b6 0x124e034816c88db 0x214a367c3130675)) (q (w 0x1bfc44c485388be 0x18043cf49cb8f6a 0x104c26b49e58bfe 0x229c4e549ef8816) (w 0x214c4e5c9ef099a 0x11b426c89bf060a 0x27ce24d87fc93e3 0x1ee44fdc3131099))) (q (q (w 0x27f645387930e96 0x1dca4ffc43509ad 0x1ed24f8c46d13e2 0x1644e54a01914e) (w 0x9c24e5c46d13e2 0xcec44d822303ae 0x1c443c980d50626 0x12a438f49f1914e)) (q (w 0x25162fd89449407 0x27c644c88bf13e2 0x281618281b310a5 0x354503c1d71135) (w 0xf437786e504e2 0x28024f8c57f13e2 0x15e44eb4a099132 0x7b4380847f0b5a))))) (q (q (q (q (w 0x1ba406a889b03ae 0x27c450486ef0dca 0x18724ebc3051406 0x17ac15d89f18b2e) (w 0x5ac4b2847b03ae 0x2592505c4cd0192 0x28144eb4a0d83ae 0x272c4f784d9099a)) (q (w 0x15e429c49d788da 0x18742cb852b0eea 0x11ec23f85eb076a 0x1c2c06a889b03ae) (w 0x2082502ca030ec6 0x282c0b684c713fe 0x280c0d980691402 0x272c50284d9060a))) (q (q (w 0x27bc50484cd08da 0x272c50289d70072 0x198a236c4cd08da 0x208442146638db2) (w 0x131c26b8411086a 0xc0c0348a0b02da 0x272e26c80870366 0x136e205841309b5)) (q (w 0x275e26688a713d5 0x27fe26d88291132 0xe72502c8a70e5d 0x27c2504c087010a) (w 0x11ec0eb82b30bd6 0x2262507c965051e 0x12a43834a118606 0x1404236882e9427)))) (q (q (q (w 0x18ac2da85d688db 0x2856410816c905f 0x153250bc5ad10c9 0x1b8433e4a198b6a) (w 0x45c063467d8cba 0x226208bc017011e 0x286e37f89ef1396 0x1f8250ec227039d)) (q (w 0x11b450d8a1f894a 0x19f40404a1b8f8e 0x286c2668a008cfb 0x18f42e385d69403) (w 0x28862d685389437 0x1ed2511c8a70f25 0xddc17d4a25908a 0x14045008772944f))) (q (q (w 0xee44e784789403 0x55c48887c90aca 0x75c4b280c902da 0x244625286f30f7a) (w 0x274c48885a70571 0x6c445387a9051e 0x1f0c3df873110d2 0x280423684cd0f7a)) (q (w 0x88400a88689223 0xdbc41082b10b4e 0x1a4058816d009a 0xebc1ac889908c2) (w 0x176a514c3050c82 0x1a444c844d088e 0x1fea50ac305142a 0x16b430e8a290c1a)))))))) (q (q (q (q (q (q (q (w 0xc945058a150b2e 0xc143208379099a 0x165c2ed4a29937e 0x1834315861d0b6a) (w 0x28a44ff874308c2 0x19041bc8601099a 0x141c2ed49ff860a 0x18ac2d381410b6a)) (q (w 0x1c144348a0b0c1a 0x1bd437d80390dce 0xde419e80f113fe 0xc4c4df83050c82) (w 0x16a440645078c02 0x11e43ec83b910d2 0x165c30e85eb0c1a 0x274c15b49ff899a))) (q (q (w 0x202515c869051e 0x138443c464b8c96 0x11944154a2d89c6 0x11ec0f581db08ce) (w 0x119c0824a2f92ca 0x1b7c40b866f08c6 0x16fc2eb86d50ada 0x60c117822b0b6a)) (q (w 0x2614315874b13fa 0xebc1ac833d0676 0x1ebc18981230c82 0x140a518c60d114e) (w 0x28c2281c3af0a12 0x27ac2c187bb13fe 0x141c4df8a050f62 0x14262668601114e)))) (q (q (q (w 0x173431c890d0aa9 0x18fc19d89fd0446 0x282c28183590a12 0x27ac3788313137e) (w 0x281445387ab0f62 0xc1426686010a0e 0x140e4888a0108da 0x1bdc3d68a290e69)) (q (w 0x11b426688a70a06 0x28aa281c9111402 0x1f3c283c8690b4e 0x1f7450884a50fba) (w 0x129439a84a50dee 0x243649281408a13 0x129428488a70f59 0x280423684cd0a06))) (q (q (w 0x1e5c28345039222 0x1e743778a110f3a 0x24442818a230e5a 0x1c4a281ca01099a) (w 0x141e28184cd12c6 0x190450a837913fd 0x14262528a0b036e 0x1b9443480d5141d)) (q (w 0x129426685090dea 0x11fc1db8a2e8a13 0x1b9443480d50b06 0x284437486f50df2) (w 0x1294266850905fa 0x248c2bd87548a13 0x1252488c3b90fe6 0x165c29c891101e2))))) (q (q (q (q (w 0xee430e87eb0fe6 0x75c2f58463076a 0x3544b2847b08fe 0x142422584490e36) (w 0xac2284c4cd094a 0x21a414789d3141a 0x1f3c25480d51422 0x14243ee87170dee)) (q (w 0x1b408b4509899a 0xa24146806902d2 0xbf450582b30576 0x1ecc51785970e96) (w 0x17ac23183b70c3a 0x259423d847f03ae 0x1c444f580d50b06 0x1ec437887ab0f5e))) (q (q (w 0x45e26684a5114e 0x142408b89630e2d 0xd7c1d74117899a 0x1426320857b0513) (w 0x14241598287109d 0x1cfc2cb8539060a 0x17ac1da83b90c3a 0x259423d847f03ae)) (q (w 0x1c1c39a86e701aa 0x45c26d83251426 0x140c2368a010a0e 0x133408b8a05099a) (w 0x141c2818a0108da 0x140e06a8830822f 0x188c2f58613102d 0x18ac23089548a0f)))) (q (q (q (w 0x289c3d5c6411132 0x1de4306861d0b2e 0x180437584cd06f2 0x1d9c500876f0ec6) (w 0x141a3f5c501022e 0x176a283c5970b4a 0x22fc40bc30f08c2 0x26743bc85c50a0e)) (q (w 0x1d9c26686410fd6 0x11b43b584a50dd6 0x45c3b7876910d2 0x45c3948a010a02) (w 0x229c3d441178a02 0xc1c17a88d688db 0x1fae14580168a0f 0x1432427c0d512c9))) (q (q (w 0x176a46bc9ef1396 0x1432488c429086a 0x238c1a7814700b2 0x27cc5018a1f0226) (w 0x1f1c4f788d7092e 0x229c37848d7822e 0x45c266837311ae 0x28ac23648d78f8e)) (q (w 0x169c3e187bd099a 0x235c3e187bd10d2 0x175c28585d890d3 0x259602e8148924b) (w 0x1334047838708d9 0xc1c37987c3022e 0x229a434c869059a 0x164c15b49bf899a)))))) (q (q (q (q (q (w 0x169c03484610bb6 0x1bc44f5850d0c82 0x164e4df83730f62 0x12324ccc7b11331) (w 0xc142c949bf8226 0x164e08b88d710d2 0x35442248698e62 0x13641b989d691af)) (q (w 0x213a26cc4db1052 0x10dc15b44db8952 0x12a438e4829886a 0x1364434484f8936) (w 0x1d9226cc1170b26 0x164e2668373114e 0x52421b802b00e9 0x1d9a03ac0571362))) (q (q (w 0x140408b84d90b26 0x113c4ab87c4822f 0x137c2898515095e 0x261446787cc89b3) (w 0x1742ab87bf09b2 0x9b4137804100ae 0xcec19e898f0446 0x180437987c30f7a)) (q (w 0x140647187c70626 0x38413681ff002d 0x51c0a482d7021a 0x65422e805d011e) (w 0x144c28c87bf0f8a 0x140424b84a50936 0x1bcc3e187bd022e 0x1072280c8e30f8e)))) (q (q (q (w 0xdbc03782b30b4e 0x4f40b8817702b6 0x36c4c145938a26 0xe2c275808f08ae) (w 0x137c0ca89850f9a 0x1f0c3de898f0b26 0x238c3e386010de6 0x146422d87be88af)) (q (w 0x1a6a2c9c497094a 0x162414084090cae 0xc9c30f81c5058a 0x140232bc61306ca) (w 0xcec32b87a908ae 0xa5c08b84cf09a2 0x21a618986010f82 0x1406434850108d9))) (q (q (w 0x5cc4abc36f0561 0x140422b846c931f 0x281a22bc11710d2 0x1a44c1898f0192) (w 0x95c23b889a8a03 0x15ac24184d907ca 0x12bc22787bf0f8a 0x137c28985150966)) (q (w 0x140446787cd130a 0x1f0c08b833b067a 0x1d3418986010de6 0x115e47187c708ae) (w 0x115c3d486570675 0x13443e388e30b26 0x1f0414b8117099e 0x273222bc3130c02))))) (q (q (q (q (w 0x1f0c08b8501119e 0x11b447084570de6 0x15d42a7445788ae 0x118c2fa853d0f96) (w 0x1f0c3de87c507b6 0x13662da82230de6 0x136626c84af091d 0x1b4a29ec4b31199)) (q (w 0x10242df86b10dc6 0x23ec4d187c88b27 0x1f2c2c985850b16 0x13643a6884d0ad6) (w 0x16d4164853d0f7e 0x18344c2862b09be 0x88c07888cf0f9a 0x45c19d833d0a02))) (q (q (w 0x180437987c30f82 0x1f1c26884cf0626 0xe5232bc79511c6 0x195c31d8397011a) (w 0xe563ca84570f8e 0x45c3218501119d 0xa1cbc6f30f86 0x14064a580ff01ae)) (q (w 0x41420180cf145d 0x19bc362850109ca 0x1b5c36f86d90c9a 0x213411385bf0daa) (w 0x161429e84d90e9a 0x3c426f81830592 0xcf44c2862b0c3a 0x18043e081170676)))) (q (q (q (w 0x1f3430681230626 0x1efc4f6853c8807 0x1f343068403094a 0x18ec3ca8601022e) (w 0xe543ca8457072e 0x6b44678642872f 0x1bcc3e183970362 0xe54236879508ae)) (q (w 0x146409d80b0872b 0x4ee034898308c2 0x534001864f0ced 0x2f40c080d7072f) (w 0xd9c4228327038a 0x184c189833d06ca 0x5cc15383708807 0x23a153c187031a))) (q (q (w 0x1bcc3e182a7060e 0x133c2014457859a 0x1ea4201c601114e 0xe543ca811708ae) (w 0x115e02c8852872b 0xadc06d80e10fd5 0x229a236c0691306 0xdaa26cc84508ea)) (q (w 0xbd40474501829a 0x16dc11a453d860e 0xc20481eb0b6f 0x1b8c326868f0d62) (w 0x139436186c10dbe 0xb240e184cf09a2 0xdbc14788ae8c87 0x190c30e85970566))))))) (q (q (q (q (q (q (w 0x1834315898509be 0x1bc03488cf0f9a 0x3e407a81d7131e 0x256c19d833d1136) (w 0x1f0c3e087bd022e 0x35418986010de6 0x25cc3a6464d8e26 0x25d444d822304ae)) (q (w 0x12a418986010676 0x1c4c326819701aa 0x1934153853c8c9b 0xa9e37987c3022e) (w 0xa9c326c8450f51 0xe54389835d01aa 0xa9e3988795064a 0x5cc2d785a7118d))) (q (q (w 0xe1c047806908da 0x1ef408b8731070a 0xe5615386f30f86 0x11b629785f10655) (w 0x1bcc3e181ad11b1 0xe561ca82a70e62 0xc9c0e385871055 0x184c18a85f50c3e)) (q (w 0x12bc277848e838f 0x1f343e2864f8226 0x71a32bc5fb0bfe 0xca406b80cf08e2) (w 0x71e26884cf062a 0x1abc37086cd0b45 0x1f040e3466f8812 0x1f1c1538657114e)))) (q (q (q (w 0x1a1a1cac3950f52 0xc0fd86450dc2 0xc40ab80ec8c8b 0x1a44c7817702e6) (w 0xe141c3808f0caf 0x1f0c08b83250c9a 0x1c4c06a82a70de6 0x1f1a33bc731072a)) (q (w 0x1bcc3e18385103e 0x193433b8731054e 0xe561ca871301aa 0x14ba326c60d0c39) (w 0x16bc15b46778be2 0x1bcc3e185068d5f 0x2672283c395054e 0x14f2358c5fb038e))) (q (q (w 0x1ac43e646cd8722 0x1f0c36687a90f82 0x141c1ca82a70de6 0xe5631d88c0854f) (w 0x225a283c0d50651 0x226c3d040ab8156 0x190409d46cd83ae 0x260c4c780c90d9a)) (q (w 0x144a09dc89900d2 0x289431f83af027a 0x32406d81650992 0x1a44c1839d02e6) (w 0xe7609d8087010a 0x1fb440486b10f69 0x4ec1ac83af0c82 0x1ed2366c39d117e))))) (q (q (q (q (w 0x4ec3d086d78806 0x14d236cc117054e 0x214e2b387eb8772 0x1d2c3db87ad03da) (w 0x19042d688c110d3 0x4ec2cb869d0b2e 0xee41f248978d9a 0x1ecc3db8483115f)) (q (w 0x175c257844f0ada 0x137c2da85130a2a 0x21344e2862b0f72 0x1834252856b067a) (w 0x1eec3a587ad0626 0x190446089450f26 0x21d643a81708907 0xc5430988450192))) (q (q (w 0x1b3436c88970906 0x45c09d839d117e 0xa34159413b854e 0xcf40c18984873b) (w 0x1b3620187ba8907 0x21a236cc22f04bd 0x16b422b89b10d3a 0x210c2cb83af0ba6)) (q (w 0x260c06d81650836 0xdcc08b817306fa 0xd3c286806906f6 0x145209dc2a70276) (w 0x111c22587ef0c82 0xa9c08b813b0ba7 0x21a62cb82b28277 0x195e19286571131)))) (q (q (q (w 0xac244bc69d0f69 0x195c36b48c1852a 0x1e8408b82a70276 0xa9c08b86568daf) (w 0x14242eb46578276 0x19341dc85970f6e 0x3d444d864308fe 0xc9438887ad01aa)) (q (w 0x16d430083130906 0x12dc2408403088a 0x137c289851508b6 0x1b34306862b130a) (w 0xc4c300833b067a 0x146422d87168a13 0x142424b84a50952 0x2302284c9f70756))) (q (q (w 0x3b420d8009041a 0x5cc0bb80c302ca 0x22fc1c1838100d2 0xa284c3250a12) (w 0x45c28446498c92 0x195c36b813b054e 0x14241af89f68a13 0x1b5c09d82a7064a)) (q (w 0x1c3c46b87928a13 0x142609d86570a12 0x261431580f50c85 0x190e4ad833b067a) (w 0xa9c08b85d30a11 0x174e1b982a68a13 0xc407646578a12 0x5cc0bb82bb0186)))))) (q (q (q (q (q (w 0x143444b80690b2e 0x4ec1538117064a 0x2542366c6570a12 0x21040b981770992) (w 0x19041be850d00d2 0xc5c0f588348daf 0x1b5c36648978632 0x142415381170cae)) (q (w 0x195c42287b08a13 0x4ec284871b01aa 0x4ec1bc87428277 0x18043964509854e) (w 0x1b36320873c8caf 0x1cf236bc359075e 0x7b439f85ad0f56 0x192a3d5c60d1136))) (q (q (w 0xcec19e80910456 0x23dc336464b9132 0x198c04048c18006 0x35c067864a8cc7) (w 0x48c36b87270f56 0x1cb418984830e6e 0x4ec15385090cae 0x190a284c2a706e6)) (q (w 0x190e30683130e6e 0xed429588db0e7d 0x190c326847f0b2e 0x1d0c24187ab0e4e) (w 0x226c0eb831306f2 0x121a241c70701aa 0x120a321c46301f6 0x1cb409d82a70a12)))) (q (q (q (w 0x4ec509813b0cae 0x4ec39c85d30a12 0x1cb41bf87428907 0x1cdc39784030d62) (w 0x18fc27785128a13 0x192e4b586208ba7 0x142232bc51b0a85 0x4ee153813b0906)) (q (w 0xf72153c44b09f9 0x11342e843dd8766 0xf6e1d983da8907 0x13fa1efc3b307bd) (w 0xec41e544fd8896 0xf1e1d883c68797 0x93a126c03d0499 0xb44128424f807a))) (q (q (w 0x47601d811c84a3 0x47a090c03b0241 0xe402f411f8076 0x18e01c806280bf) (w 0x6221e4c3b10791 0x113416741898896 0x13fe2ba898a859f 0x139a228c43f08a1)) (q (w 0x110c27244e78886 0x142622285be89cb 0x20722dfc4450b81 0x15e444745c18aca) (w 0x1b5e2bd88b88ba3 0x23d23d5c31b11bd 0x156447c481d8766 0x22e63d889ea911f))))) (q (q (q (q (w 0x2622432c57110c9 0x12a44ba48c78afe 0x190e24e8642919b 0x252a41ec55d1079) (w 0x11142c948db8936 0x237e31f890a8b27 0xbda2c8c9ad0b21 0x194c00142f78076)) (q (w 0x194e33080808007 0x20232ec65d0101 0x1adc20440818cca 0x1976370865c8813) (w 0x234a324c6e30c91 0x1b7c35546618dc6 0x1a2636f86888ccb 0x1b1a347c6df0d1d))) (q (q (w 0x1b2400146ab8d92 0x20636480808007 0x196a204c6c90811 0x1a84339465b8d42) (w 0x19ee350867a8ce7 0x1a4a342c6a10d09 0x1a8434d46938d42 0xec61d880168d37)) (q (w 0x5a206c40d002d 0x105c00b43b38766 0x1a863e78016882f 0x5a35bc769002d) (w 0x1f6400b46c78e9e 0x1b7e3ea80168d93 0x5a370c733002d 0x1f4400b46e38fae)))) (q (q (q (w 0x1d3e3c080168e67 0x5a3b4c7bd002d 0x1c5400b47818f2e 0x5e3e980168e2b) (w 0x1072009c0130839 0x5420e400b8016 0x107637a841c802b 0xf521e9c44107a5)) (q (w 0x11041eb43d58882 0xf7622483dc87af 0xf7a1edc44907b5 0xf412843df8892) (w 0xece01f83b284a3 0x207220ec6fb0839 0x1bdc35046f58892 0x1ade37586b68d43))) (q (q (w 0x1b22363c6e90d8d 0x1c0436f46c98e0a 0x1b8637386e08dbf 0x1cca371c7030dc5) (w 0x1bb43a746e78dfa 0x1cce37987688df7 0x1c523a7c6ef0f01 0x1bfc00b47158dca)) (q (w 0x190e3058642802f 0xa2c14780130e65 0x1f0c147800b0f86 0x5400582208ed3) (w 0xadc15885a70b5a 0x1c601780708443 0x1cfa3c0c3130679 0xdc23cbc72703da))))))))) (q (q (q (q (q (q (q (q (w 0x147c2fa47bd898e 0x173c12486c88f9f 0xc6441a47d18bf6 0x117c05847d3862e) (w 0x7523ebc0590fab 0x1f6614581ff0476 0x1b2a40ec5cd0b29 0x18ec2ef48d38cce)) (q (w 0x18ec28c48e188c2 0x4e413748f588c2 0x1a415848f784e2 0x62c062812091f3) (w 0x20142b387588317 0x242e2e6854a91f7 0xf5a4a5c6050675 0x97a42bc44110ae))) (q (q (w 0x259a4a8c22703b2 0x1b824b9c22b044e 0x22124bac0150026 0xcea4c4c0150026) (w 0x181418d87ab12e6 0x263e17283a09317 0x268e00980150d6d 0x5dc0b980df02c9)) (q (w 0xc34c8280935b 0xa024e6c58d1397 0x1eca34bc14d0d2e 0x2c39949d38c86) (w 0x1bea4ebc0150026 0x27ae00a80130016 0x268a4f7c46708f5 0x3d405f49a38016)))) (q (q (q (w 0x10c12f49f388ce 0x4b4023896693fb 0x2c4c449ff8266 0x15a41dc893c9313) (w 0x157428d85449403 0xf52502c609045e 0xee42984a078cca 0x283616b824e9417)) (q (w 0x5400580130e9d 0xee41f64a0f8f3a 0x644060811e9427 0x1e1c4f5411f868a) (w 0x25d6005897493d7 0x275a500c4a71401 0xdf417949d78f86 0xeac1a24a15875e))) (q (q (w 0x289606180ec9447 0x1b1a513c37d05f5 0x28a600580150026 0x28a2515c2170665) (w 0xefc3244a298eaa 0x273c2fa4a2f88fa 0x28c619081dd0a3e 0x28ce22284430c51)) (q (w 0x67a51ac0bd072d 0x5fc3164a378cfa 0x18540c1862c9473 0x28d62618a349477) (w 0x118c23388c1020d 0x119425e847a947b 0x28e451d812c947f 0xb8c1d04a418c2a))))) (q (q (q (q (w 0x29160cc83a29487 0x18b4523ca3f09c9 0x1b0411b861512b6 0x107c23e4a498d1a) (w 0x841314a4b88f6 0x108423f4a4d8086 0xc843e783c0949f 0x1ae432386550d46)) (q (w 0x163e2c785f494a3 0x1512529c0430265 0x12412f4a558a46 0x37c073871494af) (w 0x814496801494b3 0x11c0cd813294b7 0x37c073888494bb 0x29860ee852e94bf))) (q (q (w 0x11b2531c7d30d65 0x18043bd446d83da 0x299e22d851494cb 0x174a477c5ff11dd) (w 0x115428a45d3895a 0x334079812c94d3 0x2f41b540f38952 0x29b6518883494d7)) (q (w 0x10ea537c0cd01a6 0xc6c1b34a7180de 0x29d62fd8a4094e7 0x29de13181c304c1) (w 0x1b401b4a79906a 0x186452586b894f7 0x98a53ec5eb0c2e 0x26ea53fc04303de)))) (q (q (q (w 0x2a0e2778a819082 0x13ac04780691359 0x1245094a8589e6 0xa7c2128064950f) (w 0x1960ec827b0542 0x145214fc3d30a89 0x25cc19e42a189de 0x89c12e44258676)) (q (w 0x10c35a497383b2 0x2a264b988350d6b 0x289e1a38a27075d 0x2102545ca4b1055) (w 0x2a36286862d09be 0x21e2547c4ad0a25 0x3244254a918fe2 0x2a4e3b688789097))) (q (q (w 0xf02530c51f14c1 0x174c3cc4a95949a 0x18044f289450f42 0x2a5e0bd836c8ba7) (w 0x18044a2863f0f41 0x2a6e02483ea9533 0x5a095c12b14ed 0x2a7639e80df01ce)) (q (w 0x2a7e02380430849 0x41c550c18106cd 0x17cc2f28467153e 0x1a8c1e0847d1126) (w 0x12a435c86470ce6 0x1241f446738086 0x2a8e034850c953f 0x2032552c5fb0c55)))))) (q (q (q (q (q (w 0xd92553c8050c76 0x17dc5534aa98bce 0x184c2c28599154a 0x2a9431d87f8954f) (w 0xe92555c4450fda 0x21e4556c2eb0336 0x133c5538a451556 0x290c30f86210846)) (q (w 0x16ec3154aa78c26 0x2aae2fb87c88b77 0x118c44980f714a1 0x4cc316804309ca) (w 0x17ec0cf8939025a 0x1ae434284a914ea 0x2922557c6610d82 0xc8c23385f50a36))) (q (q (w 0x11e2524ca7f106a 0x16645554a7f88ca 0x29ae1918a6a9563 0x168c14d81e70caa) (w 0x29dc13082631492 0x11c099812f0136 0x12a453a8aaf00ee 0x1acc33086b90bf6)) (q (w 0xd922d1c4090da2 0x195419085f5039a 0x168c06680d308e2 0x1f342fd8ab10d72) (w 0x108c26787c70c76 0x2a9c3e0861f0c42 0x17dc40241cd8c26 0x29dc1308a490da3)))) (q (q (q (w 0x1dc02381330136 0x20242fd8a75155e 0x1fb433086b30c7a 0x1de32084a9073e) (w 0x1e8a524c2270675 0x17dc3ba4ab38bee 0x18f45528976956b 0x2ae632086d0956f)) (q (w 0x1d0c3bc8aa302ed 0x17ec4a287050ff6 0x2ae62cc8ab89547 0x2a8c35c8a310ca9) (w 0x324320863d0fda 0x2adc222866e9577 0x1dc06680d31576 0x2ade13d836a80ef))) (q (q (w 0x5c432a814b0642 0x168c06480cd01a6 0x1fb439e88090d72 0xe7c03b86410c7a) (w 0x188421184cf1572 0x1de30981cd0d3a 0x18aa0e6c5fb1309 0x161443c4ab98b0a)) (q (w 0x29145568aa51577 0x18ec3bf87911486 0x108c267878b0c82 0x235c30f86210f0a) (w 0x76c3244abd8c26 0x1de03b8abc957f 0x161451c82eb10f1 0x17ec55283a30742))))) (q (q (q (q (w 0x133c38f863b0e4a 0x290c30f86210846 0x2af638987190c26 0x1c82560c31b06d9) (w 0x2b162cc8ac38bee 0x24f2563c6410e3d 0x2af2564c3bf03de 0x28f203bc077158e)) (q (w 0x248c49c847d02fa 0x14d251ec4a90772 0x153255ec33303ae 0x5644c44ac78492) (w 0x5c4036806f110a 0x5663d88a5f02ee 0x1ed2079c19901e5 0x23cc565c7bb0c76))) (q (q (w 0x291443c4acd80ee 0x1ebc2678acf9486 0x26745654ad1955a 0x2b2e2cc859d15a2) (w 0x2b2c568c5f70f6d 0x2b3403b87a90e22 0x28e407c812c9597 0x2b4e32087b4959b)) (q (w 0x41a565c0771596 0x5f41f587b907a2 0x248c49c84510ada 0xed41e085390092) (w 0x1afc33686a30b2e 0x26043db861f126a 0xc4c3e984d10c92 0x7b42f685f30632)))) (q (q (q (w 0x261c0eb81eb03b6 0x12a41968a5d0a0e 0xc1409d46bf81aa 0x1ea256ac76514bb) (w 0x2b2c3be86bf15a6 0x2a3a03bc0770e22 0x1bc4d64a8f89de 0x26b627584f313ae)) (q (w 0xfac07883cf0929 0x12dc3df80491246 0x1454289844f08b6 0xbd454249ad935a) (w 0x2aaa565c51513c6 0x1efc02483ed0772 0x26b4565844f08b6 0x26b637987c30952))) (q (q (w 0x14062f984670a01 0x1fb443c85990da1 0xda2569c4d1099e 0x14042fa8323029a) (w 0x162455486630cf2 0x184c2038aa98b0e 0xa843f44ad7899e 0x17d43ed85ff08b6)) (q (w 0xa8623e85270772 0x1fa43fa84ef1335 0x17942f784630a82 0x1fa24cdc4450882) (w 0xc6c242879b1506 0x10f422082a10bce 0x12a44cd86f90886 0x266e2fb8a908543))))))) (q (q (q (q (q (q (w 0xd82150c8790542 0x5dc03483331376 0x227c4f387f486c3 0x1f6c0eb82ab08b6) (w 0x1cdc1f2836102ee 0x10fc220843d0df2 0x11dc2fb8a9110f2 0x184c56b82a10192)) (q (w 0x291456984d1099e 0xa862548aad1486 0x184c3b68aa91525 0x291415084d1099e) (w 0x20d2150caad1486 0x14c4548c6b30a3e 0xd843e481d70b32 0x33406984770bee))) (q (q (w 0x1f1c3b389ad0192 0x1f043e186f30e62 0x133c34e80770542 0x133c43c42a189a2) (w 0x29145218aad09a2 0x111455287f8935b 0x291456b89ac95a7 0x184c5698aad1486)) (q (w 0x2b5e2c28aa4935b 0x19bc3598a6f0b45 0x1f043e685fb1562 0x1a7430982a1135a) (w 0x266a150c4d1099e 0x26b65568a43148a 0x4cc09689390ce5 0x19441a46738952)))) (q (q (q (w 0xb7c33980cd01a6 0x196c3598667033e 0x1952032c6b90d0a 0xd9c021827b0646) (w 0x5f40bd812f06d2 0x196e35c84a90ce6 0x20d4190827b06c9 0x1acc32d80cd01a6)) (q (w 0xdac05e812e84f7 0x79c32a8323019a 0xb9c53b82630536 0x1ae413d8065008e) (w 0x167c2cd89ad0f82 0x184c26784d10542 0x73a150c69d0952 0x20d40e7c22504fa))) (q (q (w 0x17cc2f784670a56 0x89623d847f1592 0xc840ee851f039d 0x89406680d3106a) (w 0x14ac04d8262839f 0x896023847f0266 0x188213ec5c50c71 0xdb2150c6130542)) (q (w 0x19240a6832104fe 0x1cfa13fc65f0cea 0x17bc2a2465b8bee 0xebc18287788d0b) (w 0x299a4d6c34706fe 0x1e743cc8381150a 0x1d8c3d387a10dde 0xc6c537c9ad0e5a))))) (q (q (q (q (w 0x2ac64d685d30bea 0x1e843d283e1121d 0x17f42e989450f46 0x5f449c4ad98c02) (w 0x3e419e4adb9246 0x2b6c5378add8636 0x101c18d842495bf 0x2b8e42088be95c3)) (q (w 0x1bbc3ce8ae5950a 0x1e9c39687630f42 0xc6c4954ae7935a 0x17ec4d68ad895d3) (w 0x119c05e858e95d7 0x7f434389810646 0x1fcc38088be83fb 0x174448787e48b1f))) (q (q (w 0x1f9a2c7c58f134a 0x163c40688090ba2 0x1dbc45f87788b1f 0x29bc117858f0dd6) (w 0x293423e83ed0be6 0x29dc254832503fa 0x7f6575826104c6 0x2b9a2c7c51d0a59)) (q (w 0x243e15e85bb15c2 0x17ec3008a3d1561 0x29ba4d2c5e30bca 0x116c4f34a3d947a) (w 0x1fe43ed87f5060a 0x293643c8a930fda 0x29be18d807f0849 0x1cdc3fc838115c9)))) (q (q (q (w 0x2a4c21e86f90fda 0x2b7c51e8a6f10f2 0x29bc5198aae94df 0x12a456489a5073e) (w 0x2b9c15e8878934b 0x266a537c9ad0f36 0x2b7c537831b1256 0x17443ed492b95d6)) (q (w 0x11043b687f107ca 0xb0c2c94a6f887e 0x67c56d83c0955f 0x191c339867f0d46) (w 0x5f40974ab18cc2 0x19cc5588043033e 0x2ac625486610cfe 0x17cc570c17b06cd))) (q (q (w 0x2ac433f847d033e 0x2ac625486610ce6 0x174a572c5f70fe1 0x2a8c1eb837f153e) (w 0x294254fc5ff0bfa 0x24f4500846f0ba6 0x6254800103ba 0x28f441a804712f9)) (q (w 0x1acc4d68001134a 0x12a4564839f0b46 0xc843008a488003 0x1be451389a50f36) (w 0x133c000843d00f2 0x167c2ce85990c26 0x29d456f40018d3a 0x1acc0e788790b47)))))) (q (q (q (q (q (w 0x11ec23285e5044a 0x150452641cf8952 0x111403e807f1466 0x11941dc81cf0882) (w 0x11fc11285e50bde 0x12a4309800108f6 0x1a742ce85990b3e 0x1aa454f8a6c8003)) (q (w 0x33425486610d66 0x29ca0e7c0c901a6 0x289c0b8879b0296 0x73c21e86f90e6e) (w 0x166430984cf08ee 0x73e064859f0b3a 0x89616482c304b9 0x184c34e81cf0c41))) (q (q (w 0x119c2fa40018002 0x168a2e9c323039f 0x243c13f45a38952 0x2b9c0a68ac084ff) (w 0x19fc15e85bb0cea 0x10c099819f146e 0x9fe254839f04fe 0x27404d862b03f9)) (q (w 0x244023812f0266 0x161c2c485d304fe 0x2bac2d1866f0b0a 0x28cc49541fd8952) (w 0x2bac0fe8079080e 0x79c535883483fb 0x29dc131812f0536 0x19cc558809b008e)))) (q (q (q (w 0x2b9413fc4a90d66 0x133c26881fd0b36 0x434e839f0c26 0x168e35383c083fb) (w 0x18822ddc62b1359 0x2aca0fec61303fa 0x161c2dd85f50636 0x29bc3f645bb8b0a)) (q (w 0x16ee57585bb0cde 0x29e2032c27b00c9 0x1acc032804705ce 0x16ec2cd8ae500cb) (w 0x133c268847708e2 0x334254839f0c26 0x40fe862101a6 0x184c03b82a10d3a))) (q (q (w 0x7f619087ce8003 0xd9213dc3471429 0x16ee30982a18b12 0x19ce34a86d30a11) (w 0xe8233fcae10745 0x1c64521887905d6 0xa040bd83688d2b 0x19fc4c783a30642)) (q (w 0x1c6435c869b0d2a 0x133c30f8ac51486 0x1c4c309862109a2 0x2f40c0814c82f7) (w 0x1ae433d8367067a 0x1c3c300831b0b76 0x187c26784d1144e 0x1c6437286130c42))))) (q (q (q (q (w 0x1dc000817b0e36 0x291455488788003 0x133c2688aad1486 0x188430f87850efe) (w 0x2a320bdc61311ae 0xd7c1bf87910bf6 0x1e1c3768305075e 0x334069806486d3)) (q (w 0x187c2cf859b04fe 0x184c31084d1099e 0x1941b4876080cb 0x184c46b87850f16) (w 0x1dc000817b073e 0x1c3c541871c80cb 0x1ac420185ff0e4a 0x1c3445381c70e3e))) (q (q (w 0x19437287190e36 0x2a12000c0770002 0x2a043d886f1071e 0x2612032c7b10de2) (w 0x207410c417b89be 0xaac154845b0bae 0xd842d38acb0b8a 0x1bc452f815902ee)) (q (w 0x53c4f941598f62 0x1eda079c31f01e6 0x7042fb86551592 0x8141b080c901e6) (w 0x1dc032879302b2 0x1c4425487b10de2 0x19ec000872f0f52 0x3ce2cc8ad080cb)))) (q (q (q (w 0x1e4a0a7c06902ed 0x137c1bf84ef13a6 0x5663d886f115c6 0x3d423e89231529) (w 0x12a43528a8908ce 0x1241e783ea838f 0xb9c16f88788433 0x18042548acd038e)) (q (w 0x1244a841c78d66 0x1ae435186550782 0x2ab4567427f8c8e 0x187c3d487af01e6) (w 0x1c4431084d1099e 0x119c23e42a98002 0x1944c787648557 0x189426887b50d72))) (q (q (w 0x184430787a90f5e 0x4154860d0f76 0x1eec03287b486c3 0x183c21086b90c1a) (w 0x186c4d587af0c22 0x1c4425482a906c2 0x4ac1d240658002 0x1954032876505ca)) (q (w 0x108400f80cd0d72 0xd8430d89ab08f6 0x1ea438884a90f5e 0x184430785eb0002) (w 0x5643da40658552 0x2a1a095c8f30f76 0x299c28a87ad089e 0x5643dd862d09be)))))))) (q (q (q (q (q (q (q (w 0x13443da80f30cde 0x4ac3d78621099e 0x1e4c30082970952 0x3ce3d886f104f6) (w 0x5dc13dc069117d 0x1eec23d80c90e5e 0x3cc2f5860d0c36 0x12a409587b10de2)) (q (w 0x89c093833e81e7 0x34c32a831d12a2 0x5643dd81c7019a 0x188426787b50d72) (w 0x16842cf859b0f5e 0x4ac51387930c02 0x9fa0acc6f10f62 0x26ac23d801f019a))) (q (q (w 0x5642f586110c36 0x167c2d08a270f26 0x4ac07987650b36 0x12a43d787b10de2) (w 0x4388807700ca 0x244c0f28ad480cb 0x1afc03bc7a90de2 0x438880650efa)) (q (w 0x1965538aaa8003 0x116c079c5c70ba9 0x155c3f1880b11f6 0x1d0406f86e28257) (w 0x19bc56b880c82b3 0x1942fb87f10256 0x187c26784d10b2e 0x158430982970c42)))) (q (q (q (w 0x25ea095c5670ad6 0x1f8440381c787b2 0xaa631d827f8ffa 0x196000856700c9) (w 0xd863f083d90ff9 0x14621b4ca8f1001 0x1f9c401845b095a 0x1fb443c44039012)) (q (w 0x118416583108b77 0x171c2a685d50bae 0x1efc4dc87c68597 0x166c2dd43118ad6) (w 0x166c43c45eb8ee6 0xb2c3bb87f50d2b 0x2ab45218a450bd6 0x165c2b085570622))) (q (q (w 0x2a4c56b87788623 0x290c5228ad30d2a 0x17522f5c613155a 0x299c34ac5fb10e2) (w 0x1efc3e687c708b6 0x15ac2ab83110bd6 0x2182188c5970c26 0xc4434e436986d2)) (q (w 0x19431084cf09a2 0x19600086130256 0x1c4a095c63b0e3d 0x1945614311931e) (w 0x23ea032c0010ace 0x1e622f5c6410bee 0x18044f287a5038e 0x12b432187fe8d37))))) (q (q (q (q (w 0x299c3d1851909be 0x1f8c47d8a2708b6 0x17ac2fb87f30e02 0x194561856b0ace) (w 0xeca032c0010ace 0x299c27580130016 0x16942248a830fbe 0x25ec2a98ac70b56)) (q (w 0x9fc1b485c70596 0xb2e2ab85ff0d36 0xa41d883c30025 0xff448283f50b86) (w 0x246c1ec82490a96 0x1f9c401845b095a 0x173c4a287050ff6 0x1e322f5c5fb0bfe))) (q (q (w 0x2a0c3ef46a391ae 0x154c2ea844908b6 0x16b41b485c712f6 0xaa413f869b0596) (w 0x202213fc5ff0aae 0x17ec13f82cb8bd6 0x2a3c3c4427f8aae 0x139c3c884850552)) (q (w 0x19d4552850107aa 0x16142c486ad0d96 0x291443c86670cbe 0x108c2678aad1486) (w 0x1e143c1877f0f16 0x9fc46b861f0c42 0x15ac2b385570d46 0x9fe25486130ac2)))) (q (q (q (w 0x17ec56c837f0595 0x18a43c842a98aae 0x145446f85b509be 0x165c22d86410baa) (w 0x1e1c3c1878f0f16 0xaa446b861f0dda 0x159c2ab827f0d46 0x9fe30985610ad6)) (q (w 0x1c92079c12b01e5 0x16b4079812b8d62 0x116c38c83110e16 0x1c8c2b387210e3e) (w 0x15ac38b85570ac2 0x3cc4e3812a81e7 0x9fc38c870d0e3e 0xe82032c00100ca))) (q (q (w 0x35403b832d04b6 0x1c443db85f70efa 0x6000856700ca 0x1d3a032c49d1121) (w 0x56203bc72d01ce 0x1882079c74101ce 0x19ec35c412b899e 0xd941b38589029a)) (q (w 0x96e1b380bd02b3 0x9fe29685ef08f1 0x20ea154c2d90499 0xc141d742cb8b3e) (w 0xc46302862c85b3 0x27d21b4c4ef0915 0x1922224c30708b2 0xd1222cc31d063e)))))) (q (q (q (q (q (w 0x17b431545018696 0x19ee22d83fe8b13 0xa4a34dc30d11fd 0x7dc19546a383a6) (w 0x1a8e16886a28657 0xf4a21dc4530875 0x119c2a286490d52 0x1e4a352c5e508c6)) (q (w 0x84c4bc46b18c26 0x1afe1a4895c8427 0x3ba365c1b309b9 0x1a9a075c0eb000e) (w 0x1502077c3c10caa 0x118c24243c187a2 0x1bc621783cc8d4f 0x187239bc5c70aa9))) (q (q (w 0x133431047af8bd2 0x40e05a81028f9f 0x207619688970651 0x11ea41dc1ed0a69) (w 0x1ebc2964871899a 0x225e0d9850c9123 0x1f4a46fc677064d 0x346196832701a2)) (q (w 0x164a47fc5e90a59 0x9541934905897a 0x95618983a10676 0x1922487c459067d) (w 0x20aa495c0cd01a6 0x197a4aec59903ba 0x17cc19f49a588b2 0x3ec25083d10912)))) (q (q (q (w 0x89c41c44a18c12 0x1b0427349ad8456 0x183c2cd861e9373 0x274e18085d6938f) (w 0x11e2476c3b911d9 0xf4424249d193a2 0x5560aa84ca93e7 0x27d62e381950c71)) (q (w 0x2806277863b0c71 0x25ea47fc8ff0c3d 0x27d447e4a3d8ada 0x10cc1e448fd93ce) (w 0x219415d8a4d805e 0x25b2528c5ad041e 0x1ca154c91b0552 0x10de0b8816d086e))) (q (q (w 0x24b252fc1a3011d 0x170c2a64a6b8602 0xc2c1a9826e94db 0x29ce2e1896c94df) (w 0x20d252fc1b314bd 0x17c42984a7583c6 0x17c44234a77864e 0xb0c160854294f3)) (q (w 0x5240c281449503 0x2a0e1a88818830b 0x2a161a8810f028d 0x22c2543c3d906d1) (w 0x17b430f48b186a2 0x2a260f9859f064e 0x18f44f3845f117d 0x2a4e184850c951b))))) (q (q (q (q (w 0x14b2548c51d1521 0x237a54ac47d0bde 0x187a54fc59f03e6 0x1872551c60f0b32) (w 0x169c1ce4aa592d6 0x2aa60f28748954f 0x125424584af0239 0x541d986e709de)) (q (w 0xb5c0ea411d8026 0x1ce44ba4ab185a6 0x80c1d985508e73 0x29c1394975842a) (w 0xa41e64ac384de 0x50c01281468053 0x2b2e0318146958b 0x1552566c2490689))) (q (q (w 0x185c1b34acf8b86 0x198c33c8879029a 0x2b4e02d827695a3 0x18e256ac05d04ed) (w 0xa4a56bc44d0896 0x10c41e6429385a6 0x80410886c895b3 0x2b8621885de95bf)) (q (w 0x154571c21504ed 0x2b9e121834495cb 0x2bae02a83c507f1 0x9da342c6850911) (w 0xf41a24aed841a 0x134c2654aef8076 0xebc1c08a5e95e3 0xa9e153849495e7)))) (q (q (q (w 0x256257ac1910689 0x5d24acc55b0a36 0xfc1ed4af782ae 0x21de577887687b7) (w 0x143257cc5710aa1 0xfc42474afb8d96 0xee423e43f1892a 0x2be61218af895fb)) (q (w 0x4420d829306e1 0x4c364416182c2 0x1282149c7fb002a 0xa3c1b844a1845e) (w 0x146c2ad8a0a95ff 0x2c060d887429417 0x2692581c4c509f9 0xa4a4d2c0470086))) (q (q (w 0x1b22149c7fb0016 0x5dc0b8806d02ae 0x2ade3098ab6960b 0xf721cec2070739) (w 0xfc1ef43dd807e 0x1bd601f86f487bf 0x2622038c43300e1 0x1dbc4d147b18f62)) (q (w 0x268e0718a589313 0x251252cc57314e5 0x126c47747d18fa2 0x29ce2be8ae491df) (w 0x2502572c57d15d5 0x16a41ce49418ab6 0x4ae308812a873b 0x29aa154c56f0551))))))) (q (q (q (q (q (q (w 0x15c44ba4a6b8b5e 0x22b625888ac92eb 0x225255bc321156d 0x4435f489595de) (w 0x2bae1a68afa8d7f 0x28b2301c6030c51 0x182c4084a2d8886 0x1a962f786a49023)) (q (w 0x294235fc00f0d7d 0x15c09f4a518602 0x132a583c35915f7 0x170c2ca4b0982b6) (w 0x2862585c28f0b4e 0x172c2eb4a198446 0x2c3e3028780961b 0x6724c8c1ff1321))) (q (q (w 0x76c41a419d8cfa 0xb4c1cc467d83d6 0xb2a1cccaf503aa 0x19c40834b118aba) (w 0x29c4d741078cc6 0x19c601c83af059a 0x1dea4d7c2870561 0xe7c0738b13822e)) (q (w 0x1d3c06f8b12962b 0x169c50787bd0516 0x136c3bd47bd886a 0x1d3c06d80df0e1e) (w 0xadc15d828b03ae 0x5ac266839f0f7a 0x136a3decb15060a 0x1dec38781d7099a)))) (q (q (q (w 0x7443a780db01be 0xc140b582b70576 0xe7c08b41d1962a 0x1ac42cb885889b7) (w 0x1dea0e8c7bd03a2 0x167c32647bd89b6 0xde43d385f70f46 0x13343de88a70f26)) (q (w 0x283a0e8c1d10ec6 0x21423dec4d309aa 0xb40394851862a 0xe9c0c6833302da) (w 0x216648483ae805b 0xbea040c0810db5 0x18f457988590346 0x1ac44f888168347))) (q (q (w 0x1e741bc85c5117e 0x19043de84cd0dde 0xee455947bd8f42 0x116c3cc804907da) (w 0x24942ed8557089e 0x19342cb862b0b6a 0x1ef43d389450c1a 0xd4c38787490952)) (q (w 0x1dec26683af06aa 0x1e840db864109b6 0xc14187802c8f7b 0x13540db87bd05f6) (w 0x74426d877b0f42 0x5c2016c6ef0f3a 0x1e820e8c02d031a 0x168435944db8c82))))) (q (q (q (q (w 0x271c4798323106a 0x18543cd8367156e 0x1e4c0b284bb0f4e 0x640e888bf1132) (w 0x1bbc3ce8073000e 0x5c40a581770ec6 0xb6c2ed41d1805a 0x1e7417d808f0756)) (q (w 0x14543d047bd8dde 0x1ef40c784db1213 0x744216843902e2 0xeba0c7c02d02ee) (w 0x1e7417d81d189b6 0x5c40c7818d0dde 0x10b4484418f805a 0x6540b9802b00e6))) (q (q (w 0xb417d84db031a 0x7443ce86ef031e 0x10b60f9832c80e7 0x10e6377879d1131) (w 0x1ef606d80df06bd 0x1d3c03b80e106bd 0x32442240778f7a 0x10e43c9818f0f7b)) (q (w 0xd4c00087489213 0x24243bd80e3124b 0x10e4039818f005a 0xee42528a9480e7) (w 0x1e4a21cc565031f 0x24260648379108a 0x120c03b829106e1 0x176c2ef856d0af6)))) (q (q (q (w 0xa462cb88f280ef 0x28c21687a300ee 0x1d8c064808702ce 0x1cc1878a090f4e) (w 0x75203bc77b1212 0x1d3c1af820304d2 0x10b409c80250f46 0x1dec064830f0162)) (q (w 0x4e423087a08273 0x1dc0b980c306de 0x1d8c039802d1412 0x1de26d877b1212) (w 0x4e6320817b1081 0xc3c0e8832f00ed 0xa6c30f407780e6 0x5ee18a836b064e))) (q (q (w 0xb43d089450271 0x1d8a039c62700e6 0xd54492413982f6 0x68c0a581390ef6) (w 0x1bbc1bc87930d62 0xb403b81710f3a 0x2039c0730f4e 0xd4c3a48355005a)) (q (w 0x1dc26d82d880ef 0x1ef43bd407780e6 0x21a209cc79300ee 0xc9c30f827903ae) (w 0xc54358830506d6 0x1cc3c980770ef6 0xb409c81710296 0x16bc2d38a0e80ef)))))) (q (q (q (w 0x1a40b9882102b6 0xb4377879d1132 0xb603b8073060a 0xb601681b70f41) (w 0x1ce2ee842b0bad 0x32403bc1d70665 0x4e63d78aa50a5e 0x2b220d1c0cd13dd)) (q (w 0x35423d41d181a6 0x9ee13d817284d3 0x269a215c15b1195 0x16c400a442d8822) (w 0xadc2d7822089b7 0xb6c15785948443 0x63446c839b1562 0x5444c88cf06e2))) (w 0x3c215806f00d2 0x2af8516 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8117405154332609019945),(1,222653386473476),(5,1053962173398220933),(9,1053962173398220947),(10,1053962173398220963),(11,123156175143044),(20,125358017388681),(22,106115087179830),(47,756688309946753156),(48,4706014259377751952948559950749830),(49,900812294115631236),(50,47833319415828),(56,108312365498509),(57,1153052362061488304),(58,300845505733192607123278528083850012336273),(59,101167217672229),(64,1652863947285708816),(76,3837319124235667931153),(85,113261577248902),(104,218256615178265),(117,98966516727957),(119,30225949719762041823182852),(121,1035927430970384486),(129,10256632915856673923093),(131,212949262803023434589264822288),(132,716157013416116371),(139,14831583285),(142,42373889006630359676255567456345555030),(143,7896035226495579521173),(144,963870386419851410),(149,91),(156,55617265910073566033576024),(157,6494033124651220598837),(167,8117346603139205333137),(170,999920078253449373),(172,2474723869777776980332158415781906),(176,120409074008211),(189,549471593689358362),(194,7969822189595405746312),(196,1004400035360940166),(197,117659959255191),(199,486445941139251220),(206,2877899259225504415760),(209,50583440662547),(227,1148545463832207561),(230,1040478),(231,549504032302317587),(232,3837377679275214446597),(254,4501537034272000925731),(265,1031430429688012948),(268,60147896844955885601366041),(271,1026915284316102803),(272,539804123449756548447537004684),(274,499956736397221924),(294,819750800968704162),(295,1035923583082487970),(296,126456052408487),(298,531460493849042985),(301,2474723869777776980332158415781911),(308,414379549733068825),(317,5172559204815262458004066079555718),(318,140754603040990),(319,3984965149814021619780),(324,633883637500336694137533497496),(328,1941631),(329,1144042962843959422),(335,807172572763133262769930436646),(336,549499085104046130),(339,9371954913971772022934),(340,69823915659915026832359586),(341,48383075188755),(343,7600900826617349382285),(357,468429893160771625),(359,1076457628526428294),(364,1153027619828375712),(374,23575861470594267242283024),(377,7600927850414807957638),(379,633887566915096821853643268240),(381,927847637989965958),(392,69827176415287),(405,454892702778163205),(432,1040454672580264008),(436,1148541614534877382),(458,9408852908467798933657),(459,3320567072149536391172),(460,628931575259332240216985731235),(462,1058471818326024355),(472,887298196832829572),(473,109412279795844),(480,35667370430758769427931209),(483,125358017413317),(484,112163609419908),(485,125357748953220),(486,125358017388676),(489,179226167279687),(490,179227241021511),(491,179227241136199),(493,14362935495),(494,15436677319),(495,15436792007),(504,1049460773398061206),(513,77380624392205599041568840),(516,1824016129241759820),(518,923326993851793540),(523,986377388634980484),(524,1058434982672908420),(526,128657491853447),(530,292177425354199280776185511940),(533,986391134342504605),(534,15772418269),(539,51989713908682455394680964),(540,59380406493204),(541,8707854107422362206348),(548,1153052360249286801),(552,184723389906960),(555,60755016468759768793817233),(556,216057726263300),(566,3984965149811403989012),(577,1144045712696983726),(585,6383294111765882896529),(592,3800421132487614603289),(620,5973172277),(621,71637488919837449932611747),(622,9445602261633785397393),(626,1576312102422495262),(627,1576329145188302878),(638,1144036915530088606),(639,15503581353),(640,824258248752439446),(641,3691421721),(643,3557179417),(644,1648378493627318318),(646,927847638392504454),(670,927838841628508294),(681,130857454854279),(708,69826908110899),(711,486447590608248900),(712,633895425966095133300089233584),(713,4095654622005155168302),(721,15052993565896005427204),(731,727947130590235460932083179554),(733,67703757013528611200942096),(735,1648386740300103726),(736,900820541996081253),(743,17047535735),(744,1031448023216431277),(745,549504032302391315),(757,9371990950467184025672),(769,572024230268092503),(791,8523726942),(792,48383075459092),(801,51682885427225),(802,30224768984008544149979140),(803,1751958535203831884),(804,216056316706820),(805,6174736404),(806,8523710556),(807,1148541614467506329),(808,1806001730732277836),(809,1783468336479453200),(810,224852409729028),(811,4353927054535982620710),(813,12147982436),(814,1751943139087859728),(815,1765453937969971216),(816,1769972933713313868),(817,1805986334616305680),(818,3252551),(819,1842015131635269648),(823,32947139744651717431099436),(824,77378853383190529407377545),(825,1346637318593495086),(826,3219739),(827,486445941139071012),(829,8560302678878136598664),(830,1787958191875989522),(831,549474892626935839),(834,292185285143085369019565654038),(836,3252517),(839,3252519),(841,3350823),(842,77379960363496781145694330),(843,2150158261098418866108090116431890),(845,927838841360072838),(846,884795),(848,900808995714924616),(849,128654404575399),(850,31435871713097896750759940),(851,531476438982516806),(853,3318111),(855,923334692245422220),(856,102266796204086),(857,1783483732595425356),(858,3837138964855463813125),(859,774708206148550700),(860,1837526928123871308),(863,7896030721796641939608),(867,756693807639068712),(868,1144003375592931454),(869,9445602261633785372817),(870,17248559260),(871,64874877460518),(872,15033868388),(875,1031425481348817032),(876,3837386668332527419400),(879,1026909785281298532),(880,89070912028804),(881,1035916984536039526),(883,963859390498111574),(888,125359158239364),(890,128107467563177),(893,810737003167514676),(906,729666712316706840),(921,864780198695960640),(923,140203236311206),(924,128657491853468),(935,819744202422255670),(948,65893984305373307922112576),(960,64874877460502),(971,1026913084486623269),(981,69822948237334),(983,7248568412),(984,1053962173263855674),(990,9999704117),(999,1810554),(1000,1144006124372000887),(1001,218256615301124),(1002,7416383839136319111304),(1003,7416383839136856023180),(1004,842273747243442339),(1013,486445941139251236),(1032,423386749323370518),(1033,495453140528062505),(1034,454914145805549641),(1035,9445804952208077758609),(1036,8523224525002375504008),(1037,7379512873936181411912),(1038,218256615219220),(1039,8301962670360853979270),(1040,8707705472689860993164),(1041,9445602257235738886297),(1042,9445804950009054306449),(1043,1450049),(1044,995408229403304106),(1045,32039854985043495507607556),(1046,105565600006289),(1047,77379960363470937186582646),(1048,3691421716),(1049,3959857188),(1050,218255339962372),(1051,1148527860974526515),(1052,23575750736078931398623236),(1053,3984965149812410720297),(1054,486445391383207977),(1055,8707655931444088512657),(1056,9445746397716004733073),(1057,71335257271255916770336908),(1058,3959857172),(1059,55528894382121),(1060,8560118005452541993105),(1061,108311895277650),(1062,56628540227625),(1063,14362542169),(1064,55529297059885),(1065,486444289992499236),(1066,29140413947945),(1067,3763523139640452431888),(1068,77380661222661497512263814),(1069,1810540),(1070,1941725),(1071,1049448671051579432),(1072,126457260343401),(1073,8301962670360853946502),(1074,8707903660212067082409),(1075,6174728260),(1077,9445777926758532939921),(1078,35667370430758769427669033),(1079,122060556427423),(1080,121501941121044),(1081,1071983720276500646),(1082,66496823744054705210744882),(1083,7896035226495579521170),(1084,32039854985043496313012240),(1085,9445804950007913652393),(1086,833265447134036008),(1087,8560284664479895593158),(1088,68009493813736415738118280),(1089,1026909235994984512),(1090,837758600931737658),(1091,833258850064269364),(1092,97318120980524),(1093,7121258459103539544200),(1094,8707908161613006905520),(1095,59380540940324),(1096,486445941139406916),(1097,5839028244),(1098,7600887321315891134608),(1099,7600927853712537526406),(1100,927847638660939910),(1101,30240126828564),(1102,574469467638996418572978274436),(1103,56631627382820),(1104,828762948092846230),(1105,70124191579785292424700040),(1106,8412580045369423429668),(1107,753723),(1108,8188108845),(1109,8523653165),(1110,1040449724912951449),(1111,3837377679277832085574),(1112,70126220757662197494259848),(1113,8560118012050081652872),(1114,70126146975189502417723528),(1115,7600900820019675529350),(1116,1053966022695403578),(1117,8560118008751278309512),(1118,8707705472689861066915),(1119,1148531167630327942),(1120,153384153923588),(1121,6778748973),(1122,62266210636771150550663302),(1123,905324691513983121),(1124,68009493651589786521206920),(1126,29139205824520),(1127,1148531167227674758),(1128,1153027618821636249),(1129,1580806353247780880),(1130,842259452048605331),(1131,3959857177),(1132,927844339857621126),(1133,6174728212),(1134,753715),(1135,486445941139087396),(1136,9408902454662380519569),(1137,88521223381056),(1138,9445881511201578803369),(1139,62266579616690819971522694),(1140,8523595827),(1141,69822948196394),(1142,55530236583961),(1143,6308945942),(1144,499958389490360388),(1145,1040492),(1146,9408852908468805566609),(1147,70124191552762045392953493),(1148,6494033130150792765585),(1149,125359359328361),(1150,633902377658438747448021467270),(1151,59380608049220),(1152,1318977),(1153,8302025743848535761049),(1154,33551602663468981058895918),(1155,129208187412678),(1157,1148547113166889158),(1158,539807145985594446414204797064),(1159,14499672296930857369604),(1160,1153052361323290800),(1161,3557064729),(1162,3800358072196287201288),(1163,3800484172986323378212),(1164,59380608049188),(1165,1040457422434017446),(1166,968375087236694169),(1167,32439150157865),(1168,486445941139406884),(1169,328785314464317460),(1171,128655344099495),(1172,35667149065323534627561513),(1173,216056316764181),(1174,8707786537483153735837),(1175,9445795929614049476777),(1176,9445795942808658911401),(1177,11073445941),(1178,396361851749179417),(1179,995415928669397190),(1180,328785314934104084),(1181,454911946715111444),(1182,3837377679277026476052),(1183,972895730301067417),(1184,59380540940361),(1185,50583441170500),(1186,17047142519),(1187,1144013821423296638),(1188,56628808704041),(1189,69822679760934),(1190,1004422576154566802),(1191,55529297059881),(1192,3837170490052855488520),(1193,4353927054535982620742),(1194,1153051260939010159),(1195,6899875012220552437900),(1196,4353895527688249614374),(1197,47832447205401),(1198,2211032737889676698726549285912580),(1199,752158315597078536),(1200,118210788769887),(1201,6174449689),(1202,65289410679062857581273236),(1203,193135270555792614949463916548),(1204,3691421732),(1205,67626139844628),(1206,1071984270166909129),(1207,31133492715770148257153028),(1208,7248511027),(1209,3837170491702391414819),(1210,8523427179288354660498),(1211,139650124464228),(1212,869294245227561108),(1213,140203303690438),(1214,3246874668697624141832),(1215,5571448183400665071686),(1216,213857293451268),(1217,8117346601489669456017),(1218,8523792478),(1219,6174449684),(1220,1053962173263740972),(1221,314460346208932596312183013380),(1222,8117409653533988520083),(1223,4362444841),(1224,842268249416843427),(1225,6899875012220888047756),(1226,864760401983127606),(1227,91817140215858),(1228,837765198806908986),(1229,448166334445281627679515459600),(1230,1040476),(1231,7986389012),(1232,1810559),(1233,815240603533221912),(1234,193135270740314107678650736649),(1236,531473140380385302),(1237,6174736452),(1238,193135270371347694958948777988),(1239,6899875013320668119180),(1240,62870636635070971071570060),(1241,9408852906269715390617),(1242,131400163344502),(1243,7600927850414539522182),(1244,1765480329537863710),(1245,1148531166959239302),(1246,30240126902313),(1247,8191327264457341984921),(1248,55617339931263982684496008),(1249,109962438172777),(1250,76774390473361221768429626),(1251,876589),(1252,7969822190145161576469),(1253,32038231518424479794610180),(1254,33549388792942766262992900),(1255,468429892154064917),(1256,59379802636356),(1257,9445804952208547356841),(1258,3691397142),(1259,1053962173263904832),(1260,3691421718),(1261,10133889077),(1262,1040453574210543817),(1263,55529028624425),(1264,9408852900770680676486),(1265,9445881512850846253229),(1266,14362787959),(1267,9445881510651823202480),(1268,1013420427010170904),(1269,1053962173263806516),(1270,122604070322294),(1273,35667112131297494145056841),(1274,140754603008159),(1275,1013416031379914912),(1276,1013416031379890336),(1277,56628540252201),(1278,3837107435809445978117),(1279,14623090117770467913338498048474644484),(1280,140203706294487),(1281,15033630809),(1282,463926291654434857),(1283,218259903807559),(1284,139650460467345),(1285,56631627423780),(1286,126455112851618),(1287,1053962173263822902),(1288,7600927855912634654854),(1289,3837377679277832085512),(1290,633887566915096829551097151622),(1291,1044961020786090153),(1292,127558851878951),(1293,9408902454662783312048),(1294,29620711947609596695445539),(1295,15034024025),(1296,1044961020786090148),(1297,1157531219388579990),(1298,810733155279609988),(1299,77378853383189981060923526),(1300,1053962173263708200),(1301,828761848849531013),(1302,38387305910397901178519568),(1303,118780688415802055211515922),(1304,302093036734689081968336068629),(1305,69827176611919),(1306,3505034512886631948292),(1307,2877980331165824040976),(1308,572024230804463647),(1309,572022027821768727),(1310,140203236565190),(1311,52232909946900),(1312,38387748600715076633305108),(1313,4362461225),(1314,4362330137),(1315,12913148741945569558548),(1316,531454995955261475),(1317,48384015179796),(1318,13423386765),(1319,490942942824472596),(1320,1040457421427155113),(1321,3246811622151467204613),(1322,4353900032386247475235),(1323,3837251552646923583513),(1324,129208120172745),(1325,4787228088294237820824163638861981),(1326,7121222423157345353781),(1327,7600927848764735201414),(1328,486445941138989091),(1329,32039854985043496782946308),(1330,100067638698036),(1331,9445746397716005068960),(1332,9445746397716005101728),(1333,923333042709495965),(1334,129208187412646),(1335,8560158544446459527332),(1336,71334740861516989100040349),(1337,8449514110450958409861),(1338,14647169687227289714692),(1339,468429891147571236),(1340,55531981414441),(1341,59243748473242993550229637),(1342,15053097155284907286548),(1343,50583642505284),(1344,4353900032388126613551),(1345,8523220017553987543176),(1346,65288746528717261757423752),(1347,9408879932815349309641),(1348,6778429485),(1349,2150158273793542082237284663574532),(1350,77077544324046700810731654),(1351,77380661308244735919988896),(1352,30529029805962833669799940),(1353,7600927853713611366534),(1354,3984965149813753020436),(1355,4501271293853754990623),(1356,141300197671031),(1357,31435318297265438485454873),(1358,123157450342549),(1359,57181383073837),(1360,549471593487917079),(1361,876645),(1362,59379802636308),(1363,1058442681066487971),(1364,6715371477258046119973),(1365,105565263790144),(1366,35736879570961),(1367,4095654622005155168305),(1370,99517345857580),(1372,572024230805086315),(1373,274855635270704175495799619600),(1374,55617266090219750353051716),(1375,14499379555258429751300),(1376,549471593823551514),(1377,8560118005452542083217),(1378,7969822190145161576581),(1379,1071984270166646947),(1380,3837377679275214405637),(1381,4381495706021261492624337459609732),(1382,1040432681274597526),(1383,129208120033446),(1384,1825610005946546371162061075005456),(1385,70125113957525223174865041),(1386,70125113957525223174865049),(1387,17181958351),(1388,130307430326404),(1389,328785314866995220),(1390,531457195313979417),(1391,9371761233896812986494),(1392,9445777915215808602288),(1393,70126146975193350909526149),(1394,8449545644995675234437),(1395,1040432681274646678),(1396,531457195314110505),(1397,77378853383189980255592582),(1398,70124486732196270763475077),(1399,12349530247),(1400,1013431976647172250),(1401,633902376736042987621539094662),(1402,101167352037535),(1403,8117409651884117090444),(1404,1040457421293019305),(1405,55616823422429918951276689),(1406,454911946379567124),(1407,129205167038618),(1408,1144038011216011390),(1409,1144036915731415198),(1410,5152276789468475225108085965226110),(1411,58336906516562834594365585),(1412,999920078253678749),(1413,129208119943341),(1414,9445881513402212679855),(1415,69822679785494),(1416,463926293533401129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1a2d8c31312b5 0x16a426d48698742 0x231226dc2070572 0x2316007899305fe) (w 0x40a465c23d1321 0x40e06b80cf1182 0x23062f885e30675 0x242623180fb0911)) (q (w 0x882492c43502e5 0x232c15782b1040a 0x3c215828b1422 0xd042f383389323) (w 0x202c0f6878e8673 0x264e07183328683 0x269e21585a70029 0x54c4d3853d056d))) (q (q (w 0x3c14582af06e2 0x1f2c48b8794934f 0x136c0eb83a10f92 0xb74215828b055e) (w 0x27be2d782b889b7 0x269c14582af09b6 0xa2c15786ae89b7 0x1aba26dc4db134e)) (q (w 0xa2c35749f18a7a 0xb741d0874c9563 0xabc4d384db1562 0xae40a9892489b7) (w 0x2ac26d81ff118a 0x3c14582af1562 0x284435742b9934e 0x3c14582af0572)))) (q (q (q (w 0x35439042b9934e 0xae41c389f089b7 0x3c14582af134e 0x1abe10289ee8573) (w 0x2ac0b984d510d1 0x27c4110815305ba 0xa2c15789a70d5e 0x2644465800f0856)) (q (w 0x159c3a340ab8572 0xe1404742af8f1a 0xc6c4a542b995ea 0x1abe56b87fa8857) (w 0x3d419f486991e6 0x17dc3c348c5863e 0x1ce40db8514924b 0x112c205861d099a))) (q (q (w 0x18342098415088e 0x1fec31d87ee8817 0x7cc447441391e6 0xe6e313839a882b) (w 0xcfa4a5c2e910f1 0x165c2094991816a 0x10aa209c59710d2 0x17ec3574869845e)) (q (w 0x14544d087fa8d5f 0x1fbc32081bd06fe 0x2492225c4470896 0x1f74024826303ca) (w 0x102c2cf87f30af2 0x1dbc1bf87fb05ba 0x1c6c2ab8641060a 0x113432085db0896))))) (q (q (q (q (w 0x1fca225c4470826 0x112c3f7471b8bee 0x1c6c3c3444b8f86 0x155c12e81e903ca) (w 0x1c6e182876f05ba 0x1c6a3c3c59f111d 0x1e742b687f7045e 0x2b5c20587fa8e37)) (q (w 0x190438d87f30b3e 0xcea205c3050ede 0x102c2ed471b8636 0x113422587ef0c82) (w 0x102e3e18413088e 0x1fba225c20b12f1 0x1d5418585db0c82 0x111c22687c30816))) (q (q (w 0x8bc19c440b8826 0x1dbe1dc89aa8eab 0x113431d88270bb5 0x14523cec413088e) (w 0x18ec3fd47dd832e 0x21e2357c5fb0d5e 0x108c25e8a390136 0x26741d185850586)) (q (w 0xe84316862b11e6 0x10f43ce87fb0c1a 0x102e20587ef0d5e 0xcb221ecab90d65) (w 0x79419646af81ae 0x1fce08583448f3b 0x19043e188270bb1 0x113422384130baa)))) (q (q (q (w 0x1f72205c40b0fde 0x74c1264413899a 0x1136140836a888f 0x7e23e1c1c31071) (w 0x4ea001c0030d16 0xf3c1f4468b85fa 0x1fbe0da81768fbb 0x2c223fbc0a500bd)) (q (w 0xc40bb47fb89a6 0x20a603782b11052 0x5b40bb84c702c9 0x207e205881e82cb) (w 0x2262047c40b011d 0x102c46c48398816 0x22de20588b69133 0x239a431c40b10c5))) (q (q (w 0x102c17d48d98816 0x2256205889485f7 0x271229ec40b0a79 0x102c17b48e78816) (w 0x249620589e085ef 0x233a45fc40b117d 0x102c4dd48cf8816 0x1436205850c934f)) (q (w 0x284200ac40b0029 0x102c17949bb8816 0x4e205801285e7 0x2852005c40b0015) (w 0x102c51349c58816 0x27be2058a5a93c3 0x297a34dc40b0d35 0x102c47e49f18816)))))) (q (q (q (q (q (w 0x225e205889691fb 0x2a32508c40b15d5 0x102c08e4a158816 0x289e2058a92823b) (w 0x9ea42cc40b10b1 0x102c579427b8816 0x886205822094b7 0x19c24dbc40b136d)) (q (w 0x102c05546718816 0xae620582b88157 0x2002205c6070f3d 0x102a52fc7a50c16) (w 0x1532205ca5f0c12 0x18243d04a5f8b8e 0x25044034a8d900e 0x3544cf4a93900a))) (q (q (w 0x2ac61ee848a933f 0x1a82559c5cb011d 0x15cc0e34ab7802a 0x2ae62b9897a838f) (w 0x2b5e2e385730ba9 0x200243bc24910ed 0x2802575c3db147a 0x211c3ff4af38b8e)) (q (w 0x2c562f38aeb1627 0x1b8a4eec4ad13b9 0x2c5e00980150016 0x1f8a58cc37f0f41) (w 0x1b9a58dc56b0ace 0x2c760058013002a 0x297a58fc4ad0a2d 0xb43964b218aea)))) (q (q (q (w 0x17f42ff88009647 0x2c9e2e68554964b 0x2ca62ba85c70a9d 0x1bd42a64b2b87b6) (w 0x2bcc4f246f58aaa 0x2cbe2748292965b 0x2b9a598c585155d 0x6b40a44b3386a2)) (q (w 0x2cde02c808e966b 0x269a59ac0591669 0x178c2984b3995de 0x740678abe9677) (w 0x2afe2f38329064e 0x175a45ac23b1169 0x115a59ec5d5015e 0x2ce222bc307035a))) (q (q (w 0x1a6c40c4b3f86a2 0x476005811c9683 0x1b7a5a1c1110725 0x2d160058013002a) (w 0x1c525a3c1ad011d 0x38453d4b498026 0x13d627a863894f7 0x23a4e9c57513a5)) (q (w 0x135a5a5c1b9034e 0x10bc0bb4b4d885e 0x1f725a7c3c900de 0x188449f804108ee) (w 0x129419480c90282 0x251408985e10bce 0x267c39285ff1006 0x20242f5856b0bf6))))) (q (q (q (q (w 0x44c2b68b330ebe 0x1c942ff8803128a 0x211a2f5c5fb133e 0x2d462fd880d0bce) (w 0x44c5a88b330ebd 0x1c942ff8803128a 0x17ae2f585fb133e 0x1c942f584af1011)) (q (w 0x17ec2ff8803133e 0x2d4606d87428bd7 0x17ac58085fb1011 0x17ae2fd899f0e4a) (w 0x17ac579899f0e3d 0x2c064cf85ff0e3a 0xf925a9c5e7064d 0x1ff25aac5d9089e))) (q (q (w 0x14f45aa4b578bfe 0x1dcc23b859709f6 0x2154310861f091e 0x15b451e8553079e) (w 0x1f842b583290b8e 0x179c08988ad143e 0x2d5c58085eb0bc2 0x2ae227dc6010f42)) (q (w 0xee42a9c7e106c2 0x23ec40281ed1676 0x13ec12985eb0bfe 0x42c06d88c889f7) (w 0x14e41e283ef0766 0x173448585a9158e 0x6c41ca43ef8ade 0x134c26a8b1c872b)))) (q (q (q (w 0x27942ff83ef072a 0x75c0f2877115d6 0x1cec2f585fd16a6 0x17fc2f38b130bfe) (w 0xfbe2f589b3072b 0x1ab423b83d707d1 0x52432a86210082 0xca40d880c9019e)) (q (w 0x1e642b584a50e5a 0x2d4c0f581db150e 0x17842f383ef06b6 0x94c2ff85fd064a) (w 0x17ac58084fb072a 0x12cc58a435b8c02 0x17f44cf871d16ae 0xe561ad85eb0bfe))) (q (q (w 0xd6c2f581c70971 0x26422843ef872a 0x108c23b83d707ca 0x187c31086a90d7a) (w 0x1f842b58329157e 0x17842f383ef0962 0xd6c24b85ff0bfa 0x17ac1ca8af3072a)) (q (w 0x2c00a8b4886b7 0xd6c1bf85ea872b 0xd6c3008b2287df 0x24cc458435b87de) (w 0x1ecc595805d0aee 0x267c38e85eb0712 0x17fc1ad87570486 0xd6e1ad875887df))))))) (q (q (q (q (q (q (w 0xd6c1218b210bd5 0xfba1adc6010f42 0x2cb42f5835b15e6 0x1e921adc5eb06b6) (w 0x1c8c59286010c9e 0x17f440385cf133e 0x4443b435b86b6 0x90c100839887df)) (q (w 0x2a8412d44fb8692 0x81410b86c884b7 0x75c13182e50ef2 0x36c07086e685cb) (w 0x90c2ba85508adf 0x17ae01380628b53 0x193e0428187027e 0x36451889810cd1))) (q (q (w 0x21de0f586ae8cd3 0x22b65778af50d35 0x18aa485c0e10df5 0x22ac3b949818c1a) (w 0x5940c6816c933f 0x2a1e29e82ba9367 0x340ab8493011d 0x2a8601c8b368927)) (q (w 0x5b255fc3d10e69 0xbac0ce4ac78342 0x19ba575c3a10746 0x16b45434b018c1e) (w 0x28365068500950f 0x4fa589c1a1168d 0x23a58ac057035a 0x38458a813f0342)))) (q (q (q (w 0x25844c241a180a2 0x1b9a4b0c4b107ba 0x5a58ec2010422 0x240409f4b2581b6) (w 0x2c960708b249657 0x5a596c69b04d9 0x9b259bc2010422 0xd445954b3b847e)) (q (w 0xbc417f808e9657 0x1cba5a3c1ff04da 0x29444a4b49908a 0x44c052c1450286) (w 0x2c4628d8b1096a7 0x1e2c5aac0e30e79 0x2b1e0a98ac696af 0x7525acca790a61))) (q (q (w 0x22ac3684b5b84f2 0x42c06d814496bb 0x51c056889496bf 0xfec1e2889d0216) (w 0xd442be88b507fa 0x25d445843fb80ba 0x51244ec2430ae2 0x29ea0a2c0dd0216)) (q (w 0xca2458c3c50436 0x31a53dc319019e 0xee43b542a7854e 0x131c5a64b618eea) (w 0x1b40bb816d006e 0x2d8e1df8530969b 0x23525b2c4230a69 0x8bc4ac4b67821a))))) (q (q (q (q (w 0x2d9e06d8b6696d3 0x412458c0531161 0x87437141058cda 0x7bc5b142098412) (w 0x19b610288bc843b 0x14c245ec5890675 0x8bc32b4b639522 0x55c57f801296d7)) (q (w 0x446088848c96db 0x58a515c0e51455 0x14c01b4163831a 0x58e0b1837096df) (w 0xc9a5b8c5f70f15 0x26ba5b9c7d303be 0x1043ee49af85e2 0x18ba5bac2730aa2))) (q (q (w 0xaaa317c4450886 0x35c19542ab819e 0x254e2ac89528657 0xd5c5bbc20b1325) (w 0xcca5bdc73b16f3 0x3241994b7d8416 0x2cd40c2808e96ff 0x7cc4b44b3581c6)) (q (w 0x2e0e0be819c9703 0x26c1618a390339 0x2e1631583a10746 0x1f1c30687ed0246) (w 0x2e2635483d4970f 0x1b3c04d82c10f85 0x26a23e1c3a10746 0x3943644b899712)))) (q (q (q (w 0x2e1c4044b8b81ba 0x2e362c3861e970f 0x743c080b50f85 0x107e20f8b648f03) (w 0x23cc01087d30879 0x133c268832d126a 0xca430689630be6 0x1c7c3f680d51406)) (q (w 0x119c0a6443d970e 0x133c53147c388ca 0x20fa49ac9870652 0x16ea531c899060e) (w 0x16ee2118585099e 0x19ba49ac9c71269 0x252a5b2c1ed03ca 0x157c1eb494b938e))) (q (q (w 0xdb21f3c3e707da 0x2bd459643ed84f2 0x2e3e2ce861c965b 0x98a5c8c5990c39) (w 0x177a5c9c0490ad6 0x86c5434b958b5a 0x294e0698a52950f 0x18aa5bfcb7f08fd)) (q (w 0x187a50cc42b1432 0x29145218aad0b76 0x1c7c306862b133a 0x16ee1cf8627170e) (w 0xbb2556c19b0cbd 0xe841d1809b0586 0x1fb4306862b148a 0xe7c2dd8b870e3e)))))) (q (q (q (q (q (w 0x2d743c545bb8c4e 0x16ec313839f087a 0x85c10286c6887b 0x84435b45bb8e8a) (w 0x16ee2dd820b0402 0x118c4f9c49913e5 0x1cfc5bb8774948b 0x15541e7848896bb)) (q (w 0x242e06d890a8913 0x2dde0d880e30291 0x15fc34d8ad3011d 0x4540a880c695a7) (w 0x2b4c11f826e822b 0xcb20a8c57f0d36 0x5fc5754b9788ee 0x1e02575ca430746))) (q (q (w 0x13545b64b9982fa 0x1a445b4b9b89a6 0x2e7e0248260973b 0x2e860ab8b9b02e1) (w 0x5c403681570df5 0x8d25d1c0ab02ee 0x164a5d2c3650392 0x5fc0ce4ba78986)) (q (w 0x2eae1b7816c9753 0x180a5d6c2c90b25 0x180e3f484450886 0x2ade009800b156d) (w 0x2ab249dc4991275 0x165c2ea4aad8332 0x2e3e2688b8e975f 0x2dda575caeb0c59)))) (q (q (q (w 0x3c44d44bb180ba 0x2ec62598bb09767 0xe8c4188b9912d1 0x116419e4b0f961e) (w 0xec08d808e9733 0x2ede18c8328976b 0x111a5dcc05704d9 0xd544c942d185a2)) (q (w 0x242e071890a888f 0x205a367c35b0d9d 0x6e458348178c82 0x5161a58144960f) (w 0x29124acc60712b1 0x18f442c4a458c0e 0x2d1e0078b4690b3 0x2daa5b4c60b16d1))) (q (q (w 0x140d0455d8aba 0x2a1e0028a868343 0x25aec35716b9 0x2ac582400184a6) (w 0xae657782b8960b 0x952327c1910c9d 0x2bbc596425586b6 0x12262ff8488965b)) (q (w 0x5ea2aec6090ab9 0x15943f5417b8c26 0x1fae170894a8c13 0xe8c1d0809b1751) (w 0x2dae07086e29297 0xc6c30a8ba50855 0x28e42f6833c974b 0x12b41ee4ba982fa))))) (q (q (q (q (w 0x18142c4895a9777 0x2b9e1a48ae68b13 0xdbc076803111f1 0x16742964bbd82ae) (w 0x142434986dc977f 0x18ac164858d174a 0x1b7618d842b11d6 0x2a5d2c42302b1)) (q (w 0xd41d84bc189aa 0x2f160d48a849787 0x29c622a85af14e1 0x11a625e84690909) (w 0x23a242c6051431 0x14842a04825904a 0x1aec2284a198b0a 0x2eac47c465d8cba))) (q (q (w 0x166c35c4bab80d2 0x12f4598459b8b42 0x2cc6479899d0846 0x8925e3c31b12b5) (w 0x13443374bc98a56 0x2d660f68b589797 0x2d62459c05d1165 0x10f25acc1ed172e)) (q (w 0xee4318443d8bf6 0x1438a4b97894a 0x17ec5c24bcd801a 0x15fc2ee4bcf8c1a) (w 0x29fe2678a7e97a3 0x2f4e296842308f1 0x18342fd862f1709 0x2ec61ab8bb0970b)))) (q (q (q (w 0x22ce1ab857f1165 0xcb25b9cb731069 0x2f565b980d703e2 0x1b8a5e7c719179d) (w 0x2ac3b14bd78156 0x2bdc5ce8ba097b3 0x14b257bc00d01be 0x29fc548853112ba)) (q (w 0x2e761a4815092bb 0x28ca5edc05b0161 0x2e8c3b04a338c1a 0xb0c55d4ba38e56) (w 0x23cc31584cf09a2 0x26c0cc860d133a 0x17ec51983a10746 0x13441de89aa8587))) (q (q (w 0x183c21086509577 0x4ac31086251356 0x2f7e26f864297bb 0x21e4268859d0c49) (w 0x18925f0c12b1546 0x1b425f1c4d10b42 0x18442fa4be58b3e 0x2fa62ff86a697cf)) (q (w 0x1fa25edc69b17b5 0x21025f5c4410d4e 0x21e25f6c81f09aa 0x4ac4154bef8fd2) (w 0x2fce2218bea97e3 0x165c49a8a630ee5 0x18c430f81d70042 0x13443da873d1226)))))))) (q (q (q (q (q (q (q (w 0xca44c385ed062a 0x1bfc3f680d50952 0x298e232847a926b 0x2fd65f1812b0fd5) (w 0x171408e4bf78742 0x21042698bed023b 0x13545344bed903e 0x22e426587b094d3)) (q (w 0x18e439785c514d2 0x20b44cc4bf989de 0x28045fc82db031a 0x1ed41d181970c76) (w 0x1a5a416c39f0f66 0x130423d46978532 0x29f41b3814d0f86 0x66c55686670cea))) (q (q (w 0xe8407a81250582 0xcf419d8add0746 0x29f618d86010952 0xb140e484070d2d) (w 0xe84095861f01ea 0x2b741b3836514fa 0xc6c300833d0676 0xb0446941c98c26)) (q (w 0x190c19c844109ce 0xb1624e80fb1212 0x1a5e53384b70a25 0x283a469c7cf0001) (w 0x207c0c68a6915e2 0x17142e586ef0726 0xe7c4168a010392 0x1752416c63b09de)))) (q (q (q (w 0x28ba53ec5ab0af2 0x2fd41764a2f9256 0xe8c1d081990336 0x55c5cd8af6955b) (w 0x28041c6811c95e3 0x47627784810ff6 0xe8c0cb8a69105a 0x20b631d848109de)) (q (w 0x29a63c485030f3d 0x2bde3c785b10f49 0x144c3bd84cd04d1 0xf445f484df1212) (w 0x1e62134c49d08c6 0x2bdc13487830b62 0x102c53483a3032e 0x1cb2134c123096e))) (q (q (w 0x2426395840b8a06 0x23b43d1482d905a 0x66c162877b0f32 0xe8c1d0812b0332) (w 0x29a41348a3d13ca 0xb0c31d882d07b6 0x1e2c28187a084d3 0x47426a8a8e905b)) (q (w 0x140c162877d0f12 0x18ec16186010392 0x6640cb812b0742 0x283a08ec3a30336) (w 0x299c53889e309d6 0x2fd426683b50ec6 0x1e6c06a89630c62 0x66416e811d0ef6))))) (q (q (q (q (w 0x12a41d183a1032e 0x9a4484845b0c76 0x2f2c30f411d905a 0x17a428d85210c42) (w 0x137c52241c98256 0x116c2778b1e84d3 0xe243d9482d8c76 0x3ba484c507062a)) (q (w 0x18c430f80210a56 0x17b418b83191226 0x12744b184d10a0e 0x20b406a83e11212) (w 0x1972077c3a3032e 0x19761f483eb076e 0xfe249ac9350f15 0xc543c94a0f80b6))) (q (q (w 0x16c43fe4a678626 0x29c65dd848e94d3 0xfc624a83f107b9 0x24ba538ca710929) (w 0x29a43c5492f88be 0x104c4d54a698f42 0x1cfc39a83b90746 0x6440478bed08c2)) (q (w 0x12041ee84950076 0x104e2e584ef0c76 0xda2547c9011059 0x2a3c1ee8413092e) (w 0x2a0455643699402 0x201428d85590742 0x104e40387ed151a 0xe8c19c812907d1)))) (q (q (q (w 0x1e8440285650772 0x2bcc1b441298952 0x88c09443698bee 0x25ec2a683cf06c2) (w 0xda420985750b8e 0x4a62fb848104a6 0x6640cd8a4317c1 0x1fb440284138746)) (q (w 0x17dc09483690eb2 0x133445388b88253 0x2ed41d181971082 0x28042e584ef04fa) (w 0x2bcc538863b0712 0x4a6094836989de 0x66c1d08a8117c1 0x146c2ac83a30332))) (q (q (w 0x11441f248b98bfa 0x191c33286bb07ae 0xe8c551819b0d66 0x159409589ab09a2) (w 0x201c2a986bb8772 0x12a43f688051172 0x4a62fb84810252 0x4a408e83691269)) (q (w 0xda61ea89a88253 0xaf431d88fd0fbd 0x22e45f088010d76 0x12a409486fd0ffe) (w 0x20922a9c3a105ba 0x18ec2e389f50aea 0xaf417187a50e92 0x1e8c3778be11172)))))) (q (q (q (q (q (w 0xe840958553058a 0x6640cd85f717e6 0x12a416183a3023a 0xe8208ec12913ca) (w 0x66c5f083390582 0x3ec40283a30332 0x1ff43f687a10bee 0x476094811d14d2)) (q (w 0xe242cb869d0f65 0x1aec23087df15ae 0x474254863b134e 0x22e440087fd0dfa) (w 0x17dc3ff81290fd2 0x269a162c1290f12 0x1774230845b0dee 0x2ab45228a810aae))) (q (q (w 0x1a5c00084df0c6e 0x236c5fa84cd0392 0xe8c0cc81970246 0xe8416e812917e6) (w 0xe2431d84a90bfe 0x13345ee4553823a 0x137c27386970d8a 0x4942a946c58256)) (q (w 0x2fcc31d86c511de 0xb0c09481970332 0x17fc1d184a90246 0x17dc3c74553858a) (w 0x23d44d348259016 0x28f455c8701096e 0x236c2668553104a 0x23bc5f48125079e)))) (q (q (q (w 0xb0c091863b0d8a 0xe8c0cc8197023a 0x12a416285ff17e6 0x1b4449a45538252) (w 0x1aca2a9c11d0aa6 0x292c49d88b9140e 0x1b144778be9024a 0x6645f9812b1546)) (q (w 0xb0c09183a3032e 0x18ec2ff84630952 0xb162a982c50252 0xb8c3ac82430de9) (w 0x201c5f085c70742 0xe8c45c81990336 0x4a42a982c50fda 0x139c5f442c5823a))) (q (q (w 0x198433286c107aa 0x118c525893b0d66 0x4a4484811c8aa7 0xf4437b46c5858a) (w 0x137c4d38be90e06 0x65c2898a3d11ea 0x18ec26684b707b6 0x261c07785f90746)) (q (w 0x12a40948123126a 0xb1406a8325023a 0x12e455840ef8d8a 0xe8c0cc8bf6823b) (w 0x4a616180ef0ff2 0xb0c07787f90825 0x277452c8b2e858b 0x154c40186bb0fce))))) (q (q (q (q (w 0x82c535812b1546 0x4a41d187790332 0x203c3a188090952 0xb143af87f91172) (w 0xb0c07785f7101a 0xd2419c87a68827 0x2f8419983a10582 0x66c06481250416)) (q (w 0xe8c20987790332 0x2034162875f0252 0x3bc16187f90bee 0x23644108172824b) (w 0x65c3d387bb0b5a 0xc4c18a82dd0ef2 0xe8409483a3099a 0x1e442fc89630a0e))) (q (q (w 0xb0c3a18705024a 0x83401b40ef81de 0xbfc5d5404f809e 0x1072092c08f103e) (w 0x1bf2094c4d509a6 0x1fea0ccc03f092a 0x13e40aa419b89d6 0x210c034808e82ab)) (q (w 0x39c06f86c88583 0xb161a48b7c8587 0x19120fbc1f714e9 0x32c5b944138386) (w 0x9ba24ac7d30652 0x90c59444b98406 0x496106812489f3 0xe822a9c5ab0bbd)))) (q (q (q (w 0x7c406842e185c2 0x2042df40d1892a 0x157c2a24081888a 0x2e1a24ac5ff07a2) (w 0x9da35dc1bb1696 0xa6417646c58af6 0xd9433f83a1057e 0x1a7214cc6130c3e)) (q (w 0x230c3db42bf8b3e 0xbb631086130eca 0x1bd655189c70ee9 0x1fee0f4859f1231) (w 0x263c3ae481f8ace 0x1dda421c7770f96 0x1d3245cc775113e 0x230e3e4876703d2))) (q (q (w 0x2e5205cc0b90be9 0x8ec5a348f58af6 0xd94163862a9213 0x258e46389a6926b) (w 0xada4eec37513e1 0x2d6a15bc28f1376 0xc6c19d83650446 0x108c50c866e93cb)) (q (w 0xe82500c61f0c42 0x17ec4c2862b1662 0x117c2ee4a078c1a 0x29a63078b909433) (w 0x2e7a4d9c1871365 0x222413b4a718ac6 0x17d253ac1d703e6 0x134423c4a8d8c26))))))) (q (q (q (q (q (q (w 0x2ab630a862a951f 0x272a558c2230d9d 0x18ac2c681c5016e 0x24d400e88eb06ce) (w 0x7165628aca816f 0x23ae1d781b91071 0xf32248c10d0921 0x2532219c02f0866)) (q (w 0x12446644c98992 0x2f8c09586b2926b 0x272e5b9894d938e 0x17d2565ca7b01ae) (w 0x1fbc44c44bf897e 0x6d40a747ef91b2 0x1742bb827291b3 0x2bde24d8be88aef))) (q (q (w 0x2fc258fc4710be9 0x32c5db4b2994f6 0x2cbe2c385f48197 0x41a598c34b16a5) (w 0x2572083c857045e 0x18aa42bcb8f0772 0x34c49e4b47844a 0x2df602c813e96b7)) (q (w 0x1d0406484cd0fdd 0xc9c19687b911ba 0x1e942cf8777129e 0x1e3c1a089691232) (w 0xd0640585670e06 0xd6c5948471165d 0x211418a86210846 0x24664ee81728fdf)))) (q (q (q (w 0xe7c1a381170f1d 0x112c1278a22929f 0x31400881170f1e 0x1a41d7816d02ca) (w 0xdcc286837b05e6 0xe7c381894f06fa 0x23642864165836e 0xa020b2c70302ca)) (q (w 0x236611386738ce6 0xdb4315858d0ce5 0xc6c306842b044e 0x81437146738c0a) (w 0x3bc391494f842e 0xca25c8c0e31447 0xc6c33f89690f02 0x2f42608ba4972b))) (q (q (w 0xd9c33f861f0c42 0x184c18d8601067a 0x2cfa5cdc7f5017b 0x2e7e1a8810b162a) (w 0xd4411d8bb9167d 0x440858a0c974b 0x207c104880a941b 0xccc104c94f0eee)) (q (w 0x2eae0778b84929f 0x27025dac80f0f96 0x2ddc3a049c181ba 0x2ed44038b3f00ae) (w 0x1f2c07787230696 0x1d04071894e96ef 0x1c8c1a5875d141a 0x23fa4a7c7cb01de))))) (q (q (q (q (w 0x2de43bb88ff8b3e 0x1f942b283b90e82 0x201c4a78b770966 0xc9441280ef0e46) (w 0x38c3a0494f8f96 0x25844a7834716a6 0xdfc2e7880f0226 0x22ac3bb4961929e)) (q (w 0xdfc40788250416 0x234a5bbc325129e 0x2ddc3ae87410366 0x184c381850d12c2) (w 0x2dde4a783730f72 0x68c5daca691055 0x451f81c1099a 0xccc0d980c901e6))) (q (q (w 0x7444c28b8f0e82 0x12a41a387f50ace 0x143441289610e46 0x1ee430985cf0e06) (w 0x253c1bf880f06e6 0x4725dbcb77064a 0x8ec136805b0c82 0xd1c3a080f31422)) (q (w 0x26dc5bb850d12c2 0x253c1be8bb70eba 0x184c2e789ed0e06 0xdfc40783730f72) (w 0xd1c5bb8333129e 0xd1c199411d929e 0x20922e7c0f3129e 0x2dde1928961903e)))) (q (q (q (w 0x201c3a080f302c9 0x8245bb80110eee 0x167c3bb40f3929e 0x5962fb820b1016) (w 0x187c0b280f30eb9 0x25843bb40f38c26 0x253c28683250606 0x14340df83af0e06)) (q (w 0x19044a783470e06 0x111c3a04165929e 0x173c0b2875d0d7e 0x4744a780f3100e) (w 0x47651383ae81e7 0x253c07983730f71 0x5961df883481e7 0x20922e7c641100d))) (q (q (w 0x8c440494f864a 0x6444d9864f086e 0xc3c10f818d06ee 0x1494381830505f6) (w 0xebc22380e3129e 0x94c2e78723035e 0x1ee41bc880e8047 0x4fa21bc6130c1a)) (q (w 0x1d7413586cb05ee 0x111c1d788070046 0x173c39181af01c6 0x89c5da40238e82) (w 0x18042f9833b0fea 0x18ac5348bac84d7 0x18d41f8827485ef 0x22fc4db86cb00b6)))))) (q (q (q (q (q (w 0x1d7417b880f0706 0x1f94078822304d6 0xee41df833d0676 0x20042f98465077a) (w 0x1c0c46d847b08fe 0x12a430081a3086e 0xe044f8885884d7 0x116436943f18e06)) (q (w 0x149c16485090bea 0x203c326862b14d2 0x9ac069843707e2 0xfc6254860108f2) (w 0x1ee42cf88d50b75 0x49c18d867704be 0xfc419c833b01e2 0x32419981d7139e))) (q (q (w 0x8c300874104d6 0x203a093c0f30f4a 0x1b041bc84e511d2 0xc7418d8a2f0f72) (w 0xcec07c80f501f6 0x9ae25486010672 0x25740bf84770259 0xb2411a865f03a2)) (q (w 0x203c048862b11d2 0x1ee434683791072 0xc7c19b831b145e 0x10dc3fa8703063a) (w 0x1804267826b09a2 0x34c23e42358952 0x147407a882b077e 0x8d42fa833d0a3e)))) (q (q (q (w 0x12a430084370fea 0x1dda11ac4cf09a2 0x11bc54a859f13f2 0x201c0db823508e2) (w 0x12a407987a5024e 0x27da011c7410046 0xc2c4038127836e 0x1d0401185670eba)) (q (w 0x24944164023929e 0xd542548722846b 0x1aac523426b8046 0x142436986db1256) (w 0x4266864d0b0a 0x18ac1138741036e 0x2b74574842b130a 0xd4c3ae83550e46))) (q (q (w 0x8c07987a50c02 0x1ee421b848104d6 0x244083865c87e3 0xcf419d80f5117e) (w 0x21840248add15d2 0xfc440782350fca 0xd5439187f50e06 0x8c30083530eba)) (q (w 0x1ee418d848104d6 0x1932083c0f30f4a 0x210440b84cd0b2e 0x137c2da83a91072) (w 0xde440789850c56 0x18043818437020e 0x190401180f30f4a 0x1a0c0cf8130820f))))) (q (q (q (q (w 0x2442718663134a 0x1ee41bc8839101e 0xce4408831b0456 0xe7c3fa870312b6) (w 0x41c400875d01f6 0xd4c1aa872304d6 0x201c07987a50046 0x167c0f489208047)) (q (w 0x9ae30a862c820f 0x1ee21f8c0270161 0x1f2c07987a51736 0x288c3e540f38046) (w 0x2e8442144378046 0x6c45c8875d0412 0x1f2c21b88070e82 0x1822104c0f30046))) (q (q (w 0x1f943bb85cf8b3e 0x17dc5d88b791016 0x1d0440381d70412 0x2f043714209886e) (w 0x2bc44c1830713c6 0x118440f87770156 0xd5c467819b0eba 0x18ec1048333104a)) (q (w 0xc943818b85101e 0x8c3e58b91100e 0x10dc09180f30e82 0x3ce23188148047) (w 0x12e2104c0691071 0x14457144378476 0xebc18788388973 0x2f5a331c9dd0cbb)))) (q (q (q (w 0xeba341c0db01c2 0xc44ab46ab9376 0x54c0b380ed05e6 0x1aca018c0eb0186) (w 0xd6413b40eb83ee 0x8419640ed80ba 0x2d2a318c0d70c62 0x15c59f46cb86f6)) (q (w 0x82638182088db7 0x2da04ac09507d5 0xc448c40b78c2a 0x49c3a0403182ee) (w 0x3bc3e588070616 0x6dc1d741278e46 0x1ee448f8777060a 0x8c3c787030cc6))) (q (q (w 0x201c32081270eba 0x1c8c07787cb0e82 0x1c0c1048030824f 0x6dc42287b9022e) (w 0x8c3c780d50e82 0x1c8c07787cb100e 0x7941a6875c8063 0x1e3c28189130f4a)) (q (w 0x3bc3e581270046 0xc43bb41278e46 0xbd45864031824e 0x954092875c824f) (w 0x1e9456387030716 0x48c5c2880f0712 0x1b8c03680230f1e 0x6c434180ab1742))))))))) (q (q (q (q (q (q (q (q (w 0x1ddc3a088070062 0x188212ac98f024b 0xc9c2f686e396b2 0x8c1a088068e47) (w 0x95612a875c8683 0x8c3c78a890249 0x238455985d6824b 0x2c5a400c63b0d36)) (q (w 0x201c2d285ab0336 0x66c1c688008337 0x954092880b0af6 0x49640387410e06) (w 0x48c0928b85101d 0x2b2c19441258062 0x1ee418a87f50337 0x956011878f024a))) (q (q (w 0x35c19381e30fdd 0x184c18a8b970c3e 0x5244848b6a9003 0xd4436d8b5f178a) (w 0x205640380310362 0x12cc40a83410eb9 0x2e6c3d288010fca 0x1fd45c2880f0e82)) (q (w 0x1e3c0188123100e 0x1ddc09287b90046 0x1dda1a0c52504aa 0x1e941a882550dae) (w 0x1ee41a0880b1736 0x203a12ac031024a 0x1e9412a86db140e 0x4943dc80311736)))) (q (q (q (w 0xd060ed87ee84ab 0xca430f832701ae 0xc5430982550eba 0x1e3c3fa81250f72) (w 0xd0430f41258046 0x5da12ac6131066 0x1f2c0de86830412 0x8264038031024a)) (q (w 0x1ee21a0ca7b1395 0x1a2c104875d04aa 0x45c3a083410eee 0x1f2c0de87f50e06) (w 0xc44038631024a 0x826011878f092e 0x1a0e09283050f95 0xc2c3a0c8550eb9))) (q (q (w 0x4943e580230f1e 0x1e3c18a86830eee 0x1b7440746838046 0x94c28688bf0f4a) (w 0x8c3c7835b0e06 0x11843a081250f96 0x1a0c09d87771206 0x6f438183150c26)) (q (w 0x82440380310f96 0x494011878f022e 0x240c23088388d07 0x201c01887cb0e06) (w 0x8c3c781170412 0x8e34187b9024a 0x1b82018c0150529 0x4960078005001a))))) (q (q (q (q (w 0x141b980ef0e65 0x3c5e6800f001a 0xd4457586e88413 0x1be430682090246) (w 0xdcc39985fb068a 0x1c14007800d000a 0x266401d803d0712 0x1bbc04580890106)) (q (w 0x4fc1a886e88113 0x32406b81b104aa 0xec00683290dc2 0xe437c800f000a) (w 0x1bb404483150dde 0xf4377803b0a02 0x3c002800d002e 0x22c0778bcc8117))) (q (q (w 0xd1c577408b801e 0x21d437042098dde 0xca44ce80c9099a 0x2bbc1d4837f0e0a) (w 0x1bbc0078005001a 0x82437683150c26 0x226044808b0de6 0x137c27789850e09)) (q (w 0x1bf437f808b891a 0x180401f803b0936 0x20c2104c4970112 0x23744ad42958192) (w 0x74421246838112 0x1b6602486d88dbb 0x3c002800d002d 0x1bc0ad841c8ddf)))) (q (q (q (w 0x97a20ec17702e2 0x4fa04bc25d012e 0xec376890b06aa 0x1bfe0d78039001e) (w 0x1a0a381c7370e05 0x1b8437f8bcd099a 0xc940078005001a 0x120434b86ee8d07)) (q (w 0x3c5e6864309be 0x1a0c0db86410112 0x3c37083250dfe 0x1a0e3778005001a) (w 0x3c01d89a31191 0x3437086e50072 0x1a5e077800f000a 0xfc51e884d0045))) (q (q (w 0xf4449446ff8112 0x28f437f80230be2 0x180434b86f7007e 0x4fc1ab86e90112) (w 0xe401d86ef0362 0x3bc37286e11346 0x1400686c90e66 0x2da438146ff801e)) (q (w 0xfc01e86ff0e02 0xd5c37486970dee 0xec37781b1027e 0x22437089a30072) (w 0x1a0c39980ef0dca 0x3c002800d0d92 0x4fc1ab89c31756 0x1a5c37089a30362)))))) (q (q (q (q (q (w 0x1b9437780390076 0x14341873301de 0x239a341c00f001a 0x137c277870504d6) (w 0x1804041803b0332 0x1bbc04486830dfa 0x12bc04540838de6 0x1bf404180ef0dca)) (q (w 0x180401f803b0d06 0x1bb2041c6ef0112 0x3444280830f7a 0x1ba2045c00f000a) (w 0x1b9409f835904aa 0x1be401d85030c62 0x82404186ed0072 0x3400288850112))) (q (q (w 0x22c37781b7001e 0x6660be83a28117 0x20cc422878113b2 0x180404186ed0df2) (w 0x1400688850112 0x22c3704209801e 0x1400682090de6 0x27ec011408b801e)) (q (w 0x1adc5a78a210ada 0x1ba44ef88550e02 0x1b944f4813f06b2 0x75c37081b70a06) (w 0x3419483270192 0xe400780050076 0x20c37683130dde 0x298a002c6f30112)))) (q (q (q (w 0x5fc3c0400d899e 0x140c4f486f7148a 0xc9c00286ef0df2 0xc4c19480c90c02) (w 0xe8c04480830dda 0xf45938023000a 0x12bc372400f807e 0x1bf4277848d0a06)) (q (w 0x1bbc01f803b001e 0x3e04480830dda 0x1be40078b0f0e09 0x22430080830dda) (w 0x2404002400f800a 0x1bac37c8340800b 0x32400e8005083a 0x3c0948329064e))) (q (q (w 0x1bb4189808b024a 0x1604486ef0106 0x3e185857b0bbd 0x8a01cc5a50ba9) (w 0x2064011403b8ada 0xfe29d83dc807b 0xf7a041c53b0905 0x171c01140898a76)) (q (w 0x4962a580228117 0x8a094c5510045 0x153c01142098a9a 0xf7e2aa802287bb) (w 0x942127c53b049d 0x15cc01142518a76 0x120e29d8580883b 0x8a2a5c5710045))))) (q (q (q (q (w 0x90c011454d8aea 0x153e2e180228487 0x8a2a8c5cd0045 0xf6401145558b92) (w 0x926124802287b3 0x8a11ec23d0045 0x90401145498a92 0x92e12580228483)) (q (w 0x8a123c2470045 0x25ec011456d9236 0x15ce4f380228ae3 0x21822bac8650045) (w 0x13fc01145818a76 0x170e50d802289ff 0x8a1b0c3610045 0x27d401145c7947a))) (q (q (w 0x173653680228b93 0x8a341ca590045 0x25b401142a98552 0x1b9647e80228d2f) (w 0x8a374ca510045 0x25d401146eb942a 0x1bbe56780228ddb 0x8a379c8cb0045)) (q (w 0x2ccc01146f79616 0x1bf657980228df3 0x8a0e3c1c70045 0x2b5c01146ff9572) (w 0x1c0e5a080228e03 0x2a4a382c9d30045 0x21cc01147418a76 0xfbe1f780228ebb)))) (q (q (q (w 0x8a27dc4fb0045 0x22740114777959a 0x16a62d480228f1f 0x8a3d2cb750045) (w 0x2b9c01147b995f2 0x122624480228f97 0x8a3f2c9070045 0x121401147f59506)) (q (w 0x13e627c8022890b 0x22e2403ca5f0045 0x2c84011480b8a76 0x15de2bb8022901f) (w 0x2832011c7370045 0x117c507453b8a76 0x2c8c3ca47378afe 0x1e4c5ec872c902b))) (q (q (w 0x340d1882a902f 0x13042cd481983a2 0x184c30f88a702f6 0x166e1e98a5482f7) (w 0x23a412c1e90c11 0x1441c408f800a 0x210600288989073 0x218a421c005116d)) (q (w 0x140c44861800a 0x18600280608313 0xb3a17dc00505f5 0x1429e42cf800a) (w 0x218e00288be8a7b 0x269a432c005119d 0x142864873800a 0x4ee002813a8a1b))))))) (q (q (q (q (q (q (w 0x1062206c0050819 0x1420b4419800a 0xec600283b0882f 0x2712179c00505e5) (w 0x144f04881800a 0x1a6e002869a9133 0x1b9244ec00513e1 0x1444b46e5800a)) (q (w 0x22de0028a10912f 0x2162375c0050dd5 0x1413d4859800a 0x22e60028a5a84f7) (w 0x1c0a45fc005136d 0x145a54703800a 0xfee00283fa9193 0x542465c0051669))) (q (q (w 0x145694151800a 0x23560028b9c919f 0xb02470c00517b5 0x1434542c1800a) (w 0x239e00288ea8d17 0x258a474c0051785 0x1458948eb800a 0x240e00289dc91fb)) (q (w 0x1aea15bc005056d 0x1448c46bb800a 0x8d60028234920f 0x198a32ec0050cb9) (w 0x143554663800a 0x1b2e00286ca8d57 0x297208ec0050239 0x2ac0b14005800a)))) (q (q (q (w 0xbca0b1c0110516 0x69e35588e7034e 0x246615580d71521 0x1e0248dc0fb0f55) (w 0x43c04741998332 0x90c2bb47818342 0xc3c286491f86a2 0x2496365834f075e)) (q (w 0x219416688730725 0x18e42eb8b3d032a 0xe4e2a683dc859b 0x7121eec08b0c71) (w 0x2c945de41c5821e 0x6cc0bb8907153a 0x1cf441c80690156 0x2a7409d878a9253))) (q (q (w 0x2ac41c81b3073e 0x85c110494f8e7a 0x131c00b88f9041a 0x253c0b6849306de) (w 0xdd405580691252 0x1cf441c81b306ee 0x170c03985b28367 0x131e01d880680e7)) (q (w 0x25a41a0c1f10681 0x2c64403c7730fda 0x24a607787c691f3 0x261247cc71f11f2) (w 0x271c2d086b3097a 0x23e4404899d11e6 0x1dcc1ad87ed01a2 0x231c28640d18e3e))))) (q (q (q (q (w 0x1ed2463c243069a 0xd0441988f98712 0xc540cd43418fda 0xd043b9494f8f6a) (w 0x10521a0c8070f42 0x1741ed44158b3e 0x255e1a884f90e06 0x2e1c3f68373129d)) (q (w 0x4fa4a7c7a106b6 0x253a4b0c8e3164a 0x1dcc40380d10682 0x1d6447d87fa81a3) (w 0x3443c587730f96 0x3445ab4341900a 0x253e583850c900f 0x201c4a782cb0eb1))) (q (q (w 0x1dcc1a085590a36 0x3443c585f7100a 0x23ec3fd88048683 0x111c59b85f70eb2) (w 0x1e2c1a0810b0ee6 0x1b421a0c73d01a2 0x23e45c348079622 0x187c1a085e10c26)) (q (w 0x1dcc068878b17ca 0x178645488048683 0x23cc0958be304b5 0x22a6306831b0f56) (w 0x3443c5881f0da1 0x1dca368c7590ee6 0x20222f0c60d0bc2 0x38c1098805133e)))) (q (q (q (w 0x18045c3873d0da2 0x3443c583410f42 0xd540d7885891f3 0x253e068878b11f2) (w 0x253c3e3898f0ee5 0xc6c3da494f8eb2 0x1cf24b1c379109a 0x6e4431494f929e)) (q (w 0x265c407496d90b2 0x180419981d7111e 0x1e8430f85ed06ae 0x1e2c4a788f90682) (w 0xc6c546434181a2 0x253e0688b7091f3 0x253c402859f0681 0x3443c58b550ee6))) (q (q (w 0x203e11e880e8683 0x80411e854d14dd 0x25ee41e875892eb 0x223a4cbc67712b5) (w 0x20f43ac835300ee 0x1dcc2fb88050b3e 0x202203bc0d10f16 0x2a44267864d0dd6)) (q (w 0x2cc3f083bf077a 0x2cdc30485350a5e 0x167c3f6897903ae 0x1e2c3b985f7100a) (w 0x25e6185807701a2 0x20224ccc63d0dc9 0x1f844cc89a391e6 0xc2c27f89790aca)))))) (q (q (q (q (q (w 0x1dcc2fb88050b3e 0x25e603b80d10f16 0x20244ccc5b51301 0x1ff420e81c70d2e) (w 0x7a441289970fc2 0x1dc4bc875911f6 0x167c1a0871f0c02 0x3443c585f7100a)) (q (w 0x46459b40778ee6 0x90c2d48a6f07b6 0x1b442a687cb118e 0x1dc3d080d10f16) (w 0x1dc4bc897a80ef 0x1dcc2fb88050b3e 0x1d6203bc0d10f16 0x3443c58773100e))) (q (q (w 0x16a61118a6e8233 0x8e4404889d10b1 0x1dc39e8a9d133e 0x3443c5811906a6) (w 0x15fc3a087e08473 0x1dcc2cf811914de 0x1b46068878b100a 0x8e436882011539)) (q (w 0x1dc068878b100a 0x2a7208cc94f0232 0x46403b823992ea 0x4a2368c0d10f16) (w 0x265c3f08361083a 0x23ec2cf81e9104a 0x1c7c3b985f7100a 0x1e2c3ac81190682)))) (q (q (q (w 0x1b441b987a101a2 0x19dc04b842486c3 0x23ec2cf81e91592 0x1e8430085f7100a) (w 0x32425487730fda 0x1c7c368875900ee 0x88c068878b0682 0x92454e442586c2)) (q (w 0x1e2c1b084250da3 0xd8608c807701a2 0x1dc06886d10f15 0x20943f044258232) (w 0x201417d86e50b3e 0x1d642fb85c90702 0x3443c581190ee6 0x202411c86d18c7a))) (q (q (w 0x1fb421287a11152 0x1dc068878b0ee6 0x8e61b087b50232 0xc2c2a685cd00e5) (w 0x18f404584c70da2 0x1fb43d088a91012 0xd843da81190ee6 0x2cdc53740738472)) (q (w 0x1e2c1a280c10a9a 0x8e4039811901a2 0x15b43f040c180ee 0x3043ac89230bc2) (w 0x47c1bf80f11012 0x1c7c11c8073068a 0x46403b80c90682 0x3443c58077065e))))) (q (q (q (q (w 0x1ce1a0871f1252 0x1de0eb88330f15 0x3063da80730416 0x2b52068c9270569) (w 0x1bc06841198afe 0x288413783c90822 0x201436b857b00a2 0x1e2c08c87e11002)) (q (w 0x1fb4180873d16f2 0x187c2cb80c100e6 0x1ed430980ef0e3e 0x1e8408987ca8183) (w 0x17fc300878b0ffa 0x1e8211cc35b0bfa 0xd5c1a8878b172a 0x1c7c3f682390182))) (q (q (w 0x3063da861301de 0x1cf44ed8b1510c9 0x2e1c06088310192 0xd6c1cf80ef0e3e) (w 0x8e41c487a08473 0x3bc38f8b870182 0xcf2060c35b073e 0xd6c4b483290332)) (q (w 0x1e843f681998626 0x3bc38f80c106a2 0x1e2c5bc873c8183 0x3bc38f80730182) (w 0x229c26688748183 0x1ed43de83150c26 0x238c5bc878b0366 0x1cc06087c705fa)))) (q (q (q (w 0x8e446b871e8473 0x1e8421588088683 0x1a4111823b10c6 0x112c54e82b103aa) (w 0x3043e382fd0416 0x2a644f2436180e6 0x4bc07888a10f42 0xd840e9888b0082)) (q (w 0xd4c0648a9d0952 0xd043c5820b0896 0x1c7c03980c10f8e 0xd9211cc6130472) (w 0x1e8418d861304f2 0x3043e38239116e 0x1a443189a28473 0xbf415982b10b2e))) (q (q (w 0x8e406087c700e6 0x8e41b080768683 0x240c09d40778682 0x8e603987c705fa) (w 0xd060398a9d0895 0x2ac1a082390f15 0x3043e380770f6a 0x23a03bc73d00e6)) (q (w 0xa9a060c2ff05e2 0x1f8425a83b90fba 0x50c0208059092e 0x42c28683ad027e) (w 0xccc1028217002e 0x20141bf892516aa 0x1f1c03985f711f6 0x2c04310423980ee)))))))) (q (q (q (q (q (q (q (w 0xee41db86250256 0x1fb43f08a1f1356 0x25b2153c073052e 0x21343d0434186aa) (w 0xd8603b87590712 0xa7e11486a9053d 0x29a41dc88190cc2 0x11ec2f7800d08fe)) (q (w 0xede5b8880486cb 0x1096077837f0f8d 0x1f1c21289630f41 0x1c7c03b875901de) (w 0x85c0ab8016884b 0x16bc037892d02da 0x20e225ac0730156 0x135a263c07300d2))) (q (q (w 0x131c0b6817702b6 0x143c58a9d096a 0xc1439e80ab1206 0xb0225ac0730f8e) (w 0x19342cb837b06fa 0x1d6400084cd085a 0x1f1c182873d00ee 0x1c7c07784b500e6)) (q (w 0x1f1c39e8897085b 0x12d43da88690f42 0x1094404871f01de 0x12d2212c0770eb2) (w 0x19ca25ac71f01de 0x20142ce82f70986 0x19344c2842b15d2 0x1e843c584cd0bee)))) (q (q (q (w 0x17ec21680050002 0x1dc3ac8073052e 0x109438f80ef0f8e 0xbde25a87b50c26) (w 0x17dc40288fb0db9 0xd7c04886010636 0x22e41bf88630f42 0x1fb417b88090c7a)) (q (w 0xc1439e80770eb2 0x1cc38f80ef0f8e 0xbde50184b50f6a 0x109607783810f8d) (w 0x294c49c80cd10ad 0x257423b899c885b 0x184c5c78567019a 0x262c1bd87a0898f))) (q (q (w 0x1d643f68133008e 0x131c1db44d780ee 0x202452984d701aa 0xbdc0cb889d084a) (w 0x1dc3ac87ed1406 0x1c7c07787c70e7a 0x2e1a17bc4b50f6a 0x121dbc38906e6)) (q (w 0x20245c3843d035e 0x109617b873d00e6 0x95612a80d70651 0xc5403b87590fda) (w 0x17f41db87b5096b 0xedc4fd87a0876f 0xede03b875905ee 0xe841d182e31705))))) (q (q (q (q (w 0x1f8450f8856898f 0xd8422b85ed063e 0x201428d821d10ca 0x1fb41c485f70f42) (w 0x15842fe8b8700e6 0x227a1b0c0770eb2 0x20ac0ee81fd08de 0x17dc4028aa3043a)) (q (w 0x72409584d10ba6 0xd843da86130c42 0x17f403982970fda 0xd8603b87590ac2) (w 0x6cc3d088690f69 0xd541a082391012 0x1e2c1b0839f060a 0x1dc3ac8073076e))) (q (q (w 0x25821b0c2f70e7a 0xcf420e80f100c6 0x18343da831b090a 0x1e844a281b31412) (w 0x8e45158809040a 0x38c1aa83410666 0x1cc182839f00ee 0x132431c41b38e7a)) (q (w 0x218c13d898301b6 0x45c045863d06f2 0x6cc3c5835b084a 0x1cf4039839f035e) (w 0x9520d9c36105ee 0x115c4324239862a 0x1d642b587e104ab 0x1ca13dc07300ee)))) (q (q (q (w 0x2b1c543425584aa 0xf6c5b3801700da 0x2ac59285c704aa 0x7b4391425580e6) (w 0x1ed413d8255100a 0x1de03b8759096a 0x5c10b804d1699 0xe2c43288fd0926)) (q (w 0x38c03980ab071a 0x10f440480770f16 0x1cf41b081b30f8e 0x1fb405e401785ee) (w 0x53c26682a684ab 0xd2c59c81ad08ae 0x5c3da82550f42 0x202403b878b01c6))) (q (q (w 0xd840d987c7087a 0x5e039873d05ee 0x2812039c3551455 0x1de44f891507c6) (w 0x1a74075c0eb0cdd 0x11142a0414f9066 0x13cc28b41ad8882 0x177c093853d10c2)) (q (w 0x16b422d84b30af2 0x12ac54d41278c76 0xd6c2b081ac8367 0x2394430882c84ab) (w 0x3b213dc45b0c76 0x1f04185888d0a6e 0x22413d87f91756 0x17422d867b07fa)))))) (q (q (q (q (q (w 0x1f02076c57b0966 0x3bc2548bf3046a 0x1fe400b80ed0e32 0x157c3ed8a3306b6) (w 0x9543a9835b035a 0x1fc42ac81ac846b 0x18a211ac35b046a 0x17a4221844506b6)) (q (w 0x19640254255846a 0xfac00e864904ae 0x151c194850714f6 0x1f6c2af84a5064e) (w 0x1114220843f06b6 0x8d429185f100f2 0x1c6407787c08097 0x1d4a093c1270ba2))) (q (q (w 0x141c38c80ed10aa 0x12c093876d0be2 0x146c3f882550ff2 0x6ca025c017046a) (w 0x27643cd40ed8ad6 0x13bc24780f10226 0x28cc3fc41278fd2 0x125c24f8017024e)) (q (w 0x10fc22080ed0e32 0xd6c519412786b6 0x28cc37e87f88367 0x2fcc00b804b06b6) (w 0x22ba093c35b024e 0xf6c2b842358aca 0x15340d987f90dfa 0x49c3a983e10096)))) (q (q (q (w 0x6dc00b4127802e 0x6de31f80168367 0x5a12ac641002d 0x6c400b41b5836a) (w 0x9ee31d80168363 0x5a153c4d5002d 0x13bc00b42f788aa 0xede275801686c3)) (q (w 0x5a1f1c4ed002d 0x13c400b43eb89e6 0x10f622d8016884b 0x5a222c45d002d) (w 0x141400b445588c2 0x1176285801688b7 0x5a230c4b3002d 0x12bc00b44ab895a))) (q (q (w 0x6f60de8016895b 0x5a257c4d3002d 0x6ac00b44b389d2 0x6a60d480168357) (w 0x5a0d2c1a5002d 0x6ec00b41bf837e 0x12d628c80168377 0x5a269c50f002d)) (q (w 0x145400b44d58a26 0x13a6288801689af 0x285a00bc517002d 0x21c35d44eb8af6) (w 0x114e2298a7c89db 0x9aa08ec34d0239 0x1814556426b8c0a 0x13be04288e0869b))))) (q (q (q (q (w 0x27ca278c5630db1 0xe7c34544f38c0e 0x161cf80048a0b 0x142e23081bd0969) (w 0x12ac287cbe90fd1 0xbec2aa85dc8a23 0x110457b4513811e 0x10fc11a45158886)) (q (w 0x146625285178882 0x134a2a3c43d0bbd 0x218a056c4d5015a 0x17f40d6456388aa) (w 0x1fe20d6c5590a36 0xbec2c845718c5e 0x18bc13d87f88b8f 0x17ec37f87f88ba3))) (q (q (w 0x10142ff8bef07b2 0x1e403f807d0802 0x11141fe45e1880e 0x12c4212808f1542) (w 0x14540e38bee8963 0x1fc03e8401080a 0x14562b8840700f2 0x1f6c09385f70f09)) (q (w 0x10f41fa41278a2a 0xfd228ac3d90956 0x2fac1fac3d90956 0x15c621e841d0886) (w 0x1e424d851517dd 0x1014200807f00fa 0x134a28ac41d080e 0x1f6c25584b50312)))) (q (q (q (w 0x1fe430686030a32 0x17542ef808b0aaa 0x1fc42e8842f0862 0x12ac2454189824e) (w 0xf64287448b87b2 0x1444221844107fa 0x11040c483c70052 0x1f6a0c4c1270886)) (q (w 0x1fc40c4841d0a32 0x22bc3ed4189824e 0x110421f8557083a 0x14b2221c1270fe2) (w 0x22c2b283b9175e 0x17ec2f087f90fb6 0x49c3f885d10bc6 0x145c3f844438886))) (q (q (w 0x15c43ed450f824e 0x10f40c484430a1e 0x62411a87da8313 0x49c3f88441087e) (w 0x177c21282ce8313 0x10c426984b50baa 0x14541fe8029085e 0x1f6c1ec841d087a)) (q (w 0x125c24d84a517de 0x1fc03e80790312 0x174420384050802 0x266c0d68127824e) (w 0x100403f807d00f2 0x12c3c28407080a 0x6fc00b404b824e 0x6ac0474079888a))))))) (q (q (q (q (q (w 0x1c2c077876680fb 0xc40aa82c080ff 0x24b4142828d02d6 0x2f3c39282b30576) (w 0x37c38a80ab040a 0xc607180ef01ce 0x184c1d2819711a5 0x37c38a80ab0e22)) (q (w 0x1c2401882dd01ce 0xc418080ef01c6 0x2ac34e87108063 0x3bc07380df0e2a) (w 0x1fc018859701c6 0x16dc330403181c6 0x291c36186c10d1e 0x256c1a6826b0592))) (q (q (w 0x19342688add0856 0x12c2fd84a90636 0x5562ac8aaa824f 0x2a542e980210005) (w 0x55428d85fd111e 0x704192880f0007 0x1ea430984a904a6 0x5562fb87c90156)) (q (w 0xe0e083250005 0xc27d81270f29 0x17dc3e481550f9a 0x2a9c53589d70976) (w 0x94c10281c11112 0x2ac3d486130952 0x37c07387330192 0x38c018871300fe)))) (q (q (q (w 0x11f42938a8c8007 0xc6c2ff84630952 0x17dc3e486bf0f2a 0x1ea438980c90f8a) (w 0x37c07387330156 0xc01880e300fe 0x132c27b808e824f 0x59c034816b050a)) (q (w 0x2a9c4f782bb0566 0x39c39982051112 0xc093859701be 0xe01880e300fe) (w 0x752093c53d0561 0x3d4111839707da 0x26c023812f04c2 0x2ba400689ff146e))) (q (q (w 0xc6c30081d115ba 0x159c25486130382 0x257c1a241558096 0x4cc078809b02cf) (w 0x49a0c4c047025e 0x197c0bc808f00d2 0x91428d85d30c92 0x184c0e081d30492)) (q (w 0x159c0e880ab0f52 0x49e02587130952 0x11142f9887109d1 0x28dc3df8a970956) (w 0x6d4097812d0092 0xa1404780f106c2 0x2bd41a2839904f2 0x184c09381d5023e))))) (q (q (w 0x1ea40aa87950312 0x1c4c25485670156 0x68a093c04b0192 0x111441a84e9099a) (w 0x67c3df86810956 0x6d4097812d0092 0xe6404780f106c2 0x32408f8af5068a)) (w 0x8fc1c10e26 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,990894183341555753),(1,7084364968756291739692),(2,106114483224629),(5,128657491853445),(6,6107627540),(7,9445795941159391469737),(9,128657491853459),(10,128657491853475),(11,1153043564894748832),(17,140201021456486),(20,125358017388681),(22,106115087179830),(24,7084364962158684413996),(28,9445804951658792001744),(29,15638241382),(30,6789226074625289551974),(31,13423403111),(37,79),(39,59243748495756043683463301),(47,756688309946753156),(48,574464631271698236443916009613),(49,900812294115631236),(50,47833319415828),(56,108312365498509),(57,869294245495906437),(58,300845505733192607123278528083850012336273),(59,3800484182882397790244),(60,9445732883617312940177),(62,106114550341776),(63,105564660236332),(64,4649079464410648657936),(65,1144045712696524903),(68,14362927207),(69,17114718310),(71,11678236816),(74,31435318297265438485389329),(75,468396903785332753),(76,3837319124235667931153),(82,7969822202789545296020),(85,102815948365981),(86,1153043565163249809),(91,38387748470105740509749269),(92,4501537032622733172755),(94,42885316042807),(96,97318390276254),(101,3556974611),(104,584378427566128469632441680012),(117,2211045117290069552535895816839186),(118,360328107062009881),(119,532505),(121,454914145805590601),(129,16322454072808188686819349),(130,14462634679850527547410),(131,468429892758118441),(132,716157013416116371),(136,8191327264457341788313),(138,824246153520513171),(139,14831583285),(140,7416419876731041906841),(142,1153027619761234080),(143,78993560206853816234802155526348164133768520131588087078765854724),(144,963870386419851410),(146,130857454583910),(147,17540071552031750225397771282962931352529122213929),(148,127556637737062),(149,91),(156,55617265910073566033576024),(157,792728652910952501),(162,7969817698090406273160),(167,262470492037476328944565583890),(168,7416419880579332604062),(170,3326718773979419377750405145632788),(172,2474723869777776980332158415781906),(176,120409074008211),(177,119859318202531),(178,1787984582034079762),(179,55617339886201041664155656),(189,1837511532880502829),(194,7969822189595405746312),(196,455617246650586417088082116625),(197,117659959255191),(199,486445941139251220),(204,42885316010037),(205,42884510662701),(206,2877899259225504415760),(208,55617007930405251917725829),(210,10805829789),(211,9445602263284059578521),(212,10805829785),(213,12953329823),(216,10805813401),(217,12953329821),(218,10805813393),(219,17249067201),(221,10805780625),(222,12953329817),(223,12953329809),(226,4381495706021814930979194659872912),(227,140202162593894),(228,56631493247020),(230,1040478),(231,549504032302317587),(232,3837377679275214446597),(251,1787984580960362514),(254,4501537034272000925731),(260,130857454321766),(265,1031430429688012948),(268,60147896844955885601366041),(270,468429893160738821),(271,1026915284316102803),(272,65893098789592479042961548),(274,499956736397221924),(284,42884913340457),(286,92919941062758),(288,96218610196582),(289,100616656707686),(291,96218475946086),(292,100616522457190),(293,100617059360870),(294,819750800968704162),(295,783718705347706983),(296,100067035111527),(298,2105537),(301,302090316134982541544452931607),(308,122602459422793),(309,69825297080375),(317,2105599),(318,140754603040990),(319,3984965149814021619780),(324,633883637500336694137533497496),(328,1941631),(329,1144042962843959422),(330,9999671349),(332,2877984841913417924624),(335,7950996749916597936591788721905699),(336,549499085104046130),(339,14832738461),(340,69218936178212807294337126),(341,48383075459091),(343,1026919682362122292),(347,8707921654818763284620),(348,842274297670320272),(351,6778478637),(353,9371761230047985442942),(354,824258249222332564),(357,468429893160771625),(358,9445881514501993201856),(359,131403519107230),(360,100067035119783),(364,1153027619828375712),(368,4362461229),(370,5152180223495322671225823971057672),(374,125356809224284),(377,106114751766686),(379,1712333),(381,12953460894),(392,69827176415287),(405,55528894382085),(412,3691298838),(416,140200686035097),(422,69826370822199),(429,974901),(432,17114587351),(434,1315885541293805072659735594005075174371827732),(436,98531808189609219535208470),(457,1071965574308085862),(458,1053962173263577112),(461,864791195691499647),(462,1058471818326024355),(472,108312768168068),(473,109412279795844),(475,17114587355),(480,35667370430758769427931209),(483,125358017413317),(484,112163609419908),(485,125357748953220),(486,125358017388676),(489,179226167279687),(490,179227241021511),(491,179227241136199),(492,118210990497894),(493,14362935495),(494,140754602934374),(495,130855172620390),(497,14967070879),(499,98530701312902803938115592),(501,17114587295),(503,7896035226495378194534),(504,62870636617056572025176197),(506,8560257638483816382566),(509,69218973071709751813152921),(513,77380624392205599041568840),(516,1824016129241759820),(517,100066027544601),(518,112710814679172),(521,30224768984009643862933508),(522,56631627259949),(523,120407396073604),(524,129203489095812),(526,15638012006),(527,468429892825489444),(530,14967038111),(533,69822948237350),(534,2474711493702299074366009078186009),(537,15302434957),(539,70126146975197199670255779),(540,59380406493204),(541,8707854107422362206348),(542,1712329),(546,14027399313),(547,869294244891959449),(548,1153052360249286801),(549,869294245496037524),(550,6044460151296494579917000215379994),(552,184723389906960),(553,1153052361860161737),(554,1712273),(555,905318643394617489),(556,216057726263300),(557,14967054545),(558,17248788689),(560,14564270233),(564,4353850486194484994118),(566,3984965149811403989012),(577,1049464070926041191),(578,8559861274430962884663),(580,71937211045518453808709654),(581,122060220735590),(584,972895730300821651),(585,463042169349179571497212215443),(586,463924643527991334),(592,3800421132487614603289),(597,14564384969),(598,14564384921),(599,14832853149),(600,70125925753889800685207705),(601,14967070935),(602,1153042465383121056),(604,70126146975193350909665413),(607,4501537032623471943730),(611,2877984832016068304912),(612,122608030015634),(617,1153043565163249872),(618,1153043565163249824),(619,1153043565163184288),(620,5973172277),(621,1026904284635504661),(622,9445602261633785397393),(626,1576312102422495262),(627,1576329145188302878),(628,999920078052524192),(629,125907236135081),(630,1144002826306986102),(631,7674750851107746095244),(632,3800358072196287201305),(633,463922444504809545),(634,1153061708313092311),(636,1148526768912932966),(638,1144036915530088606),(639,11745435750),(640,824258248752439446),(641,3691421721),(642,869289847181017141),(643,3557179417),(644,1648378493627318318),(645,9445723872020011688089),(646,12953510032),(649,77379812681441304382668902),(669,6752323574879495544935),(670,11879686302),(675,1153051262549827760),(676,131404995551334),(677,128108473950310),(678,15637749862),(679,16040943718),(680,140203773485158),(681,9445777926760882086064),(682,16040452198),(686,495452590638030889),(689,17114472641),(694,1031442525658071142),(695,7895936133009253769302),(697,9445881498006969516134),(698,8707894634869326946406),(699,60755311598653848641806438),(704,109962437927015),(708,572017631654502425),(711,486447590608248900),(712,633895425966095133300089233584),(713,4095654622005155168302),(717,807172572763133256171920867363),(721,15052993565896005427204),(724,8560158544446459510823),(728,47832447229977),(733,815242252061605928),(735,1648386740300103726),(736,900820541996081253),(737,9408902454660233035878),(739,5192871329514251331994331001659550),(740,140754602418278),(742,129208186880102),(743,55530236518436),(745,549504032302391315),(757,900812295524974729),(772,59380406493220),(792,5906014213),(801,51682885427225),(802,30224768984008544149979140),(803,1751958535203831884),(804,216056316706820),(805,6174736404),(806,8523710556),(807,60453080139246041629401236),(808,1806001730732277836),(809,1783468336479453200),(810,224852409729028),(811,4353927054535982620710),(813,12147982436),(814,1153027620029792416),(816,1769972933713313868),(817,1153027620029792413),(818,3252551),(819,1842015131635269648),(820,166077403279976478180535995847112170553348),(822,8707705475438841536675),(823,32947139744651717431099436),(824,9445602261633181343881),(826,3219739),(827,486445941139071012),(830,1787958191875989522),(831,549474892626935839),(833,129207046316134),(834,292185285143085369019565654038),(836,3252517),(841,3350823),(842,77379960363496781145694330),(843,1071984269093052518),(845,11879653534),(846,884795),(848,900808995714924616),(849,128654404575399),(850,31435871713097896750759940),(851,531476438982516806),(853,9445602263284059578528),(855,3557064709),(856,102266796204086),(857,1783483732595425356),(858,3837138964855463813125),(859,774708206148550700),(860,1837526928123871308),(866,8449437544858776797320),(867,756693807639068712),(868,1144003375592931454),(869,106115154321561),(870,17248559260),(871,3691421734),(875,1031425481348817032),(877,1148518521636069513),(879,1026909785281298532),(880,89070912028804),(881,549496335922274345),(883,963859390498111574),(884,1031434277441839206),(885,1148528418851520614),(886,8449369985366539518054),(887,129205905178726),(888,125359158239364),(889,842268249416818790),(890,15302230123),(891,129205167038566),(892,824251650810232934),(893,810737003167514676),(896,9445881513400602271846),(897,6789226070776260657254),(898,9445804952204587901030),(906,729666712316706840),(909,64875145912358),(921,864780198695960640),(923,905332389907341457),(924,128657491853468),(935,819744202422255670),(938,56628540153878),(942,1071982616738316390),(948,65893984305373307922112576),(951,55531511939145),(955,828762947690086502),(960,455617249233495442757501714565),(963,56631627194404),(967,69217755442460957411967078),(971,1026913084486623269),(974,29140078370836),(978,38551344259603541972541437687999569988),(981,69822948237334),(983,7248568412),(984,1053962173263855674),(988,1031433178601300070),(993,155036709797915),(999,1810554),(1000,1144006124372000887),(1001,218256615301124),(1002,7416383839136319111304),(1003,7416383839136856023180),(1004,842273747243442339),(1010,129208187142246),(1013,27203708975713964217704478),(1015,36876259239767468595757060),(1017,828762947891437715),(1018,6752301057431114416230),(1019,756693258285949060),(1021,57181383008297),(1029,8412489973376875855908),(1032,423386749323370518),(1033,495453140528062505),(1034,12214337590),(1035,819744746271850540),(1037,7379512873936181411912),(1038,218256615219220),(1039,6778363945),(1040,8707705472689860993164),(1041,9445602257235738886297),(1042,486444289992532009),(1043,1450049),(1044,61963942288379895728021637),(1045,32039854985043495507607556),(1047,77379960363470937186582646),(1048,3691421716),(1049,3959857188),(1050,218255339962372),(1051,1148527860974526515),(1052,12953542800),(1053,3984965149812410720297),(1054,486445391383207977),(1055,8707655931444088512657),(1056,12550856848),(1057,102815142985872),(1058,3959857172),(1059,55528894382121),(1060,8560118005452541993105),(1061,108311895277650),(1062,56628540227625),(1063,14362542169),(1064,55529297059885),(1065,486444289992499236),(1068,140200686059680),(1069,1810540),(1070,1941725),(1071,1049448671051579432),(1073,17114341520),(1074,17114292368),(1075,6174728260),(1076,572013781484757033),(1077,9445777926758532939921),(1078,35667370430758769427669033),(1079,122060556427423),(1081,17114259600),(1083,3557105669),(1084,32039854985043496313012240),(1085,9445804950007913652393),(1086,833265447134036008),(1087,8560284664479895593158),(1088,9445602261634725028000),(1089,1026909235994984512),(1090,837758600931737658),(1091,833258850064269364),(1092,97318120980524),(1095,59380540940324),(1096,486445941139406916),(1097,5839028244),(1098,828762947555868816),(1100,1153027619761332384),(1101,30240126828564),(1102,106114550341789),(1103,56631627382820),(1104,828762948092846230),(1105,70124191579785292424700040),(1106,8412580045369423429668),(1107,753723),(1108,572000037589409837),(1109,8523653165),(1110,828762948629766310),(1112,8449514104402369257605),(1113,905323042515001497),(1114,70126146975197199200444552),(1115,1153027619761234077),(1117,8560118008751278309512),(1118,572022031244517414),(1119,106114751733918),(1120,6644228134),(1121,8412580083309285474341),(1122,531454995149824019),(1124,106114550341785),(1125,534850852282936980198168666248),(1126,29139205824520),(1127,7416419875631530279070),(1128,1153027618821636249),(1129,837757501822681129),(1130,7416415375880193605790),(1131,3959857177),(1132,2251609940123301666887350513639463),(1133,6174728212),(1134,753715),(1135,486445941139087396),(1139,9445602263284059603097),(1140,108312969625746),(1141,9408744802284324855974),(1142,55530236583961),(1143,6308945942),(1144,499958389490360388),(1145,1040492),(1146,9445764404414980137129),(1147,70124191552762045392953493),(1148,531478637602889783),(1150,95668317429913),(1151,57181383196717),(1152,1318977),(1154,33551602663468981058895918),(1155,8117436689975159767180),(1156,55617339989819574940057736),(1157,729669461565677620),(1158,539807145985594446414204797064),(1159,14499672296930857369604),(1160,1153052361323290800),(1161,3557064729),(1163,3800484172986323378212),(1164,2048768509300675137721788659048469),(1165,572004985391734809),(1166,968375087236694169),(1167,7416415369282788204646),(1168,486445941139406884),(1169,328785314464317460),(1170,140750441865369),(1173,216056316764181),(1175,9445795925764081000593),(1176,9445795942808658911401),(1177,11073445941),(1178,328791912607907865),(1179,995415928669397190),(1180,328785314934104084),(1181,55531176271892),(1182,3837377679277026476052),(1183,972895730301067417),(1184,59380540940361),(1185,50583441170500),(1186,17047142519),(1187,1144013821423296638),(1188,56628808704041),(1189,427884849916133400),(1190,26575749165),(1192,3837170490052855488520),(1193,531485236082286662),(1194,1153051260939010159),(1195,77076917031147808721412198),(1196,463926292795432998),(1197,47832447205401),(1198,2109620689266955436814342117539844),(1202,65289410679062857581273236),(1203,193135270555792614949463916548),(1204,3691421732),(1205,67626139844628),(1207,31133492715770148257153028),(1208,7248511027),(1209,3837170491702391414819),(1211,139650124464228),(1214,3246874668697624141832),(1215,5571448183400665071686),(1216,8523792494),(1218,8523792478),(1219,6174449684),(1220,1053962173263740972),(1222,8117409653533988520083),(1223,4362444841),(1224,4353679326865300561939),(1225,828761848245624985),(1226,864760401983127606),(1228,16040058998),(1230,1040476),(1232,1810559),(1234,193135270740314107678650736649),(1236,531473140380385302),(1237,6174736452),(1238,193135270371347694958948777988),(1239,6899870508621260685452),(1240,62870636635070971071570060),(1242,131400163344502),(1244,1765480329537863710),(1246,30240126902313),(1247,8191327264457341984921),(1248,55617340025843423485517960),(1251,876589),(1252,7969822190145161576469),(1254,33549388792942766262992900),(1255,468429892154064917),(1256,59379802636356),(1258,3691397142),(1259,1053962173263904832),(1260,3691421718),(1263,55529028624425),(1269,1053962173263806516),(1270,122604070322294),(1277,56628540252201),(1278,3837107435809445978117),(1280,2474746156930646931135429555568684),(1282,463926291654434857),(1283,8523661377),(1285,56631627423780),(1289,3837377679277832085512),(1292,9445804950007443751057),(1294,29620711947609596695445539),(1296,1044961020786090148),(1298,810733155279609988),(1300,1053962173263708200),(1301,828761848849571973),(1302,38387305910397901178519568),(1304,302093036734689081968336068629),(1306,3505034512886631948292),(1307,2877980331165824040976),(1308,572024230804463647),(1309,572022027821768727),(1311,52232909946900),(1312,38387748600715076633305108),(1313,4362461225),(1314,56631157776457),(1316,531454995955261475),(1317,48384015179796),(1318,13423386765),(1319,490942942824472596),(1323,3837251552646923583513),(1328,486445941138989091),(1330,100067638698036),(1331,102266795630643),(1332,7181475932),(1335,8560158544446459527332),(1336,3800358068347996520473),(1337,8449514110450958409861),(1338,574459795051730762488013561893),(1339,468429891147571236),(1340,55531981414441),(1341,434195),(1343,6107627588),(1344,4353900032388126613551),(1346,65288746528717261757423752),(1349,2150158273793542082237284663574532),(1350,531478637602889778),(1351,48384015179844),(1352,30529029805962833669799940),(1354,3984965149813753020436),(1359,57181383073837),(1360,905319193217540233),(1361,876645),(1362,59379802636308),(1364,6715371477258046119973),(1367,4095654622005155168305),(1368,11207630901),(1370,99517345857580),(1371,1053962173263970376),(1373,6778716237),(1374,55617266090219750353051716),(1375,900805694293991495),(1376,549471593823551514),(1377,8560118005452542083217),(1378,7969822190145161576581),(1379,6899798442230055862412),(1380,3837377679275214405637),(1384,1825610005946546371162061075005456),(1388,130307430326404),(1389,328785314866995220),(1390,531457195313979417),(1391,9371761233896812986494),(1392,9445777915215808602288),(1394,8449545644995675234437),(1396,531457195314110505),(1398,70124486732196270763475077),(1402,101167352037535),(1403,6308945990),(1405,55616823422429918951276689),(1406,454911946379567124),(1407,129205167038618),(1409,1144036915731415198),(1410,628940037776913478527738871934),(1412,999920078253678749),(1418,55616823408919120069165201),(1421,125357748199465),(1422,7896021708000048857174),(1423,4501537032623471607829),(1428,3911061066182358745092),(1429,55314591935999414864248897),(1430,6789226070776797757576),(1431,4501537038671725346866),(1432,7969961814379872854164),(1437,55617340003333672759754888),(1438,1153052362330144913),(1439,1148518521636069520),(1441,64986847191780220535513239),(1442,1053967671761666148),(1443,38387896309800395216330788),(1444,102265050800148),(1448,1143998427992055934),(1449,7969961814929762885780),(1453,31435797948637400891858949),(1454,8412530542063110619180),(1456,1026930677746540588),(1457,2109620689871418346621656369348612),(1458,269902968419197943424791945253),(1459,968376734759198867),(1462,8043699253277296402579),(1463,60755754297986471634763909),(1465,1787958192144269316),(1468,815246651652546713),(1469,7896021710199340605526),(1470,60755311558114304230326417),(1471,6789217060823797268548),(1472,55529028624429),(1474,8523358232),(1476,118479084213250600917860374),(1477,9371761230047717007486),(1478,8188158051),(1479,8188108877),(1481,328789163828871193),(1483,55530236583956),(1484,1769979528433811460),(1487,77075773269958246540673171),(1489,66497819971824075770593324),(1490,77075773301490041740353689),(1491,33551602663468979917799451),(1492,572022027553349663),(1493,1040449),(1497,680108420825276486),(1503,468429893161033796),(1507,47832715681817),(1508,33551713352943919494979625),(1511,83571407069208),(1512,9445804936813304217769),(1513,31435797993684395369275460),(1514,218256615251986),(1519,122601385418777),(1520,454906446405156880),(1521,630829),(1523,531478638207057970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c42dc86a51515 0x146c2e98a810a86 0xaf408f82230492 0x7040c4812700f6) (w 0x1ea40aa87950c26 0x342b381d10156 0x12c06487130952 0xd8424587be80f7)) (q (w 0x11f43e683ef0772 0x1ec2f285fb0bfa 0x1ea40aa87950952 0x1f2406487130156) (w 0xc3a6832f0bee 0x1fc0188733040a 0xe06f80e701c6 0x257203dc0fb0ea9))) (q (q (w 0x11f454a84670846 0x13a208fc04b0ace 0x11141fb412787c6 0x17c419b8544825b) (w 0x68e283870682ab 0x1d720d6c1bf0a19 0x12c4b341d38486 0xa36025896e846b)) (q (w 0x1aca160c04b0ca5 0x12c333432f8096 0xe6602586b8872f 0x19421d2c04b0cc1) (w 0x12c32343ed8096 0xfde025840887df 0x19ba200c04b10f1 0x12c51b44058096)))) (q (q (q (w 0x5660258158880f 0x26b212dc04b04b5 0x12c56844098096 0x110602589a4887f) (w 0x2a420cec04b0339 0x12c5b244438096 0x13de02587ea8917 0x2d8a27dc04b1295)) (q (w 0x12c5f0450f8096 0x1456025882a8a23 0x72228bc04b12b9 0x12c14c41c98096) (w 0x14660258a008533 0x2ca22b8c04b1299 0x12c0bd45b78096 0x16e602587ee82f7))) (q (q (w 0x246205ec04b0179 0x12c0cd45d18096 0x178602588a88337 0xd920ccc04b0331) (w 0x12c21643658096 0x131e02584c6885b 0x3aa11cc04b0471 0x12c0a740eb8096)) (q (w 0xd8413d827c8097 0xe62a78038829f 0x9540df81ab0a25 0xff443f802884fb) (w 0xf6413e83f5096a 0xa621e841d0956 0x1f42289c1b31131 0x44c5a98ac501ba))))) (q (q (q (q (w 0x153e4a2834b123a 0x2a8449b81a9024d 0xff41e18247002a 0xf641fa856d0552) (w 0x1074230843d0d06 0x200c256854e824f 0xaa61ad85ff0f22 0x22520e2c0850389)) (q (w 0x200c0dd834b0226 0xd6c2ff82a90f22 0x123412584b08553 0x1184089856d07b2) (w 0x15542ec4127824e 0x108c2c28404891b 0x17d405d83288963 0xd6c0fb85290632))) (q (q (w 0x1aac0df88388177 0x18dc34d85dc8633 0x18cc2ec454f87d6 0x16c138456d8bbe) (w 0xa86150848a8bcb 0x23a245c57f0a8d 0x26c14c454785a6 0x176a301c3a10746)) (q (w 0x1154286460588aa 0xb7c17382348c5f 0x13c4538895103ce 0x5a16fc22f0092) (w 0x10f41fe44f188aa 0x6ac0df808e8c67 0x18fe29e85da8c77 0x18fa0d3c355034d)))) (q (q (q (w 0x20e431584550b6a 0x61c2a3464186ee 0x28615d82b30142 0x218a2a3c08b0e09) (w 0xc041374647837e 0x82c1a482430a9a 0x194e1ed81248ca3 0x196628681bf0239)) (q (w 0x22fc32fc1bf075d 0x1642330c38310c6 0x16a2333c57f0616 0x17f4447854303ae) (w 0x5a2d4c5590a36 0xd8403c838100fa 0x109400b4079887a 0x8ac482407d8356))) (q (q (w 0x17ec19d862b130a 0xedc1ee41ab8c1a 0x19ce0d881488cdf 0x234a03cc4ab00f1) (w 0x6d4047467b8c26 0xf062af83c08d17 0x1a3e37c810b0f1d 0x3aa352c1b10e85)) (q (w 0x183c21083270336 0x18844d5862511ba 0x1b22355ca7b0256 0x2c14359c0e101b6) (w 0x1eec2b887790156 0x1c9419488450fa6 0x12a35cc63101de 0xc54309869d165e)))))) (q (q (q (q (q (w 0xd6c3bc8b050f76 0x12c5b985708097 0x6c435c80c908e2 0x1aac26684d10e86) (w 0x1c940958a7b0c62 0x2d9c364404b81de 0x1aee53d8bd48d73 0x86010801f0659)) (q (w 0x36c58a8115011d 0x247440141158216 0x17f42ff89450486 0x23fc3bc46bf86ae) (w 0x15941dc874316f2 0x1de2361c5f7101a 0x17dc4068b790b3e 0xd5c55e46d18e86))) (q (q (w 0x1d0c07185f7101a 0x90445d46d18da2 0x1a6c06e81848483 0xd5c2bb827515be) (w 0x20342ac855700ba 0x13b404742758bee 0x8f45c581850292 0x156412086bf04ea)) (q (w 0x1742ab85f7101a 0x1f9c368846106ae 0x11843f341858d86 0x10f41ff42418d86) (w 0x38c33942758afe 0xed412082748aef 0x1b0c3f3805d030a 0x9062bb8742830b)))) (q (q (q (w 0x60c16488f10101 0x26a44ac85410132 0xf4428d83b9148a 0x26612a82d88103) (w 0x63c2cf87790366 0x173c3bc418f8aca 0x324199844b03ae 0x3bc3e68353031e)) (q (w 0x63e3a181850e4a 0x13340d982550805 0x110a2bbc47f1126 0x167c29985ef151e) (w 0xccc22581d70ef2 0x15dc06480d3019a 0x3bc3e6835314fe 0x63c3a181850e4a))) (q (q (w 0xb0c128823c831f 0xacc225857f14de 0x167c3bc88890416 0x1f3211ec7cd0b2e) (w 0x61439280ef04aa 0x16d421e85dc8aef 0x3bc3e6830b0b52 0x1d0a2d4c1850e4a)) (q (w 0x3bc2bf85a9047a 0x1f9c2bb81850e4a 0x22720c7c18f0772 0xc2c1a983af09fe) (w 0x1c9407787cd0e86 0x25dc2bb818f030a 0x63e0c287250952 0x1f343a18255116d))))) (q (q (q (q (w 0x61439280ef031e 0x161c2c283c0830b 0x8f6307861f031f 0x241c16181170f21) (w 0xb0e05587cd02da 0x56c36488290525 0xbcc161836f02ae 0x1a41ba889d06ee)) (q (w 0xb0e05587cd1072 0x176215bc5a7056d 0x118425a436f8a92 0x27f21bac43d0362) (w 0xe7c16143c183de 0x1b2403682b68587 0xb0c208841b16da 0xef428a42b78156))) (q (q (w 0x18742f4852d043a 0x2872161ca6914c2 0x20d422181dd063a 0x15240e58a488a93) (w 0xb0c2ce832f0a2a 0x89c32441cb94d2 0x11645cc833b01ea 0x28c04f83f88587)) (q (w 0x8d4332859a813f 0x28e07d80f90582 0x196207cc2f70791 0x1614284423584aa) (w 0x1c4c1a987088a13 0x3fc243454990fa 0x10f42ea446b88d6 0x175421e8652890f)))) (q (q (q (w 0x1ca4240803b0b5a 0x16d412a83130336 0x15dc50387308aef 0x15dc4ef873e8aef) (w 0x5a2bbc313109a 0x18044c0459b84aa 0x271c2db45778aee 0xca4193801d03be)) (q (w 0x141439445a98626 0x267447984230b52 0x66439845a9837a 0x15de2bb87270b52) (w 0x16f45d4809b0339 0x281c1d083a30c56 0x1cba04dc60d0c02 0x96a0cec7310cba))) (q (q (w 0xc6c3d5826b09c2 0xd540de8255033a 0x23cc211809b0e62 0x15dc3958123133a) (w 0x11844b2409b8c1a 0x165c12a8640833b 0x1eac398860d0e5e 0xb9c203425b81f6)) (q (w 0x26c4ad870685cf 0x15de112858889c3 0x110409882e704c5 0x128c07d84e10aee) (w 0x26c383864309c6 0x1cbc36683188263 0x1cc41a980fb0f56 0xb9c455872885cf))))))) (q (q (q (q (q (q (w 0x1c1c07785f70e7e 0x7a409842e78136 0x159c04d870701de 0x17dc39f82e70e4e) (w 0x1ca412d861e8263 0x180430680ef0262 0x1c1a098c09b0e0e 0x4c4395809b0b62)) (q (w 0x4c621e84b48137 0xbea12dc4551071 0x38c1d78171031a 0x10f425b42e786aa) (w 0x5a220c4d709aa 0x15c2251c1bb088a 0x6a404744b78d76 0x17f434244e18376))) (q (q (w 0x174230814689c7 0x16262bd878c8aef 0x10da03ac0750969 0x10de1a8823b115a) (w 0x1f9c11a8bab0f7d 0x9da2d4c057167e 0xe443d6869b1266 0x1e0c5d587e70712)) (q (w 0x16a411a87bf0bee 0x15643f183510aae 0x68439a45b18abe 0x1a6c17c810f0343) (w 0xd4421b86a10972 0xe245d587e68b7b 0x2bb22f4c8510f5a 0x7fc137464180a2)))) (q (q (q (w 0x1dac32086a10476 0x1f8c1a888270bd2 0x16f611a87bf0b7a 0x17a611d820104e5) (w 0xc345c28b3f0309 0x17a4350821104ee 0x8d43df83510246 0x19665c287e68bd3)) (q (w 0x16f43c185a90bd1 0xd4458a87348b7b 0x61459f83430bd3 0xd440918b2d170a) (w 0x2cb2339c2350f7e 0x19cc07286a10476 0x16a640d85a906a2 0x48c32c8837064d))) (q (q (w 0x1e0c0eb82350f7e 0x16c454f46738b52 0xd0c1a881a08d0b 0x1dac180826d047e) (w 0x6861a880510d0a 0x217a05bc0b71089 0x1e0c12985bd0342 0x20ca0d0c6730b52)) (q (w 0x1f9c18a80b7816e 0xc043ec8ba50f5a 0x9b62fe84150ed6 0x10565d2830d167d) (w 0x19cc0d0826d0d41 0x16f442f85a90f06 0xbc459d41a184a6 0x3245cf873484db))))) (q (q (q (q (w 0x23a178c8370652 0x31c11f818d0bd2 0x42c1a880dd0fe6 0x48c17886588b53) (w 0x23a178c2350f7e 0x1e0a0aec15d070a 0x6860d085a905e2 0xbc606480db1691)) (q (w 0xe24178810b1655 0x2d4409f42f180ae 0x42c1a882f109da 0x12a178c5fd00ae) (w 0x19540bd44ed894a 0x2114419801d03be 0x574063417b8166 0x42c0bd87bb02bb))) (q (q (w 0x2cfc5a882f1167e 0x148c322417b85e2 0x452291c49512b2 0x4561a8891d047e) (w 0x148c0e180810c89 0x1d0c08a8803093e 0x1eec4228833003a 0x2cfc0bd8b5102ba)) (q (w 0x94c059810b05e2 0x4560d085b10bfa 0x8d43e28bab1005 0x29cc0578ae482bb) (w 0xd4418686c4815f 0x1e020bdc21500a2 0x2cfc0ae42f186a2 0x4543c4417b82f6)))) (q (q (q (w 0x1f140bd86e70bee 0x1ee40ae8627046a 0x1b6c596417b87b6 0xd440bd823b0406) (w 0x20cc3c4417b82ba 0x233c29b856c8b53 0x2cfc1c78085061a 0xfec1a8857d07e6)) (q (w 0x57402e868f0112 0xfcc39b8b3e87e7 0x5ec02e868f0112 0x224121417b82ba) (w 0xd4459f88eb0e6e 0x2144ab43f382ba 0x1f7a1fdc15d167e 0x14de0bd87ff1416))) (q (q (w 0xd4434d827703ae 0x57459f8057010a 0x250213bc3f307f6 0x7cc29b43f38b3e) (w 0x5ec1f987fe87f7 0x9dc2bf87df0a9a 0x7fe0ff841487e7 0x15bc036804f05e1)) (q (w 0x1b6c373873b04da 0x8d43e28351022a 0x1e22027c15d0c4e 0x5740ff804f16f6) (w 0x8343f986e6809f 0x1dc40ff804f04ce 0x9dc2a6857f07e6 0xbc2027c15d06a2)))))) (q (q (q (q (q (w 0xc041a8826d107e 0x146c29685970e76 0xc0401e81190b62 0xed40bd87ff06a2) (w 0x1dc40ae86db009e 0xf602788e90762 0x1044218806b01a1 0x34600383cc80d7)) (q (w 0x109c03582670ad9 0x2cfc17f80d10862 0x1dc401e83890fe6 0x13c0bd815d06a2) (w 0x99c132856c807b 0x57406884270862 0xf2a035c04f02f6 0x1c1c8806b02a2))) (q (q (w 0x13c0bd815d06a2 0x23a41a8815080d7 0x2cfc042804f00d6 0x115405840d182ba) (w 0x5ec1fd87fe822b 0x46419987888233 0x90c01e835101a2 0x1ac1d8803311d2)) (q (w 0x23a4596403d809e 0xd4401e87f30db6 0x16a201ec04f02ba 0x1ecc59681d7163a) (w 0x4411d86db0712 0xf60ae8351007a 0x13e395890b1629 0x51a035c4ad16a5)))) (q (q (q (w 0x46602b80d18376 0x15dc0ca803f137d 0x90c08c8895011e 0xd44256891d047e) (w 0x1e4201ec03d0226 0x13c43941139756 0x5462ad8080809f 0xd639b8035119d)) (q (w 0x1a6c21b84b90df5 0x2b0c59f415d86a2 0x1bec2c483510406 0xd443c885250fe6) (w 0x1bec085804e82f7 0xd443c8817b0476 0x1742308632809f 0x13e5d5804e82f7))) (q (q (w 0x16240ae83910225 0x13e02780070a4a 0x28fc0aec3a51371 0x1a4c1cc41ff9496) (w 0x2e1413d87908477 0x2cfc3c842658246 0x12d2133c123170a 0x2c40a4807502d6)) (q (w 0x1fca03ac1bb00ae 0x256445086fb0446 0xf41a881350056 0xac4bf813e8057) (w 0x1e0c24c83d100ea 0x181c05884330e6e 0x255c34d84550112 0x118c3c6848106a2))))) (q (q (q (q (w 0x48c5c28791007a 0x15c0428265009e 0x45203ac2670376 0x6ec08586fb00ce) (w 0xd4404289090182 0xac058411580ae 0x45409f895708aa 0x12041a884610f06)) (q (w 0x2e143c8803d0f1a 0x6ec02b804f0246 0x99c04280750182 0xac08a81188057) (w 0xae1a8826700ea 0x43c06e818d018d 0x133421e84e8809f 0x32424d846308f6))) (q (q (w 0x118424781431006 0x1a9c29081fe80eb 0x32424a83d108c6 0x1294256813f1006) (w 0x1d43f381c500c6 0x214046824f0012 0x6540c3810f02f2 0xcca03ac2230552)) (q (w 0x1b245c5813f004e 0x13c08780750eee 0x14041a58391030e 0x9e0918b85021e) (w 0x4fa027c34b0149 0x97c04780410376 0x1d61a282230496 0x1b04273817f0745)))) (q (q (q (w 0x3c447784bd074a 0x14c4211851d00ea 0x1824401846308f2 0x324505834b095a) (w 0x75c2b384a5127a 0x10412040a58772 0x13c08ac10b05ca 0xee449e80c9014a)) (q (w 0x75c2b3834b094a 0x251c3528142814b 0x159c1a581150696 0x2943f384610ebe) (w 0x1d0a052c75f004e 0x34208ac34b1326 0xd0c16b808f1542 0x51c1e78bb281a3))) (q (q (w 0x23c55081bb025a 0x25dc05281148233 0x1ae1a5806a814b 0x3aa08ac57f02f5) (w 0x13ba096c5990b3a 0x7dc197413588be 0xf42408956828f 0x17fc2528ab502a2)) (q (w 0x1fc3bc8391007a 0x5463b587671756 0x24fa0b5c0030e51 0x37435b8249007e) (w 0x1ac48e84ad01ca 0x24ec3ba40e58696 0x5e619985f70192 0x282c03a83430045)))))))) (q (q (q (q (q (q (q (w 0xcc42fb87790eea 0x9c1a580ef170a 0x75c3b587450ad6 0x3943b883db02f2) (w 0x1d9c0a8876b0696 0xcca011c76100fe 0x1d603f834b02d6 0x16ec02e84610289)) (q (w 0x1d603f80750e8a 0x2a8439484611195 0x2e143bc8027071e 0x1d412980ef0696) (w 0x34203ac76700fe 0x1d401140d188c2 0x104c29140238ec2 0x2cfc18687f480eb))) (q (q (w 0x35c03a40e58ab2 0x1ee4193884514f6 0x1d9418a876b07b6 0x1fc01e84810046) (w 0xbc203ac7750e8a 0x9cc35b823f015e 0x1ca40eb80c9173e 0x22d404488330652)) (q (w 0x1d402e857d0d1e 0xd443b283150eea 0x1d9c0118bab0ef2 0x1d1403f803d0902) (w 0xe641de8bd280eb 0x19542fa86190c2e 0x78c48f8a7b0a36 0x174072832703ae)))) (q (q (q (w 0xc54231832b06b6 0x1fc01e849b0046 0x159404084f8815f 0x1d4057876b07b6) (w 0x1de401e84810936 0xd6c3b28bab00fe 0x1d63a287670046 0x1fcc15c86ed1585)) (q (w 0x2be1a8854b0486 0x1de2072cbab0ecd 0x1d603a80e50712 0x15042a282c90465) (w 0x51613d857281cb 0x54611186570485 0x1de411c83890ec9 0x1d43b380231756))) (q (q (w 0xe0431d84d68047 0x23cc3bc40758c7a 0x5e612a848a82d7 0x2de18a835b016d) (w 0x5220c6c2fb075d 0x21c02c81191096 0x63202cc46308c2 0xdec1be863b04aa)) (q (w 0x4662b58a56810f 0x8a0c6c3730ec9 0x21140c64087810e 0x1d841a7870b01aa) (w 0x8e0118087068e 0x1d12043c4d1149d 0x155c2bd803b10da 0x180444d81d70a72))))) (q (q (q (q (w 0x161c2cb80230ec6 0x6362cc87750b0a 0x1d61b0856300e9 0x6340e2c5f70ec1) (w 0x1d820c6c5990eea 0x1dd40ffc5f71062 0x8fe01187630467 0x11fc1b2802916c1)) (q (w 0x149401187630c02 0x1fc12a87710ace 0x12ac25a42418246 0x6cc08f8b61087a) (w 0x95412084cd0e52 0x2b24292812300fe 0xda208fc7710ace 0x47c49d80fb00f6))) (q (q (w 0xcbc3328601080a 0x1ee0118763010e 0xd4c39481b3075d 0x5e43b588ed0ec2) (w 0x1d14202888904aa 0x1fc077859700f6 0x262203dc0870246 0x6cc58484d705ee)) (q (w 0x137c26682550e52 0xd34314847f0eca 0x1fc01187630c02 0x133403a411f8246) (w 0x1fc032847f0ee2 0xed408f87790246 0x160c3078585031a 0x194006807a80cb)))) (q (q (q (w 0x1d9c223872880cb 0x159449e80bd03ae 0x8c3b1876b16c2 0x118c3b840758a4a) (w 0x2f43b380790bea 0x180421e87010a36 0x8c3b1831b04f6 0x1d8423381f680f7)) (q (w 0x1d457e8565127a 0x165c03d876b16c2 0x1d629280650e16 0x1ee01188310ec5) (w 0xc7418f816508f9 0x27543b1411f8be6 0xd5c58a41658046 0x3f41cb418d81c6))) (q (q (w 0x2b2411582270a2a 0x2440c687450ace 0x594078833b10ca 0x1d9403d87610e52) (w 0x194385860100ea 0xcbc202811f0732 0x1d8c3bc800d010e 0x186c4b540758046)) (q (w 0x6f41d7407580ea 0x1c2c1ac888904aa 0x1d40328b850ece 0x11844f6801680f7) (w 0x145a07ec601087a 0x1dac5b08afd08ce 0x2b2412a81bd01fa 0x1d9c03d87450ace)))))) (q (q (q (q (q (w 0x21c2028525170a 0x1d8c03a860d001a 0x196032870b0046 0x8fa03ac31f039d) (w 0x5aa032c0650b32 0x1fc0d9800106f2 0x1d145528729099a 0x954173407b80ca)) (q (w 0x19447940878362 0x47e21c823281fb 0x1de413d83750ed6 0x1334394807b01fa) (w 0x8c3b18065154a 0x8c08f876280f7 0x9ec03c876b00ca 0x13540d88728823f))) (q (q (w 0x1fc2568aa5099a 0x9ec0328361023e 0xdd40ff8b60823f 0x2a9426688930e52) (w 0x194011876300fe 0x19608f877104f6 0x194185827b1045 0x2f7c220407b80f6)) (q (w 0x1ec38588db099a 0x1dc413d80230ec6 0x1960328647023e 0x19603280fd0ef1) (w 0x1ee03280c90425 0x17d207ec99d0ef1 0x13fc28d880b08e6 0x1d9444e831b0c26)))) (q (q (q (w 0x75c12a8663075e 0x180444487290666 0x19406480230ec6 0x1ec3ba8353073e) (w 0x2f44c6876480f7 0x8c3b184cd0362 0x6745b0411f8192 0x1dc41c5886711fa)) (q (w 0x1de408f82ed16ce 0x17dc1998b850b76 0x3bc12980c90e52 0x1ec03f83570ece) (w 0x2d419e407b80ca 0x26ac00f81cb00ff 0x159c032812b11ba 0x1d1401187630c02))) (q (q (w 0x59208fcab500f6 0x1d8c032831f016a 0x131c0b2416b8046 0x7bc2f8826305d6) (w 0x5ac28b821d0036 0x11dc2b380ef00ca 0x145a0b2c4d100ca 0x14b410e861b00ea)) (q (w 0x5943ba416b8a36 0xc943b3811f038a 0x5aa08fc07b0e8a 0x11dc55a816589a2) (w 0x1ec3a2856100ca 0x5ae01187630c02 0x97a0c6c31f1321 0x213200dc01b003a))))) (q (q (q (q (w 0x2ad40b5852b12e2 0x8c3b1807b0e8a 0x7165df851682d7 0x1a7c1d2845917cd) (w 0x25c112859905de 0xef40b58917111e 0x146c2ae81c508e6 0x15840c6801b156a)) (q (w 0x1d140328601045e 0xe7c011876300f6 0x170c07e416b823e 0x159c08f825d05ba) (w 0x19423b807b0e8a 0x14945b0841d0b2e 0x71c3b840fd82d6 0xcdc31589a90ef2))) (q (q (w 0x184428483d50bea 0x195428a86d50d5a 0x89c0b58601106a 0x1d1401187630456) (w 0x21643bc416b80f6 0x1ca43068355035e 0x5ac06680750e16 0x47c2cc852701fa)) (q (w 0x8c3b18601139e 0x7c03d87450ace 0x2d841dc83bd00ca 0x19423b89210a4a) (w 0x3f603d87450ace 0x1c2c06980cd0a1d 0x13342688729010e 0x273c07e8a7f08f2)))) (q (q (q (w 0x1d142b3811f00ca 0x119c0e240d380f6 0x111c38540fd8bde 0x145c0b5c729019a) (w 0x47c07e847909a2 0x75c03d87450ace 0x71e03280d3003a 0x72e3078611065d)) (q (w 0x14ac0b588350c46 0x7740e38477077a 0x19406981d7003a 0x2ad408f807b0e8a) (w 0x17d45c6832e80f7 0x1d82069c471099e 0x72c069807b0d56 0x8c3b186010626))) (q (q (w 0x1d8406780d7106a 0x1aaa032c06500f6 0x1ec3b0806509a2 0xc9c0e186ce80cb) (w 0x8c3b1831300ca 0x1294032c07b0ec2 0x34e08b837480f7 0x1d8a08fc43d0bb5)) (q (w 0x21920b5c023017a 0x18d427441c78946 0x53c3b841cf896a 0x12bc15389890936) (w 0x21940da8445039e 0x125c394816b0eca 0x5ae032807b0ed6 0x5ae0b58bab0ef1))))))) (q (q (q (q (q (q (w 0x2ec29484bf065d 0x16642ce8327133a 0x1aa205dc60d11e6 0x180450283d30586) (w 0x11840de8148839f 0x1074434874483ff 0x239c2c886670eca 0x12d400b82fb0966)) (q (w 0x1d8c12a843d00fa 0x125c03d876b0046 0x6f41aa849b0ee2 0x1d9c03284a90e16) (w 0x6dc03c402382d6 0x126c3b880230ef2 0x1d9c03d80650ed6 0x34c3b5402382d6))) (q (q (w 0x12a4385872900f6 0x8c3b0816b00ca 0x8e0b5876704aa 0x135a032c6150909) (w 0x10f407c407989be 0x34e0d2868a80f7 0x22c2eb82fb0599 0x119428a40f98b92)) (q (w 0xb020b5c47908ce 0xfd2109c8350202 0x882115c43d083a 0x138427842218a7a) (w 0x8a119c38b10ca 0x3bc386423f860a 0x92638d877c8483 0x93e06684d10885)))) (q (q (q (w 0x284a07ec0fd08f1 0x98e0248569094e 0x129c1dc81d101f9 0xa9c4f540fd8ad2) (w 0x99e440802284cb 0x2d0a136ca210045 0x12b42e5848f0466 0xd8413d870d0c72)) (q (w 0x1dfc19a811301de 0x1e0c0bf84f28467 0xe841d1811509ee 0xf74044898f0e8e) (w 0x2f8c095878908c6 0x3bc386811304f6 0x40427b83a08227 0x2f8c08984df11de))) (q (q (w 0x1dfc11987890256 0x8ce27080168227 0x28e42d084bd09ed 0x7341d0899d0746) (w 0x736300860d11e6 0xd8421e827b09a5 0x25604e809484e7 0x2760bf817d1021)) (q (w 0x8a0bec9b503a5 0x3bc38e417f841e 0x9de0778720841f 0x5400580130765) (w 0x81e10380228553 0x4ba15cc43d0a15 0x5a097c0fb093a 0x118413e82b9098a))))) (q (q (q (q (w 0x24ac5c442c3887a 0x21c39f42cd81f6 0x10f41194087899a 0xb5e2fe89528467) (w 0x8a172c86b0045 0xba414c42e78b5a 0xba622480228533 0x22216bc3d105ad)) (q (w 0x180a176c3ff0956 0x107413e42f18636 0x35c564427d887a 0xcae5e78712860b) (w 0x1a5c11185b51179 0x1982094c3d90252 0x13442db41b7836e 0xcde16e8a708663))) (q (q (w 0x1caa1a1c5611025 0xdd43df43458bee 0x177a1b2c1170e62 0x8a1b4c43d0af2) (w 0xdd61aa80998132 0x3ec39d43cb837a 0x12a438643cd8e0e 0x1e5401e874c87e7)) (q (w 0xac6158802287eb 0x8a143c2870045 0x19b401143fb8a0a 0x1016252876e87ff) (w 0x1aa409780430c91 0xc7418f83d5059a 0x4be07d895b1352 0x187a166c0cd12f9)))) (q (q (q (w 0x12408c8261053a 0xa7616f875484c3 0xce42a280fb07a5 0x76432486a91182) (w 0x76611788c503ce 0x89402180a30ea9 0xa740ec825f012e 0x180411785610686)) (q (w 0x3f41dc816483b3 0x97411282ee83cf 0x1a7c1148543012e 0x17f42b083a50a2a) (w 0xa6c34e8282853b 0xa6e18180228507 0x8a105c20b0045 0xbfc01142df8602))) (q (q (w 0x86e10d802285ff 0x8a10bc2170045 0x8340114205840a 0xc062d78022841b) (w 0x8a181c5a70045 0xaec011431d9042 0xace15980228577 0x8a037c06f0045)) (q (w 0xbf401142b5856a 0xa2e145802285fb 0x16ca036c06d0045 0xa3c0114413852e) (w 0xbd617a8022851f 0x8a183c3070045 0xab401142a5854a 0xa161428022855b)))))) (q (q (q (q (q (w 0x8a033c0670045 0x1b5c011406980d2 0x109e29e8022882b 0x8a09dc13b0045) (w 0x1da401142f385e6 0xb6616c80228863 0x582219c2970d45 0x2c140114161852e)) (q (w 0xe761ce8022888f 0x8a224c44b0045 0x115c01140ab8156 0x115e24980228897) (w 0x8a22fc8b10045 0x2de401144719166 0x11ee57f802288e7 0x8a23fc4eb0045))) (q (q (w 0xb140114493935e 0x126614b88c2858b 0x8a24ec8f50045 0xa5c37a44a39212) (w 0x87e14b821e894f 0x8a14bc6e90045 0x1401144b98e0a 0x12f637b8022800b)) (q (w 0x8a25fc6f30045 0x30401144e78aea 0x58e0b180228183 0x8a039c0730045) (w 0x28401144eb9456 0x13be2a380228143 0x8a279c6510045 0xc6401141a7834e)))) (q (q (q (w 0x13e631f80228633 0x8a15bc2b70045 0x88401144ff8c82 0xe00187308047) (w 0x1c52110c2770f91 0x4c005827781de 0x14161df8b5a8a03 0x1e54284c0ef0e1d)) (q (w 0xee425285168a17 0x109c18e45218ace 0xc7623d816902a6 0x1bc2291c55909e5) (w 0x5428040338066 0x1cdc01a8ad88a03 0x1c5a01ac085125e 0x40419e453781de))) (q (q (w 0x13443d785328a7b 0x19721dec59d077a 0x2052299c839037e 0x1e9a2a0c39f0626) (w 0x154a2a1c831046a 0x3542a1454585ee 0x151e07787cd0a87 0x1d0c0f282b70f75)) (q (w 0x151c3af891311ae 0xadc4a487ba8a8f 0x152e07787cd03b2 0xa9c25786830525) (w 0x1f9c09784031006 0x9540d9854b0952 0xf02201c0ef0f9a 0x73e2b381cf045e))))) (q (q (q (q (w 0x1f342fb85470f21 0x150c3c843c181de 0x3bc3e64543830a 0xb3428b45438a86) (w 0x12426884a903a2 0x1e9c20183b901fa 0x20342b38513128a 0x1d7c07787cd04aa)) (q (w 0x3f63a183c10a86 0x167c3dd82b70e85 0x1e440f688df1066 0x159c07787cd01fa) (w 0xf0440685430ebe 0x28c487869e81fb 0x25c12e804305de 0x8bc300822504be))) (q (q (w 0x1b2c13340438ac2 0x27ec39640a3869e 0x12dc002422586e6 0xc540d181bd04bb) (w 0x1cbc11287268347 0xdec20541a38346 0x68c1fd81bd0e0e 0x12dc0d183fb0c76)) (q (w 0x68c1a0872a8347 0x1c9c1a981b6844b 0x1c1c1bf872d03b2 0x6de0d1872b044a) (w 0x26442683530e4d 0x1cbc0df872d0636 0x6dc1bc886306fe 0x6de3a181a30e56)))) (q (q (q (w 0x20e2112c59f0cb5 0x43439a83ad16fa 0x1cbc39d8a0b034e 0x14ec39688690136) (w 0x1c9c0eb82050dc2 0x1cfc0db84490666 0x68c39580730bee 0xa144648098834f)) (q (w 0x37437082050566 0x167c039823f034e 0x68c39585f70e7e 0x28404c40738b2e) (w 0x2cc14e40a1847e 0x85c282872701d2 0x3405081d70416 0x68c395839f0192))) (q (q (w 0x1c1c25485590a36 0x16d412a811e8143 0x282c39a860d0c56 0x8fc050833303ae) (w 0x17f42cf85990b3a 0x165c0db81a30e56 0x68c395865b00e6 0x1cc47981b680e7)) (q (w 0x28612a82b880e7 0x4ac25881e7039d 0x76425488f30c42 0x1c1c2b083430136) (w 0xd1c1aa87270e5a 0x6dc306807306a6 0x1ce2fe81a30e56 0x1b4c0b28bc90b7d))))))))) (q (q (q (q (q (q (q (q (w 0x13442678585074a 0x17f42b083430962 0x2c7a04dc4cf1756 0x29ec41880e9851a) (w 0x47e2fe86310626 0x37437082df07fd 0x82c1ab833309d6 0x26c393811f0e56)) (q (w 0x1cc39880ef0e0e 0x186c26784d10b2e 0x2eac1c487428137 0x1cb403980dd8e62) (w 0x35c074409b8136 0x17f418a8329019e 0x562067c4cf09a2 0x3a603987310cfe))) (q (q (w 0x134428a85990cb5 0x196a08fc72b099e 0x227c32d4159877e 0x47c0ac847d003a) (w 0x174c07485f30642 0x33c39584cf09a2 0x17f430d809b0e5e 0x12dc1a2409b8392)) (q (w 0x26e04d859f0e7e 0x8bc39a84710e4d 0x1cfc05a833f080a 0x19ac2fb80d90e5a) (w 0x1cbc1f6801f0712 0x1844307864b0842 0x18844d585ed0c26 0x1c1c2fe8325044a)))) (q (q (q (w 0x1cc45d5874301de 0x1caa00fc09b00e6 0x7e04d801f0d56 0x129439a827b038d) (w 0x2eac3a1849706c2 0x1c1c00f849b0e76 0x26e039873101de 0xf401380d11239)) (q (w 0x252417840cf8696 0x136439580cf0e5a 0x1cec39a809b0e5e 0x1c1c00f849b094a) (w 0x7e039873101de 0x18943a184cd04e5 0x3bc38384ad1756 0x26e0398731003e))) (q (q (w 0x26c39a89410cb5 0x57204dc72b003e 0x4ac0c184d10c1e 0x29144d486250c3e) (w 0x7c2fe8735157e 0x1cc3988bab0936 0x1a741c4872e819f 0x1cc45d58743003e)) (q (w 0x45439340d180e6 0x33c30f85ed109a 0x1cec04480d10e5a 0x1cc407787070136) (w 0xcea04dc01f00e6 0x35c0fd81c30bfa 0x7dc344867d0652 0x29ec31284d10396))))) (q (q (q (q (w 0x187c2f68327096e 0x162068c09b003e 0x2cfc27080cf010a 0x1cb41a88385007a) (w 0x11d433e872701a2 0x17b40e58329064e 0x189430f872f09a2 0x2eac3a18a7b0d3a)) (q (w 0x1c1c2fe801f0136 0x7e039873101de 0x1660ed8317064d 0x122a039c34b1381) (w 0x11dc46e408585be 0x1e5c193832d14ee 0x37204dc2530e7e 0x1cbc189872d06e6))) (q (q (w 0x4ea067c3271066 0x3461cf823f037a 0x2eac3a1827b01f1 0x7c01d80d10e62) (w 0x1c415d40d985ce 0x1cc411f825505ca 0xb9c06c870701de 0x33c0eb81e504da)) (q (w 0x1c600f809b0076 0x1cec09783730e59 0x9f421e84b50956 0x45c422872f04aa) (w 0x3bc25480d50e62 0x26e39a835b003e 0x1c1c06c81e5019d 0x159c2b5873f0136)))) (q (q (q (w 0x240426a407180e2 0x26e13d84ad06c2 0x53c04d89110e71 0x131c477873b09ea) (w 0xe8417182eb09f6 0x3bc383827b104e 0x7c5d587430116 0x1bac39a409b8e62)) (q (w 0x224430683b90e86 0x1cba067c01f0c3a 0x1834309874306f2 0x22c2b185da81b3) (w 0x164a06ec23f04aa 0x1cb43978a7f15d2 0x143441c84a50772 0x176c20e84550e6a))) (q (q (w 0x95431585b50bae 0x17ec06c859d14d2 0x33c2cb80dd0e86 0x26c2b38107047e) (w 0x7a42e740cf803e 0x159c3fd823e81b3 0xa41e6833c81bb 0xebc39a872d06aa)) (q (w 0x17c42f186091132 0x7c16581e90b3e 0x3a612a85670a4a 0x115403cc0791309) (w 0x18041bc88390e86 0x22641aa872d0002 0x95406e80e90132 0x1d0c306842c81bb)))))) (q (q (q (q (q (w 0x1c1c43187350952 0x65c0de81bf04fa 0x7c06784cd01ba 0x159c04d80710e56) (w 0x1c6038872b0cb6 0x26e03882350e4d 0x1c4393854d0909 0x1772067c01f0c1a)) (q (w 0x266206ec25504b6 0x33c39740e98bf6 0x7c2a680e901ba 0x1cb403887270616) (w 0x158c2ee409b8136 0x26c3a1808b0c7a 0x1c4393854d0616 0x212459f409b803e))) (q (q (w 0x153a067c54d0486 0x1cbc1ee886508aa 0x33c396827b017a 0x15341ab8bab0e86) (w 0x1c1c00f80710e4e 0x33e04d873101de 0x115434e88650e5d 0x13bc04585dd0b2e)) (q (w 0x12dc3a1827b05be 0x1cc4067872b1756 0x1c4393854d0136 0x954299401f803e) (w 0x17ec18a80ba80e3 0xd6443e87468137 0x3f439240bb873e 0x61440f875e819f)))) (q (q (q (w 0x64422b40dd901a 0x210c1b880c7050e 0xa1c15840e982ae 0x85c5638427011e) (w 0x2ac07486c900da 0xe7c00f80310896 0x2943d380bd0f76 0x3a60c280ef0e4a)) (q (w 0x12bc14983030639 0xc40d88447054e 0x7c0778725073e 0x37606e80e88063) (w 0x1c941aa81af0131 0x7a04cc01f01fa 0x95433840e98366 0x38c23081ff0286))) (q (q (w 0x1f3406781b306aa 0x26206ec01f01ba 0x3743f3880d01b2 0xc204cc1850ebe) (w 0x1f3405e87bb0ff6 0x1d7c40685670132 0x1c9405287a7030a 0x61404c87cd01fa)) (q (w 0x9743c840318bee 0x1c940d780998062 0x2963e6801f01fa 0x36601884b70f21) (w 0x126c05586b91005 0x117c11c804b0f76 0x1e42025c0310f22 0x1f9c055c03109da))))) (q (q (q (q (w 0x7c025c04b01bb 0xc5c2ce85b681f3 0x2a8c193852f0042 0x7b453c856714ee) (w 0xc43c880f9101a 0x91414281d48043 0x29406c802081f3 0x6c400f4021819e)) (q (w 0x1d7c1a8819d014b 0x37406487a70042 0x843af82350f9a 0x2e5c3c840d98f4e) (w 0x11a411d40dd8062 0x16c41e8823d01ca 0x108c06e880d015e 0xc5c18a861f0f76))) (q (q (w 0xca44c385ed0be2 0xf41ad87e7093e 0x1e443d380210ebe 0x128a057c0d90062) (w 0x67454286b3096e 0x118402e801f0362 0x1d7c3d38351015e 0x33c01887910042)) (q (w 0xc43c881990043 0x234405587cc815f 0xe401940ab8fce 0x10940c980890282) (w 0x13142c882930d36 0x9d400b84b5085e 0x15fc230817b087a 0x228a055c0ab00ba)))) (q (q (q (w 0x29405540d98406 0x95405787cc8157 0x12c3e640ab8156 0x26f400f81b10132) (w 0x1d7c01089df101a 0x33c01887910156 0x12d458180168043 0x12e33881428063)) (q (w 0x8204cc3f70d31 0x10f40a240ab8cde 0x2bc4558020815f 0x1d442ac83a105ba) (w 0x38c00f40af8aca 0xc6c14c83a0819f 0x38e077874c81bb 0xe940a6858d06d9))) (q (q (w 0xc6c27286c10cea 0x3f6106849281cb 0x1dea083c35b14c9 0x12bc13241138226) (w 0x51608b877e823f 0x1dfa0a7c35500e1 0x83c3e24159896e 0x59629b87be82bb)) (q (w 0x135c0bdc0d3003d 0x28a41d98114830b 0x5400580130a02 0x6462528ab68017) (w 0x299c0d1caa9064d 0x15843ad41a78ef6 0x2eac3e441af8ab2 0x6960d2801e8363))))))) (q (q (q (q (q (q (w 0x1e8a0d9c1b5003d 0x6d63db87ff1236 0x176a0dbc3e310dd 0x820e1c455061e) (w 0x1bc21d41c79756 0x109c246808e839f 0x236c0c989c883ab 0x21c1aa80170062)) (q (w 0x1ffc21e825508c2 0x144c097802c8063 0xc4390802d803e 0x9f412a80210bf6) (w 0xabc3ff849b0fc6 0x95413e802904ba 0x71c12987e30f92 0xc62b385610ad6))) (q (q (w 0xb624d82550059 0x135c0c9c4af003d 0x79e2fb803083b7 0x18ea0e7c3c3039d) (w 0xb9c00285d70aaa 0xc412a84b7047e 0xa820fdc5570ac2 0x229c34e812b09a2)) (q (w 0x64c03c420d9066 0x9f42fd85ab13d6 0x8412a843d0072 0x9f40ca84d680f3) (w 0x47c17d8255087a 0xe403c8369003e 0x7ec3c1843d04aa 0x15842b5855703ce)))) (q (q (q (w 0xc5410640798062 0x1dfc0ac84bd0f52 0x1a741508832823f 0x4ea0f3c7a9062a) (w 0xe141c380d3084e 0x1e52069c3130f2a 0x17640d583071082 0x17ec31585b50b16)) (q (w 0x79c06985f50c1a 0x183421e85fb09a2 0x1aac25d801f05ce 0xb9c00f81cf13ae) (w 0x1f140ac849b08c6 0x183408f81450efe 0x275c25984e881a7 0xff41e183c50fee))) (q (q (w 0xf6425581270456 0x514306811f01a6 0x17dc069c253087a 0x71c2ab80790f7e) (w 0xc401085610ad6 0x1e616885948063 0x47e12a81ad1131 0x7a014c2550051)) (q (w 0x12dc1fd412782ee 0x6ae26d832882ef 0x16d432685970385 0x27b426b862b099a) (w 0x17ec12a8455037e 0xa43ff41ad8c1a 0x18045c987e3025e 0x15c2097c1d90952))))) (q (q (q (q (w 0x95c46241c3906a 0x1ad409781c3059a 0xc44b986010952 0x271c5f185928063) (w 0xd344348ae90256 0x18aa097c0210c02 0x53c39041c3955e 0x18040e18031029f)) (q (w 0x1f2430689bd0f1a 0x4bc3db8021039a 0xc40ec814e8063 0x7343e4812f0f6e) (w 0xc64de878d0042 0x183426885a10c39 0x129c018412f8042 0x1022018c12b025e))) (q (q (w 0x24453d80d70302 0x211436789d906ce 0xde43db88630c26 0x220c002412f8626) (w 0xe7c09780310356 0x6643e440318626 0xde401040318062 0x53e1b08020825f)) (q (w 0x16520c0c27b0041 0x11cc00f41ab851e 0x22e04580208387 0x7a0e3c3890041) (w 0x94415a40e781ce 0x73e17b8ae0839b 0x7ee30a85fb168d 0x46e08d8425091d)))) (q (q (q (w 0x2732112c3b70041 0x12041ed4239858e 0x1d2a11dc03d0f72 0xb7c24e423d817a) (w 0xe601d8038848b 0x5e212bc60b08d5 0x15ec21b41798616 0x97e2d8858084bb)) (q (w 0x55207cc20701f1 0x118411941558bce 0x2be2b380ae8467 0x63a132c60b0a79) (w 0x954161418f8bfe 0x206303808084cf 0xd2139c2830501 0x18f40104035861a))) (q (q (w 0x9f631b802084f7 0x82141c5c50041 0xdfc01042858b96 0xa3e1c88020851b) (w 0x82149c38f0041 0xe0c01042998702 0xa861c68020853b 0x82157c38b0041)) (q (w 0xfac01042b18aa2 0x8631c8020856f 0x20a15cc62709f9 0x55c00f40838c4e) (w 0x54e0a9801e82af 0x7a0b4c169003d 0x1bc00f415b82b6 0x37e06f801e80df)))))) (q (q (q (q (q (w 0x7a06dc0db003d 0x1b400f40e181c2 0x1a6034801e80db 0x7a153c2a7003d) (w 0x5d400f417182e2 0x5be0b7801e82eb 0x7a0b9c173003d 0x22c2ea401f82da)) (q (w 0x34c21e816d8302 0xb0e2b587bf0ac2 0x4ec163c1b31085 0x1ccc0ab8371054a) (w 0x1ea425b821b040e 0x17dc3bf81d71066 0xb96142808e854b 0xb5e2da82d70115))) (q (q (w 0x2f42177c30309f1 0x9a43e2430d8d36 0x73c39b4269829e 0xbb218ec69b0afe) (w 0x1a6c18e805b039e 0x16e2bf843d011e 0xc6c255895b0f89 0x61c3ca87a9002e)) (q (w 0x76a0c3c28f0542 0x69404741cf8366 0x2b626a80ad03b7 0x1cca176c293011d) (w 0x1cca18ec0e101b6 0x1f52073c0e701be 0x1b407e808f0366 0x3040b1873300aa)))) (q (q (q (w 0x1560a9815702b6 0x132c0db839b0449 0xb1c0b940fd8326 0x3f4218806f054e) (w 0x15602a837105a6 0x52207ec0690161 0x1452029c05301c2 0xcb419380d7062e)) (q (w 0xb1e0ab847a836f 0x1cca0bac31d02e9 0x56c1b842d382ae 0x1f12145c28b02c6) (w 0x125c24d84d5029e 0x159c0f688de8643 0x9b45268126867f 0xcb406482a5096e))) (q (q (w 0xf8408b803b014a 0x54c0ba42a586ca 0x109c0e581e70516 0x29fc355813b09a2) (w 0x19f413683b5149a 0x29ec15281d703ca 0x45c1b283e1094a 0x14820bac03b014a)) (q (w 0xee42ce82ab060a 0x159c1b2833f094a 0x26020bac1750f92 0x1294355812b0962) (w 0x34c25b88f30f7e 0xd6c19285250076 0x1b8a0f3c1750302 0x18340f387c90ace))))) (q (q (q (q (w 0x1c4a0bac1750302 0x292c2d141e78952 0x7ac2f9865508fa 0x32c06a89130a0e) (w 0x244c0f282e68197 0x165c19f87c90e26 0x155c16141eb82ea 0x2b6c0c4819e854b)) (q (w 0x32c3ca86811272 0xa9402c8503103a 0xc941b1871301aa 0x5d40f3852503d6) (w 0x7b448940cb84a6 0x1c4c06587c9033f 0x107424340cb82ea 0x135c0d2842682eb))) (q (q (w 0x6cc0ea41e78bbe 0x1a409341d5834a 0x70404781eb81ce 0x1e5428a8385070e) (w 0x1f144d480fb01ee 0x75400084e90956 0x267431684cd09be 0x10f41ea816d0c1a)) (q (w 0x2a8c1978665083a 0x1dfc1de881f0256 0x74409187bf0196 0xed411540f78952) (w 0x178c2ff85310f8a 0x5ca07bc7bf01ee 0x22c1c940fb80d2 0xdb451a862c82db)))) (q (q (q (w 0x107450c422b8c2a 0xb244788592854b 0xb262a689308587 0x4e009815f0211) (w 0x41c0d386cf0491 0x57e14e82fa8213 0x1eda0d3c2a90249 0x14044eb42498bc2)) (q (w 0xcfe0c08020860b 0x69e0c080ab034d 0x52409f84ad0241 0x67401982748243) (w 0x21ea019c46100ba 0x4fe2bf843d04aa 0x9d614e8299011d 0xcca1a0c0e9075d))) (q (q (w 0x2043a84345819e 0xd021a7c75b0eae 0xd6612a83530616 0xd6e25484a50e2d) (w 0x197a154c2a907bd 0xd8614e827505f6 0x1f221b6c14f0041 0x3bc5e74379931e)) (q (w 0xdfe065874c86f7 0x21742eb845d0bb1 0x131415c827c8703 0xae642e80170bb6) (w 0xe0e03680e1024d 0x10d421483f10575 0xdb41ed406780ce 0x1e41ef4389824a)))))))) (q (q (q (q (q (q (q (w 0x2f43d140798562 0x4dc0dd88948717 0x12b415b8110826f 0x1aa422c833a8223) (w 0xe3e0de859a871b 0x24921c8c0e909ad 0x2eac3bf439b84aa 0xc0c18089ea875b)) (q (w 0xede034808e8767 0x8821c6c38d07a5 0xf0619983bd819e 0x13401b8067078d) (w 0x1f5c0ab86df042e 0x1a40dd801f024e 0xa2c1508427011e 0xe2c3db82af077a))) (q (q (w 0x7e1cf81b10442 0x184c03487cf024d 0x13c3db808f026e 0x1b7c08581c70526) (w 0x2d741e08027040a 0xd2c27581b1077a 0x7e1cf8221003e 0x7c1cf83790eb5)) (q (w 0x43440887fe806f 0x1b7c0ab80c701e2 0xccc27d82110402 0x129406e87b705c2) (w 0x7c052819d0fc6 0xd5c1298123077a 0xbb200fc39f006e 0x13c147813715f6)))) (q (q (q (w 0x80436f404d86ae 0x13408583330422 0xd5c0d8801f0f46 0x8841cf83bd006e) (w 0x13c4047401f873e 0x13240b9403789c2 0x13607480df09ae 0x19e00f811f0f91)) (q (w 0x922063c1bf09b9 0x1e8c00f87c900e2 0x7c3e4836100ce 0x7c07487c880cf) (w 0x7c3e4806705b2 0x9d414d865e80cf 0xd0c17d895481bb 0x10f4255802900fa))) (q (q (w 0x7c12a87c880fb 0x1074094406780ce 0x16d41a1808a81bf 0x134c2598b44821b) (w 0x1f442e83030602 0xd1c3d1843d0956 0x1f2412a83530eb6 0x10c1a1407d803e)) (q (w 0x135c42e85da8253 0x53c0868455026f 0x1edc18d895b0ffe 0xd1c3d1812f04ea) (w 0xe9c1d583530eb6 0x19c00f87c90752 0x113c10c86ee82af 0x88c2ed8b450fc6))))) (q (q (q (q (w 0x21740c982a700fa 0x412488690856 0x48c0d688390f6e 0xe9c1d583530eb6) (w 0x18044c085b50752 0x1f2403383470f46 0x1f62548157003e 0x110441c885d0c09)) (q (w 0xeac091807d036a 0x26042da83a9074e 0x55c306862d09be 0x19c1a387a30c02) (w 0x1ffa03ec01f0f92 0x2c6c3008029005a 0xd1c3d1875b0ad6 0x19c1a9807d035e))) (q (q (w 0xeba014c01f0f92 0x9d41aa81b9061e 0x1f24014872104f6 0x9f426b402d803e) (w 0x1c84043862080cf 0x183400f87c90052 0xae425a401f805a 0x118402581fe8053)) (q (w 0x29c2f5402d837a 0x13602681268097 0x1f2400f80050f19 0x26c203ec7c901d2) (w 0x1d6c17f808788aa 0x23c3d180690062 0x29415082af038e 0x7c3c680ef0e42)))) (q (q (q (w 0xe2a018c39f0362 0x8343ad40a7866a 0x1a422a84271362 0x1e8c1478293011e) (w 0x1edc18a8613014e 0x3bc39080a50062 0xe7c0d8801f0f1a 0x29e3eb84828063)) (q (w 0x5ba018c03100f9 0x23c03480a9121a 0x65405282250526 0x31426484e880fb) (w 0x6a4157808e8153 0x12dc01840c58376 0x26fa00fc01f0f1a 0x60c0814031829e))) (q (q (w 0x55e15b82328207 0x134a0b7c2f5084e 0xa9413a419590ba 0xa8404741a984f6) (w 0x32a0d8c2db035f 0x1d343df81ed1416 0xf841b240cb803e 0x1cca065c1810196)) (q (w 0x13ac199810b040a 0x110a0dac34b009e 0x14b40f785f100fe 0xee42b386090872) (w 0x8740e2407f8c02 0x1fa0dcc5ef08ce 0xee44e88a7f09a2 0x75c304407f894a)))))) (q (q (q (q (q (w 0x1fc3ca834b0666 0x5040a7818a83ff 0x2ac4eb414189aa 0x6043a6807700f2) (w 0x1d40e24077866a 0xf6c03b852903de 0x1b40318141095a 0x49c0b8806900de)) (q (w 0x6e423c84cd0c36 0x159c05283350c02 0x12941dc81810e9a 0x18a03bc5970f7e) (w 0x1334039812700d2 0x1f1410289430e66 0xd2c03584eb0666 0x12940ff80770f2a))) (q (q (w 0x1d3405287bf0772 0x43427c4077819e 0x5c3ca885d056e 0x118421e81b5096a) (w 0x1dfc067818100ee 0x1d34052801f0196 0xa0c41e817480ef 0x64c153885d13ae)) (q (w 0x1efc230843d096a 0x167c05281810b9e 0x1d3403b8499003e 0x1e61db812680ef) (w 0x6ba065c2a1055e 0xba41544141855e 0x12f40a0824d0156 0x604157828b038e)))) (q (q (q (w 0x1a743d6418b8116 0x6be447818b10a6 0x62c0a084831679 0x9641f341b58302) (w 0x1444460845104ca 0x1af41d082e305d6 0x29fc2f883a50d52 0x159c1dc84a50a62)) (q (w 0x80605e87ac83ff 0x7c08681b503fe 0x115418385de836b 0x6040c581410906) (w 0x13ec05a88ee83ff 0x6c1f2850f07ae 0xb8c175823708a2 0x1aa434686bd0742))) (q (q (w 0x29fc298851f074a 0xee42528a0b127a 0x16742cc85670246 0xa4c26680788037) (w 0x1eb401386130c42 0x6d40ff801b0f32 0x6bc2cb85990b3a 0x17e406780a5003e)) (q (w 0x115418385dc8037 0x6040c581410906 0x1e403f87ac80f3 0x1e600f810d0d3a) (w 0x250434e818b0f25 0x1e600f80790f32 0x5ac30d80750a41 0x18042ce8599094a))))) (q (q (q (q (w 0x52c22640758402 0x5c434c83231486 0x4ac26683f70a2a 0x1e4c35884a51356) (w 0x14a40ff80750f32 0x165c2cc859d0a56 0x774199834b00f2 0x33c00d81d703de)) (q (w 0x6e00f80a50bf2 0xa1455080fd011d 0x217415b842709f2 0x118421e84b5002e) (w 0x1dc05281810036 0xfbc34381f88037 0x163c00e851f0ba2 0x159421c85350a5a))) (q (q (w 0x7da00ec4a50772 0x1d63a38a770556 0x8427c845b00f9 0x1ac266834f0116) (w 0x8f43a489ab004e 0xcbc03a80cf03fe 0x60400e85970b32 0xee42528abb14fe)) (q (w 0x1dc00f87510aca 0xa0c27c40218036 0x894153885d0016 0x10f400b84b5056e) (w 0x9e230800b8302 0x1dc052801b0042 0x861dc88fe8037 0x118421e885b0969)))) (q (q (q (w 0x2940c080210ea2 0x6c057898f0b3e 0x50200dc01f00ee 0x1d6000828b03d6) (w 0x6c389819f003d 0x13e415b818680ef 0x250c1dc87bf087a 0xc14141836d0f8a)) (q (w 0x13340c982a710ba 0x1e638984a90302 0xa4c3e28bc70a15 0xa1415787a906da) (w 0x1d40d281b3011e 0x1dfc0c0871300f2 0x1d600d801f00ee 0x10f417782b7067d))) (q (q (w 0x213c4a183b90a6e 0x1404141836d041e 0x6042668193054e 0x30c012827680ef) (w 0x115407d80b1024e 0xa840a0842700d2 0x1dc48080010516 0x207c00d801f00ea)) (q (w 0x38c3844025803e 0x6e00d802500eb 0x55a012c4610261 0xa0c1b64077811a) (w 0x1f620e820880f3 0x294067887d0339 0x13444e8407f84a6 0x761dc8a7f003a))))))) (w 0xaac53f8a77025a 0xd9419085650772 0x8d814a 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,990894183341555753),(1,864790644257194028),(2,106113609932844),(5,65289410570952820648149032),(6,6107627540),(7,9445795941159391469737),(9,8633995048241497014419),(10,128657491853475),(11,1153043564894748832),(13,125357211844734),(14,3984951631867038498856),(15,1867876),(16,57181383237677),(17,65893098762568131694133292),(18,1153042464376094873),(19,60754426082858719668174888),(20,77379222412660790986539166),(21,6752319071829623316532),(22,9445638295379613261972),(24,7969961822626344280190),(25,68916926084239134094000281),(26,633894216302315666135517044881),(27,9445732883615500714137),(28,1153050712592744550),(29,15638241382),(30,100616656592982),(31,13423403111),(33,2251602503416454389421705592602649),(37,900817243528798345),(38,633891798708908337010945818764),(39,7969817698090406297748),(41,7969898764533436194949),(42,60755606827632617715138604),(44,3557105699),(45,77378816525725682053136487),(47,756688309946753156),(48,574464631271698236443916009613),(49,900812294115631236),(50,1044904939383906359),(51,9445809447010470985854),(52,9731940396),(53,968374537346556052),(54,9463439404),(55,13758472236),(56,12953542840),(57,6752323570481449033864),(58,105564391800872),(59,1153032016197001342),(60,140753260699774),(61,14027366532),(62,130855373946982),(63,905323042246434880),(64,38085000704554443452637257),(65,1076488965479981159),(66,1153051260469190700),(67,6494015110253986848908),(68,14362927207),(69,16040050790),(70,42539758470645332447635784776550809640),(71,11678236816),(74,3837319124235667644433),(75,468396903785332753),(76,164384102629452),(77,69825766842421),(78,396364599655669791),(79,8560194582591139094669),(80,120959769518233),(81,1153027619761102892),(82,1319065),(83,4726365991507688231897576397439079),(84,66498890009095434948272279),(85,140752186228838),(86,1153043565163249838),(91,69822948220972),(92,4501537032622733172755),(93,869296443176157224),(94,4362559543),(96,97318121750572),(98,102815142977662),(99,1153027619828342929),(101,8117409653533384359980),(103,12147957909),(104,106113140170796),(105,4706086065340787038598845354737705),(108,70126146939164004134969480),(109,10268876947),(110,1153027619827990572),(111,7933005245047116709943),(112,10268876933),(114,20272978518421783865545983890439782418),(115,864790645130305600),(116,1581217),(117,269902968419188923580549472274),(118,360328107062009881),(119,532505),(121,454914145805590601),(123,39216120355821278877709573623113875481),(124,1031424931727171628),(125,990879889287684140),(129,28713980702916877089955861),(130,14462634679850527547410),(131,12215287927),(132,6863008549519455789094),(134,131400095686697),(136,968382782207369342),(137,864791196093284397),(138,110514207531161),(139,14831583285),(140,328785315336847385),(141,118761685704863),(142,1153027619761234080),(143,12953510069),(144,455616946485482163241080733832),(146,130857454583910),(147,120957017686156),(148,255037411118972363560699854873),(149,91),(151,12953542782),(154,905316444572622988),(155,9445804944510355374240),(156,55617265910073566033576024),(157,792721499642830892),(159,130855374168233),(160,12550537342),(162,121508921245760),(163,32040260867456313921413138),(167,14967038078),(168,55314591999032214910992485),(169,12550660251),(170,3837386676579804274711),(172,105565196386349),(173,14698373275),(174,117660630319190),(175,12953460862),(176,120409073803309),(177,119859318120492),(178,109964048924744),(179,55617339886201041664155656),(180,14832328845),(182,891805646093008998),(183,9445638286581439643692),(184,120957017735316),(185,120957017735308),(186,1153052362329890918),(187,106114214789173),(188,129755862540457),(189,1425569),(190,69217755442446662150045798),(191,125905424130092),(192,2105470),(194,1153043565163184302),(196,455617246650586417088082116625),(198,531454995149791251),(199,490951190168395849),(200,1053962173263970393),(201,1810651),(202,1153051811634675920),(204,4362526773),(205,3557179437),(208,7379521881134630494280),(209,6715371477258046160941),(210,1319071),(211,8781704148955591327846),(212,8781555508725532311654),(213,1071986469458370604),(214,12953198719),(216,131404190056574),(217,1319057),(219,3911115109377887207442),(220,3837377679278033371177),(221,10805780625),(222,12953329817),(223,12953329809),(225,99517144965164),(226,257522057164262559166106845188),(227,12550856830),(228,6913024044),(229,26576117836),(230,584362711161498060632718368812),(231,1153043565096075409),(232,3837377679275214446597),(233,1071982617677865062),(234,8707908152264472969260),(236,463901001209159705),(237,11678261392),(243,77379960363496232195850284),(251,1787984580960362514),(253,4685941401522220113956),(254,4501537034272000925731),(258,99516876611628),(259,125905155678252),(260,130857454321766),(261,99517145063468),(263,117657945423937),(265,215418191262929458797800980484),(267,99516876365868),(269,125905155432492),(270,468429893160738821),(271,1026913085091373101),(274,14967070846),(277,2576158191346534196479206449405956),(281,1153043563887837337),(282,12953510057),(284,4095375366388906606596),(285,8449509606301105332326),(287,12953460780),(288,98966247579700),(289,100616656707686),(290,1153047412648255532),(291,96218475946086),(293,100617059360870),(295,30529029819480226199150596),(296,100067035111527),(298,2105537),(299,423386749323370515),(301,14027333819),(302,1031424931324518553),(303,900820541056557159),(304,36876074749801035976720409),(305,454907547728814105),(307,8560275649033497944166),(308,8228112617279060516928),(309,69825297080375),(310,1044961020786016300),(313,10994736874783047458850),(314,12953190526),(317,17248559230),(318,16040845438),(319,3984965149814021619780),(321,16040943742),(322,16040452222),(323,102816082649132),(324,633883637500336694137533497496),(325,12550692908),(326,12953510014),(327,12282224766),(328,1941631),(329,12282355838),(330,9999671349),(331,1031434277172854828),(332,12953444478),(334,12953313406),(335,7950996749916597936591788721905699),(336,12550660222),(339,1810637),(340,8781704141259010261094),(342,130304007315500),(343,12550791294),(344,131407411134566),(345,1062946280492531756),(346,8707655929794820931628),(347,14966579326),(349,1062946280089681964),(351,6778478637),(352,217706389553168),(353,274854124556255105468384968743),(354,824258248953724972),(355,129205166825516),(356,9445795929613512548454),(357,468429893160771625),(358,396347005456244744),(359,131403519107230),(360,100067035119783),(361,7084391986505630908480),(363,1076429586952806473),(367,11879653420),(368,4362461229),(370,131402243899518),(371,15906676780),(372,1153052360249057324),(375,9445804951657180807212),(376,35738087776296),(377,106114751643692),(378,11879702572),(379,1712333),(381,12953460894),(382,106114751733804),(384,15906480172),(385,15906725932),(386,1053962173263904920),(387,11879456812),(390,9445804936813304160414),(392,69827176415287),(396,1153027620029792300),(398,864780199165861952),(400,77379369887507797225709632),(405,105563317854232),(408,477432691349012484),(411,6530611312989726621721),(412,3691298838),(415,15973728382),(416,140750441873584),(417,60480052191273),(418,101167217803417),(422,69826370822199),(428,12953493673),(429,13423018073),(434,9445597740985217450037),(436,1153051262348501168),(438,140753462026366),(439,71335183583371458252169318),(442,869294244623491116),(445,10201587777),(447,864783494277496885),(448,130857454772400),(449,990879889220476972),(452,9445804950007376232550),(454,35666484842910448221470724),(455,999917878492274841),(456,1153043565163184321),(457,1071965574308085862),(458,1053962173263577112),(459,224853215133712),(460,224307486343244),(461,12953510041),(462,1058471818325942316),(466,216061149134924),(470,105565196902452),(472,108312768168068),(473,1067472970534256684),(484,112163609419908),(485,106115020038188),(490,179227241021511),(493,14362935495),(495,130855172620390),(502,220459195646028),(505,98966247776308),(506,7084238822330750910504),(507,222658218901580),(511,8707705475438841454636),(512,3911115109377417396240),(514,6778749001),(515,288255667133988880),(518,112710814679172),(521,1067481769849749549),(522,1031425481080111148),(523,120407396073604),(524,129203489095812),(526,15638012006),(527,468429892825489444),(531,11879563308),(533,69822948237350),(536,65893984305373307787018284),(537,128654337433645),(540,59380406493204),(542,1712329),(543,222852178838882133406038245392),(544,9445732885817208340632),(545,3726688208735562776580),(546,14027399313),(553,1153052361860161737),(554,1712273),(556,216057726263300),(560,14564270233),(566,3984965149811403989012),(573,129205166882860),(575,125907236102188),(577,1049464070926041191),(580,71937211045518453808709654),(581,1153051260469248169),(584,972895730300821651),(585,6899870506421901688876),(586,463924643527991334),(592,3800421132487614603289),(597,14564384969),(598,14564384921),(600,4095668131704727093292),(603,434221),(604,9445804952204318916652),(606,129205166456876),(607,842266049990410284),(612,122608030015634),(617,1153043565163249872),(618,1153043565163249824),(619,1153043565163184288),(624,11678261401),(625,31435871735624143372337174),(627,8707894634869057962028),(632,1153043564894355601),(633,824258248953348140),(635,3320756242576816054302),(636,9445804952206936621100),(637,52231164772376),(639,70124486732194070666453036),(641,3691421721),(644,100065759207478),(645,105565331324982),(646,12953510032),(648,55528424456208),(650,3911115109376611991556),(651,257522056795273634496387366916),(652,302093036734698111710867800108),(656,3726584616595935608836),(657,6752323575426029756460),(667,109961363914817),(672,106115086327859),(674,1153049063325278384),(676,833265441161150488),(678,15637749862),(682,16040452198),(696,3244077),(704,109962437927015),(712,633895425966095133300089233584),(713,4095654622005155168302),(731,477423345500176388),(732,4501496478783664046084),(736,900820541996081253),(739,5192871329514251331994331001659550),(742,129208186880102),(745,549504032302391315),(752,69822948237357),(754,70125113921492577663877265),(772,59380406493220),(791,14027333815),(792,5906014213),(801,51682885427225),(806,8523710556),(807,60453080139246041629401236),(809,1071984269025935462),(810,224852409729028),(818,3252551),(820,166077403279976478180535995847112170553348),(827,486445941139071012),(829,837757501822165033),(833,129207046316134),(842,77379960363496781145694330),(845,11879653534),(846,884795),(851,531476438982516806),(853,6174736437),(855,3557064709),(867,756693807639068712),(892,824251650810232934),(893,810737003167514676),(897,6789226070776260657254),(921,864780198695960640),(935,819744202422255670),(963,56631627194404),(974,29140078370836),(978,38551344259603541972541437687999569988),(981,69822948237334),(984,1053962173263855674),(993,155036709797915),(1010,129208187142246),(1019,756693258285949060),(1034,12214337590),(1035,819744746271850540),(1042,486444289992532009),(1047,77379960363470937186582646),(1048,3691421716),(1049,3959857188),(1050,218255339962372),(1052,12953542800),(1053,3984965149812410720297),(1054,486445391383207977),(1057,102815142985872),(1058,3959857172),(1059,55528894382121),(1062,56628540227625),(1063,14362542169),(1069,1810540),(1070,1941725),(1076,572013781484757033),(1083,3557105669),(1086,833265447134036008),(1090,837758600931737658),(1091,833258850064269364),(1092,97318120980524),(1095,59380540940324),(1097,5839028244),(1098,828762947555868816),(1101,30240126828564),(1106,8412580045369423429668),(1107,753723),(1109,8523653165),(1120,6644228134),(1126,29139205824520),(1127,7416419875631530279070),(1129,837757501822681129),(1130,7416415375880193605790),(1131,3959857177),(1132,2251609940123301666887350513639463),(1133,6174728212),(1134,753715),(1135,486445941139087396),(1142,55530236583961),(1145,1040492),(1147,70124191552762045392953493),(1148,531478637602889783),(1161,3557064729),(1165,572004985391734809),(1168,486445941139406884),(1169,328785314464317460),(1170,140750441865369),(1178,328791912607907865),(1180,328785314934104084),(1184,59380540940361),(1188,56628808704041),(1197,47832447205401),(1204,3691421732),(1216,8523792494),(1218,8523792478),(1223,4362444841),(1226,864760401983127606),(1230,1040476),(1232,1810559),(1236,531473140380385302),(1240,62870636635070971071570060),(1246,30240126902313),(1259,1053962173263904832),(1269,1053962173263806516),(1270,122604070322294),(1277,56628540252201),(1282,463926291654434857),(1285,56631627423780),(1298,810733155279609988),(1300,1053962173263708200),(1302,38387305910397901178519568),(1304,302093036734689081968336068629),(1309,572022027821768727),(1312,38387748600715076633305108),(1314,56631157776457),(1318,13423386765),(1328,486445941138989091),(1331,102266795630643),(1332,7181475932),(1338,574459795051730762488013561893),(1341,434195),(1343,6107627588),(1350,531478637602889778),(1360,905319193217540233),(1361,876645),(1368,11207630901),(1371,1053962173263970376),(1373,6778716237),(1376,549471593823551514),(1389,328785314866995220),(1390,531457195313979417),(1396,531457195314110505),(1402,101167352037535),(1403,6308945990),(1423,4501537032623471607829),(1432,7969961814379872854164),(1449,7969961814929762885780),(1463,60755754297986471634763909),(1471,6789217060823797268548),(1472,55529028624429),(1479,8188108877),(1489,66497819971824075770593324),(1491,33551602663468979917799451),(1493,1040449),(1507,47832715681817),(1511,83571407069208),(1519,122601385418777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479550 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8940e781db09ad 0xc0c180828513ae 0x10f404285dd015f 0x1c4c47687bf0afe) (w 0x94c3bf8145011a 0x21f4199408d9112 0x33423e40b1819e 0xdac3e1814d016b)) (q (w 0x12a4300831b15ba 0x1e5400182c48187 0x5043d486130186 0xaec33c827900d2) (w 0x16642ce83ed0566 0xee400e8a7f0b2e 0x82c05887130952 0x217405740b184a6))) (q (q (w 0x15fc21e80850bba 0x222404680b10f7e 0x12e2046c01b003e 0x60404640af8116) (w 0x2c6121816c811b 0x30e25283b916fd 0x38e2ff860107e9 0x110c3d282230319)) (q (w 0x250429684d10a9a 0x221c13f843914fe 0x18240eb81f303ea 0x38c2b283b9094a) (w 0x38e00f859f04a6 0x1fe03f83650efd 0x6c04680e30f7e 0x90c1c940e38f2a)))) (q (q (q (w 0xf6c2b2808105ae 0x126c240801f0f7e 0x3f41f0807e81fb 0x6c0c080e3007a) (w 0x38e0d8836c80ff 0x10f404580770619 0x14b40fa824e825b 0x29fc304843904fe)) (q (w 0xee42b284a90b3e 0x64c34d85908263 0x10f400b84d3034a 0x5360a784ab0afe) (w 0x21744eb82830ba9 0xc320abc193054e 0x11040d281b305ca 0x15fc21e8bdf02ae))) (q (q (w 0x4c43df814d0f8a 0x23403f87130f2a 0x5360c0801f0036 0x5ae0d282b70881) (w 0xa14045805b0825 0x1a6c186848b0506 0x15fc21e815702d6 0x23400d87c501fa)) (q (w 0x134a02dc14d00fe 0x15fc21e84ab02ae 0x16c0a781310f7e 0x1c4c046801b003e) (w 0x26c202dc18100fe 0x3040478069088a 0x1fe05282a1055e 0x187c0fb84d10395))))) (q (q (q (q (w 0x23653d88df0c4a 0x1e7c075c0eb12d1 0x204075879881fb 0x21405780fd0936) (w 0x4ac04685970b3a 0x21a042ca7b1546 0x21e16f80a500d2 0x1dec05e81410ef9)) (q (w 0x2160e18087010a 0xc0401280ab156d 0x1594057885d0606 0x21605280850ab2) (w 0x682013c0a5004d 0x2342cb80af0102 0x5b2046c03d0936 0xf6c04685590b82))) (q (q (w 0x94c0e1802b004e 0x4ac0a34085810a 0x2364b48a7b1546 0xaec29b85970039) (w 0x5040d98069026a 0x94c17882df0e22 0x2aec046870d0416 0x126c046c0ef0e1e)) (q (w 0x78c28a40ab841e 0x29ec3188aa3036e 0x1c3435584cf09a2 0x16d40a840af81de) (w 0x15fc21e8af50bba 0x13cc040853711aa 0x2bc10583490a46 0x2ac2ff849b05be)))) (q (q (q (w 0x2060c08085041e 0x64c15382f10f61 0x9c26a80e30f32 0x53c12980a5010e) (w 0x1e4240803d095a 0x10f40ca848a804f 0x2160dd84f0807b 0x9c26a84cd0809)) (q (w 0x6040a784ad014a 0x7c00d805b0102 0x125c005835a804f 0x38c129808d0366) (w 0x1c3c17881810e22 0xd6a005c0ef04a6 0x612043c497007a 0x14dc22a80c3099a))) (q (q (w 0xa3c14988cf011e 0x21c057820b0692 0x9c00582df0302 0x6c00f8081029e) (w 0x224045400b80b6 0x10f403b8115061a 0x20625b8112804f 0xf52010c5650041)) (q (w 0x19940eb8af70f0e 0xb842b8833309f6 0x8407787df019e 0x6040408357004e) (w 0xf6c0d080b0804f 0x21c0198024810f 0x8414984e10302 0x6c00f802706a2)))))) (q (q (q (q (q (w 0x604096402780b6 0x21e15f87ac8067 0x21c01e82f90465 0x840c0808501c6) (w 0x9c256814f003e 0x9ca013c00b0036 0x24c3c382a303c2 0x2bdc27b851107aa)) (q (w 0x199427d809d0d32 0x2a8c09583a307ee 0x1c3c55d82e10ae2 0xf607780210b3e) (w 0x90c0458af50619 0x13340b5808e810f 0x15640448139006a 0xa4c0c0843d010e))) (q (q (w 0x83c427803d0692 0x8429b859f0e1a 0x2c077801b096e 0x6e02d8027003e) (w 0x60421e885b09a5 0x6c0a784ab0b3e 0x2c01380210a6e 0xa22005c05b003e)) (q (w 0x12c090401b847e 0xd04016821f0c9e 0x3a406783550666 0x4f426480ac8043) (w 0x1a409380fb01b6 0xb4417782a8804f 0xa9c011810d08aa 0xebc1af80270326)))) (q (q (q (w 0x9d414c82f300d2 0xcd413d812f053a 0x9c1d7402381d2 0xa7413a829905e6) (w 0xb6074827b025e 0xd63a38709022e 0xe02011c39f0046 0xebc1af802d014e)) (q (w 0xa7413a82f300d2 0x16d400580e904f6 0x8c01a83350686 0xe52011c00b073e) (w 0xba41778137044a 0xd041aa810d08aa 0x3a414e827505e6 0x152406e402d84f6))) (q (q (w 0x9ec1cf8023005a 0x8944f540238016 0x115417482ef026e 0x53c014402d821a) (w 0xa7413a8455010a 0x25a201ac1bd04f6 0x20943c1403d83d2 0x8417d803508c2)) (q (w 0xa742cf833504f6 0xf600f800b007a 0x107c08084c1087d 0x2ba419e836704ae) (w 0x1c7401484971242 0xbec09b84df029e 0xc6c309810d08aa 0x9d4048803d0e22))))) (q (q (q (q (w 0x180413d812f053a 0x7c0f485670b3e 0xa6011800b01d2 0xd614e82fb0069) (w 0x1c240108b810e8d 0x2c13d801f0052 0x2052010c023066a 0x84005839f051a)) (q (w 0x8e14687488043 0x48c13d83250511 0x9d40df829d05e6 0x13e442e804c8053) (w 0x2054016810d08aa 0xbcc13d839f00d2 0x9d4014800b037e 0xa34005812f053a))) (q (q (w 0x28a2014c0210016 0x9f422a82e905de 0x89415b827b04ea 0x12ac3ab402d8016) (w 0x22c2ef848312b6 0x135c00b813710ba 0x1d240df84550636 0x4bc14682750e96)) (q (w 0xb400bc00b04f6 0x840058029047e 0x46446087988053 0x6a41ed83df0446) (w 0x159c2cf883d0596 0xa340a7827d03d2 0x4da016c29d05f6 0x20f422a808b05f6)))) (q (q (q (w 0xa7413a81bf005a 0x7c005859f04f6 0x1d5a014c0210052 0xb626f814f0c86) (w 0x2c14e82fb002d 0x2c0148023005a 0xd4c2fc40178042 0x5c063800b002e)) (q (w 0x2e005827504f6 0x5e07d8a25024d 0x86117838d1409 0x6aa011c0c50195) (w 0x1a40a040298562 0xac089402d8576 0xf6097877c8057 0xc9a025c15f0351))) (q (q (w 0x22c025404d8a82 0x16e13d80dc8097 0x174381810f0df1 0x22ac00f408586a2) (w 0x91c24440878016 0x126c23187330aaa 0x3c4087810b1542 0x2d4c02781490f8a)) (q (w 0x118406780a500a6 0x1e5459887c4809f 0x23616a808280a7 0x49c0b8806d05a5) (w 0x27607f82128127 0xa7a053c8170e9d 0x236c0068515074a 0x2ae2da84f8801b))))))) (q (q (q (q (q (q (w 0x9ac1a680f501c9 0x2b648d8add0f56 0xf94215853f0585 0x15941dc874b14fe) (w 0x10f422a87511072 0x16d426f8137089e 0x12a455d8981130a 0x47c1ac88150e12)) (q (w 0x3a411f82550796 0x2c2fd801f1756 0xc19940af810e 0x17ec05640038416) (w 0xa1c0bd8092815b 0x2c61ff82b301ce 0x165c00e80550f7d 0x133c05687a90162))) (q (q (w 0x1834444820b099a 0xcac254801f1576 0x2eac3a681c30a16 0x7605780870016) (w 0x9ac05684c31581 0x2c40c984308187 0x9e403780c30f52 0x18742cb82b30576)) (q (w 0x2224105850b003a 0x12a400f8abb0c1a 0x2eac3a681c30656 0xd2400580af010e) (w 0x2bc043874d0006 0x1df2001c00b1756 0xee441c8a7f015a 0x4fc09b878308aa)))) (q (q (q (w 0x26044c285b509be 0x2ec38683f31576 0x95400283af0e8e 0x7c5d58815047e) (w 0x3a404380030bf6 0x1d1a00ec00b0c1a 0xc00e8005046a 0x24a00ec0e9010e)) (q (w 0x29d444d406f863a 0xe143bf850b06ba 0x1ea42bf88cd0082 0x354476809b0f7e) (w 0x65c052817b0656 0x21c00f88890276 0x2eac00e877f0e9a 0x8aa001c00b0006))) (q (q (w 0x11b200ec7ab1476 0x1062b3883b08ee 0x26e38882630f59 0x119453f852711f1) (w 0x205404d8ae90b26 0x11541ad84830a1a 0xe042ed844f087a 0x8fc12a89810b6a)) (q (w 0x133442e861d14d2 0x94c2fd8bab0002 0xc5c780e9010e 0x26e005860d003e) (w 0xb0a056c3750ef9 0x1e0c25283b914fe 0x16d426f8137087a 0x10ac434834d04d6))))) (q (q (q (q (w 0x8fc12a80a3102a 0x159c5c78bab015a 0x2c306801f0006 0x21c074809b06ea) (w 0x160748087000a 0x26142da84df026d 0x95441c84551302 0x3a42fd8087047e)) (q (w 0x8e2002c0050016 0xd3406180f5044e 0x74404387ab0856 0x2aec5d587a90c2a) (w 0x12a400f80030ace 0x26e00580050656 0x2b629080cd1271 0x2be21e841d03a9))) (q (q (w 0x25c2328a410801 0x17ec11481fd1462 0x1854254801f0ace 0x4ac28a40b18016) (w 0x174c28b852b0162 0x165c2cc80af0a36 0xaf43d48615010e 0x65c05687bf02f6)) (q (w 0x12a42fd81d11576 0x7c001832b0ace 0x2c6002800b1756 0x1f6125855500f9) (w 0x290409980470581 0x14b42e98477106a 0x1934530807d0a36 0xaf405687bf0162)))) (q (q (q (w 0x18540e8819702f6 0x12a42fd87a91576 0x7c00185670656 0x2c5d5809b0f2a) (w 0x25c5164047800a 0x1f1411183cf0d4e 0x107434185cd0fca 0x2684000407d8bf6)) (q (w 0x2c00180470137 0x2604021850a808f 0xacc05781d7070a 0x65c05687bf050e) (w 0x11c17a81d11576 0x12a400f85670bf6 0x2c5d580030656 0x10e043817b000a))) (q (q (w 0xc0c182815b1085 0x21c0d980430602 0x1482021c005008e 0x2b62548049059a) (w 0x2b42cb852b01ed 0x159c25481d11576 0x2eac00f80030656 0x145a056c0050016)) (q (w 0x12a40e881b9016a 0x4a405640af8ace 0x2bc29583b9010e 0x1419584a91576) (w 0x7c00580031756 0x2c60738092815b 0x5a421382170575 0xb1c23d83870e66)))))) (q (q (q (q (q (w 0x2c41538193060a 0x1dfc05687950516 0x21c2cb852b1226 0x2aec0578043008e) (w 0x2eac002832b0952 0x2b600f800b0006 0x1043bf828b0161 0x10c056864d099a)) (q (w 0x7c0018087008e 0x10e0058bab000a 0x14a429585d30389 0x2364560404783de) (w 0x21c005842b069a 0x18c0398732815b 0xd2c199804f040a 0x94c5d580ad0f2a))) (q (q (w 0x166400580030c1a 0x1a40368005003e 0x21c0b8814b024e 0x13e02180a5019e) (w 0x118421e80a90285 0x282c3ca87bf0696 0x2940b8804f1292 0x1ea40fd8043019e)) (q (w 0x159c00580051756 0x2b2027c01f0006 0x2c1a6826b174e 0x1f1407987be80c7) (w 0x18c3ca806b00fa 0x10c0678599171e 0x14306804703f6 0x159c00585fb1756)))) (q (q (q (w 0x32034c01f0006 0x282c10e85d30cd2 0x64c4eb80690a36 0x11c02784cd054e) (w 0x2e3c02181230ace 0x166430685fb0006 0x2eac3d4877f003e 0x18a006c0050016)) (q (w 0x126c0298ae910d2 0x2e3c3d4800d092e 0x166430685fb0006 0x2eac3bf80cf003e) (w 0x3602180050016 0x6e428b80b908f9 0x159c0f785290a56 0xed410b8b6e808f))) (q (q (w 0x229439981690f7e 0x12f4163847b1416 0x2c4153819313ae 0x2e3c05280470516) (w 0x7c30685fb0006 0x3402180cf010e 0x140058bab0efe 0x11e06f800a801b)) (q (w 0x11c28d821d0041 0x126c3df87c500a6 0x33c0068497094a 0x10c5d585670efe) (w 0x7c00585fb0006 0xc5c2db400d800a 0x340f686af108e 0x7c0018b8f0b32))))) (q (q (q (q (w 0x9ca006c00b0c1a 0xd34560858d0132 0xd141a5879515d2 0x86005860d03ae) (w 0x25c00e888f046d 0x1a6434883970502 0x2fc1fb83991476 0x11dc237851d0886)) (q (w 0x14d42978677077e 0x2e3c043802103f6 0x1dfc2678a610c1a 0x17ec2b3864d0082) (w 0x58a00ec01f0016 0x1ea2010c0b102b6 0x5c40a58021003a 0x1334020877f019e))) (q (q (w 0x2eac043800d0c9a 0x294002801f0006 0x20e2001c00b0086 0x1141f44005835a) (w 0x3629280028017 0xa00ec5f70005 0xf0c001401f8afa 0x1062bd80028043)) (q (w 0xa021c2e70005 0x16ac00140458a72 0x13e1e28002808f 0xa029c5790005) (w 0x80c0014063842a 0x1ae2d2800280d3 0xa036c4150005 0xe74001407384da)))) (q (q (q (w 0x21e23f800280fb 0xa04bc4530005 0x3428c4099848a 0x2b614b80028153) (w 0xa01dc03b0005 0x3425840398072 0x2be0e98002801b 0xa058c25d0005)) (q (w 0x81c00140b582fa 0x2ee1b480028173 0xa05fc4e70005 0x86c00140c382fe) (w 0x31e07c8002818b 0xa065c0d90005 0x3c00140cd8a8a 0x33e11d8002801f))) (q (q (w 0x68a001c0d30005 0x293415d40d38a82 0x17843be40d980e6 0x8402240df8ef6) (w 0x22c01d82088043 0xa440bc40e39562 0xb7c1b7827081cb 0x10c02e843d022a)) (q (w 0x44c0778bcf0186 0x152073c54d0efe 0xdec28583130336 0x56425f806e80ab) (w 0x2eac0a28055014a 0x56405b405581ce 0x39c5d580550f52 0x1be025805581ca)))))))) (q (q (q (q (q (q (q (w 0x1c3405e807f0ef9 0x1dfc089877b01de 0x1fc071850a80ff 0xce02a806f0066) (w 0x165c12a825b0591 0x1943be405591e6 0x66c05640658ef6 0xcc2a6806514ce)) (q (w 0xab405f405580aa 0x3040a98173149a 0xc4c0cd406f8276 0x44c5d5807f8f2a) (w 0x1560198055015a 0xe22056c2410efd 0x15405fc08b0302 0x177a019c54d0066))) (q (q (w 0x95421e823f0086 0x192060c41d00ab 0x1074019835f00e2 0xe415389ea80cb) (w 0x954050843d04ce 0x66a032c065083a 0x19603280c10a82 0xeb4038cbab06fd)) (q (w 0x19601980650183 0x20ba00dc2550035 0xec12a823f0086 0x2e1dd800a81c7) (w 0x37a071c60d01c5 0x39608380e3000a 0x224a071c10701c5 0x38a06bc3bb01ae)))) (q (q (q (w 0x492071c0e5096e 0x2e01d800b079e 0xc7c22c81830209 0x824111833b0672) (w 0x394240865281cb 0xc4431585b50016 0x18342b584a50076 0x1dec3c1874701de)) (q (w 0xcaa005c1070efe 0x3960cb80a5126a 0x19407180710015 0x12c05f400b8066) (w 0x10c0ba40338076 0x2fa025c08b0302 0x36c37d40658076 0x1c61458ba30706))) (q (q (w 0xa9c1d9802913d5 0x2f43be80710326 0x1dfc08980ad014a 0xa6005877b0066) (w 0xa425b804b00c9 0x10c06c400b8016 0x25c01c81a68053 0xec0c080bf087a)) (q (w 0x7400540338116 0x8940c984d48017 0x13c06280448073 0x11630680b48077) (w 0x1d2a025c09b0e8d 0x45c000870911ae 0x2d4025400186f6 0xdcc07485fb0c1a))))) (q (q (q (q (w 0x12c0bb80008097 0x600580e906e6 0x11600585fb0089 0x107402280030e99) (w 0x184249400386f6 0x30c0d2817b059e 0x90c057854d00de 0x3c416e8166808b)) (q (w 0x12407289230276 0x1143a683630ad6 0x21143d480030f7e 0x51419580d5096e) (w 0xdec00580010efe 0xe6c00540018066 0x21406740038002 0x11400180c0808b))) (q (q (w 0x74019800b0002 0x1d1c4a4877c8003 0x82001c0010ef6 0x2e061801f0602) (w 0xc242f2843306e1 0x56c20d801f1072 0x1a403184168043 0x1d1a010c1610042)) (q (w 0x43bd870d03b2 0x1d1c00f80548067 0x89401080de803f 0x1ac02384d713d6) (w 0x5e421e825510ba 0x8d43a3801f01d2 0x14c02a401f8e8e 0x7e00f84b70043)))) (q (q (q (w 0xcc1b9867b0ef9 0x7c010825301d2 0xce0f2804c803f 0x7401084b7003d) (w 0xe3c42e8694803f 0x28421e825500a6 0x171a010c60d08c2 0x28421e805300ee)) (q (w 0x9ec01c827b08c2 0x7c23080e90042 0xacc128826e803f 0x8600080430186) (w 0xa606180410051 0x5201cc01f05fa 0xe43a3401580fa 0x1784002877c808b))) (q (q (w 0x1408e877a800b 0x1d1c022825501d2 0xdcc05b874a800b 0x1407480390036) (w 0x1200dc00501a2 0xa002c01b096e 0x176a00dc35f0632 0x17f431585b50c5e)) (q (w 0x8fc02182550c1a 0x94c00d80398002 0xe4200dc255000a 0x14fc26f80ed089e) (w 0x18342fe862b0c5a 0x4266801f0f06 0x95400d8261133a 0x183400f87830e1a)))))) (q (q (q (q (q (w 0x6e00080050ac2 0x44fd80b70f25 0x94c1af82550632 0x2aa022c01b000a) (w 0x1434315804788aa 0x126021825506fa 0x234a01cc0390089 0x150430680e906e6)) (q (w 0x6c01c81e5064e 0x11c1a1401b800a 0xc3bd883906ee 0x94c12a80430146) (w 0x213440a40038002 0x41cf80490a82 0x430685fd0006 0x27b44d084d48007))) (q (q (w 0x18340de85fd095a 0x125201cc00104aa 0xe43c4884d0be2 0x7c3c1877b045e) (w 0xe612a89250002 0xc9c12a89250a81 0x14001803903ca 0x11540e740038036)) (q (w 0x53c03c827513d6 0x2f1c3c4400584f6 0xa343bd803d000a 0x1c34020830b019a) (w 0x16001827b0e8e 0x3c2ee885d00cd 0xc2c13d827508aa 0xc02080e9001f)))) (q (q (q (w 0x1c2428187488037 0xc14680050036 0x6e1b68788800b 0x1c343bd84a1021a) (w 0x16a01cc0010f06 0x9ec1af80390066 0x7c001800504a6 0x3a002c003051a)) (q (w 0xcea007c1bd0082 0xf4424f84e302aa 0xce000855f0bfa 0xcc3c484ad0069) (w 0x1e0c0078747045e 0xe6000877b003e 0x9d414c8117004d 0x9ec1cf80dd025e))) (q (q (w 0x44401b4027837a 0x2744d44037895a 0x7c40ef823107a2 0x2444b481090eae) (w 0x4bc13a8497095a 0x17f44de8751006a 0xe40078027003e 0x3c01380d30002)) (q (w 0xa3400280030072 0x82001c01d0006 0x1d2002c04105be 0xd7425b800513f6) (w 0xc00080ad0a16 0xacc143817a800b 0x10c06182df0276 0x4ec1168336801f))))) (q (q (q (q (w 0x24e456d80e5080e 0xc00084b701aa 0xe140bd813a803f 0x594255811b084e) (w 0xd8c0028189003e 0x1ea400780750ac2 0x12dc06a84a9108a 0xc1bd80ad0656)) (q (w 0x27c00b40058002 0xec1fc805f0fee 0x5e021843d00a6 0x24e41e88095003d) (w 0x224c1da801702ca 0x1584002815d0112 0x21143d4800f00ea 0x2b406a8145096e))) (q (q (w 0x4195837b0952 0x109a002c01d0006 0x10f405d81e7056e 0x3e0c0804300a6) (w 0x35441888d71329 0xc00287130efe 0xa0c19f4017803a 0xa9c1418394803f)) (q (w 0x3c02985d50326 0x140c08043087a 0x9e16f80288043 0x1c441a181c70a11) (w 0x183c30f85b9001a 0x9c38480590b6e 0x1aac26784d10c62 0x12dc002802106b6)))) (q (q (q (w 0x400b80ef015a 0x48c002c01d0006 0x1dfc0158746802f 0x2a2010c003000a) (w 0x9e000879f07a2 0xa6000822f0065 0x14401781cd04e1 0xae00280010186)) (q (w 0xf24041805d0195 0x4002840f0836 0xad4208808c805f 0xce0008a4d0792) (w 0xbc019800b0029 0x1ec04c85d90302 0xb7c043802b0762 0x2e02180410186))) (q (q (w 0x1dfc3a689fb0f29 0xae00180158002 0x25243d480a50125 0xc0a2874d0f2a) (w 0x2c5d58001000a 0x1d3c0cc86fa805f 0xea019c0030e66 0xe0a01ac04300a6)) (q (w 0x129405286ab099a 0xd43a387510073 0xa400d403b800a 0x6e08681810f06) (w 0x1e62014c00113f6 0xec014877b0072 0x2c0178033006a 0x2eac015402f800a))))))) (q (q (q (q (q (w 0x10f402985d48067 0xbc4145874a8073 0xa2015c02b0e92 0x604021810d0072) (w 0x229c58f88448053 0x72405383150c26 0xcc01580290ef6 0x17f4005802f0012)) (q (w 0x13fc1d840098002 0xb7c04383510162 0xe0a005c0050082 0x2602015c005014a) (w 0x267447984cf001a 0x26a2006c0010bfa 0x1f1452283d10206 0x9a43d48037108a))) (q (q (w 0x9401f87bf0046 0x138400681810642 0xac39981c1018e 0xcd42fe81450efe) (w 0xc00080170012 0x16e434e4017800a 0x134441a88850396 0x1aac3188059005a)) (q (w 0x14c1478191084e 0x103420b804300e6 0x2c36383b10832 0x1334011402594f6) (w 0x20cc193888511ba 0x1bec5d5802503ae 0x8e00280170012 0x10c01683070281)))) (q (q (q (w 0x142568030804b 0xb630980a88057 0x42fe877d0256 0x1e241e881c7005f) (w 0xfc015825f0f06 0x1d2a018c0050002 0x1aac0e384cf005a 0x1d443ab84a507a2)) (q (w 0xfc015825f0bfa 0x2a32016c0050002 0x1f7c3d68463062a 0x1eca019c0010bfa) (w 0xde30f85b9031e 0x20d426883990396 0x129402c86ab0caa 0x4ac0e480250066))) (q (q (w 0xb401cc00114f6 0xfc5d5802b0062 0x8c00c80c5006a 0x400b80090016) (w 0x3c1e887828033 0x188401584cd0f12 0x1df40178613079e 0x2eac3a385610516)) (q (w 0x5bc05d400f8002 0x8e00281810086 0xac017c8770071 0x3c011803f005a) (w 0x5c00c80b91756 0x2600080090016 0x8200bc00302b2 0x5c00cc4b7131e))))) (q (q (q (q (w 0x2c418e40098012 0x23dc12882b2802f 0x402180c305be 0xa540044021800a) (w 0xe6001877f0f2a 0x1401c80170011 0x3401240178006 0x21143d4832d03ae)) (q (w 0x1d343ce80030192 0x24064877f002e 0x10401040178006 0x1d1c5d580288043) (w 0x2401080170ef6 0xc5407080a68043 0x1406488310652 0xc04080090042))) (q (q (w 0xd45d580308043 0x2c00b800f0df6 0xbc3a5400f8042 0xc5419681d7004a) (w 0xac5d5800b0652 0x3c5d58023007e 0x8400b80090192 0x2600b80190002)) (q (w 0x1b409d80571129 0x2e002835105be 0x1416f80a50275 0xbdc009808e801f) (w 0x1fc007401388aa 0x2a007c0030efe 0x24007810b096e 0x5400180050efe)))) (q (q (q (w 0x4c26b400b8006 0x29418e801f0526 0x60401187bf04d2 0xc0028011001a) (w 0x1dfc00584b70002 0x2e0018009028a 0x36043807b0131 0x3e3bd801b0e8d)) (q (w 0x1242008c1990e91 0xcc2002c005095a 0x35c02c86ab0c1e 0x1e643cf84a5004e) (w 0x17f409580110052 0x604006800f0b02 0x8c01f8005000e 0x4004800b1756))) (q (q (w 0x16da001c0030102 0x134441a81cb006e 0x129402c86ab0c62 0x72401681c70066) (w 0x1c0c0800d0166 0x4011803f0056 0x245d580230062 0x2c00c80030016)) (w 0x3a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h28 h30 h33 h42 h48 h56 h58 h60 h62 h64 h94 h95 h106 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4142,(R u1 Z15 1),(R u1 Z15 1)⟩,Z892,(R u37 Z1873 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z1046 u5 5),Z2170,Z3471⟩,⟨Z512,(R u120 Z1221 120),Z2462,Z3928⟩,⟨(R u7 Z716 7),(R u95 Z1588 95),(R Z2697 u124 124),Z4021⟩⟩,⟨⟨(R u1 Z45 1),Z914,(R u37 Z1911 37),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u71 Z362 71),(R (R Z1098 u30 30) u150 150),Z2232,Z3613⟩,⟨Z545,(R u57 Z1253 57),(R u57 Z2499 57),Z3954⟩,⟨Z785,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R u62 Z2773 62),(R Z4043 u48 48)⟩⟩,⟨⟨Z141,Z950,(R u37 (R u7 Z1971 7) 37),(R u120 Z3310 120)⟩,⟨(R u65 Z415 65),(R u7 Z1135 7),(R u37 Z2285 37),Z3752⟩,⟨Z594,(R (R (R Z1366 u28 28) u31 31) u155 155),(R Z2615 u179 179),(R Z3975 u14 14)⟩,⟨Z811,(R Z1735 u33 33),(R Z2830 u56 56),Z4068⟩⟩,⟨⟨Z189,(R (R Z995 u28 28) u148 148),(R u120 Z2057 120),Z3385⟩,⟨Z477,Z1184,Z2394,Z3866⟩,⟨Z644,(R Z1445 u124 124),(R u60 Z2656 60),Z3999⟩,⟨Z871,Z1818,(R u57 Z2919 57),(R Z4107 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4152 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,Z899,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z3014 57)⟩,⟨(R u71 Z327 71),Z1053,(R Z2194 u171 171),Z3491⟩,⟨Z520,Z1225,Z2473,Z3940⟩,⟨(R u71 Z740 71),(R u95 Z1592 95),(R u37 Z2710 37),Z4026⟩⟩,⟨⟨(R u65 Z65 65),Z921,(R u101 Z1933 101),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z367 71),Z1108,(R u60 (R u42 Z2239 42) 60),Z3644⟩,⟨Z551,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2548,(R Z3961 u14 14)⟩,⟨Z791,(R u95 Z1638 95),Z2786,Z4050⟩⟩,⟨⟨Z161,Z958,(R u101 (R u71 Z1997 71) 101),Z3319⟩,⟨Z440,(R u7 Z1148 7),(R u101 Z2317 101),Z3756⟩,⟨Z598,Z1422,Z2639,Z3982⟩,⟨(R u1 Z823 1),(R Z1760 u106 106),(R u120 Z2839 120),Z4073⟩⟩,⟨⟨Z287,Z1004,(R u57 Z2076 57),Z3412⟩,⟨(R Z488 u106 106),Z1196,Z2409,Z3900⟩,⟨Z687,(R (R (R Z1471 u30 30) u31 31) u157 157),Z2663,Z4004⟩,⟨Z877,(R Z1842 u164 164),(R u57 Z2923 57),Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z904,(R u101 Z1892 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z334,Z1067,(R (R Z2220 u105 105) u123 123),Z3505⟩,⟨Z526,Z1229,Z2483,Z3944⟩,⟨(R u95 (R u71 Z748 71) 95),(R u95 Z1598 95),(R u101 Z2729 101),Z4033⟩⟩,⟨⟨(R u65 Z69 65),Z935,(R u101 Z1937 101),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z386,(R Z1123 u94 94),Z2258,Z3663⟩,⟨(R (R Z571 u28 28) u140 140),(R u122 Z1334 122),(R (R Z2565 u58 58) u178 178),(R Z3965 u14 14)⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),Z2798,Z4055⟩⟩,⟨⟨Z181,Z969,(R (R Z2035 u48 48) u56 56),Z3324⟩,⟨Z454,(R u71 Z1167 71),(R u62 (R u42 Z2346 42) 62),Z3816⟩,⟨Z626,Z1428,(R (R Z2644 u113 113) u123 123),Z3987⟩,⟨(R u65 Z843 65),Z1773,Z2858,Z4088⟩⟩,⟨⟨(R Z295 u69 69),Z1019,(R u42 Z2124 42),Z3427⟩,⟨Z493,Z1209,Z2415,Z3908⟩,⟨(R Z701 u94 94),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2677,Z4009⟩,⟨Z881,Z1852,(R u57 Z2927 57),Z4120⟩⟩⟩,⟨⟨⟨Z35,Z908,(R u101 Z1899 101),(R u57 Z3124 57)⟩,⟨(R u7 Z341 7),Z1080,(R u42 Z2225 42),Z3524⟩,⟨Z535,(R u57 Z1245 57),Z2487,Z3949⟩,⟨Z764,(R u95 Z1603 95),(R u62 Z2758 62),Z4038⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z944,(R u101 Z1941 101),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u1 Z395 1),(R Z1127 u94 94),(R (R Z2275 u106 106) u124 124),Z3670⟩,⟨Z586,(R (R (R Z1362 u28 28) u31 31) u155 155),(R Z2590 u113 113),(R Z3970 u14 14)⟩,⟨Z801,(R u42 Z1726 42),Z2819,Z4060⟩⟩,⟨⟨Z185,Z976,(R u120 Z2053 120),Z3352⟩,⟨(R Z461 u14 14),(R u71 Z1174 71),(R (R Z2378 u106 106) u126 126),Z3823⟩,⟨Z632,Z1437,(R u60 Z2649 60),(R Z3992 u48 48)⟩,⟨Z865,Z1799,(R u120 Z2908 120),Z4102⟩⟩,⟨⟨(R u7 Z306 7),Z1023,(R (R (R u42 Z2138 42) u58 58) u170 170),Z3446⟩,⟨Z499,(R u120 Z1215 120),Z2424,Z3919⟩,⟨Z705,(R u95 Z1583 95),(R u120 Z2685 120),Z4016⟩,⟨Z885,Z1867,(R (R (R u122 (R Z2998 u106 106) 122) u124 124) u126 126),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4146,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z894,(R u37 Z1875 37),(R u57 Z3011 57)⟩,⟨(R u71 Z319 71),(R Z1049 u5 5),Z2188,Z3472⟩,⟨(R Z514 u3 3),Z1222,Z2463,Z3930⟩,⟨(R u7 Z723 7),(R u95 Z1589 95),Z2700,Z4022⟩⟩,⟨⟨(R u65 Z62 65),Z917,(R u37 Z1913 37),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R u71 Z364 71),(R (R Z1100 u30 30) u150 150),(R u60 Z2233 60),Z3632⟩,⟨Z546,(R u57 Z1254 57),(R u57 Z2503 57),Z3955⟩,⟨Z787,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z2776 u56 56),Z4044⟩⟩,⟨⟨Z155,Z952,(R u37 (R u7 Z1973 7) 37),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u65 Z418 65),(R u7 Z1139 7),(R u37 Z2291 37),Z3753⟩,⟨Z595,(R u95 Z1384 95),(R Z2616 u179 179),(R Z3979 u14 14)⟩,⟨(R u1 Z814 1),Z1750,(R u120 Z2833 120),Z4069⟩⟩,⟨⟨Z190,(R (R Z996 u28 28) u148 148),(R u57 (R u42 Z2067 42) 57),Z3386⟩,⟨Z478,Z1187,Z2401,Z3868⟩,⟨(R Z647 u69 69),(R Z1446 u124 124),Z2657,Z4000⟩,⟨Z873,Z1822,(R u57 Z2920 57),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4153,(R u65 Z23 65),(R u65 Z23 65)⟩,Z901,(R u101 Z1889 101),(R u57 Z3015 57)⟩,⟨(R u71 Z328 71),Z1054,(R (R Z2217 u105 105) u123 123),Z3495⟩,⟨Z522,(R u120 Z1226 120),Z2475,Z3941⟩,⟨(R u71 Z742 71),(R u95 Z1594 95),(R u37 Z2712 37),(R Z4027 u48 48)⟩⟩,⟨⟨(R u65 Z66 65),Z922,(R u101 Z1934 101),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨(R u71 Z368 71),Z1114,(R u60 Z2243 60),Z3645⟩,⟨Z557,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2560,(R Z3962 u14 14)⟩,⟨Z794,(R u95 Z1639 95),(R u120 Z2791 120),Z4052⟩⟩,⟨⟨(R Z162 u3 3),Z961,(R u101 (R u71 Z1999 71) 101),Z3320⟩,⟨Z443,(R u71 Z1161 71),(R (R Z2325 u105 105) u125 125),Z3757⟩,⟨Z599,Z1423,(R (R Z2641 u113 113) u123 123),Z3983⟩,⟨(R u1 Z828 1),(R Z1762 u106 106),(R u120 Z2841 120),Z4074⟩⟩,⟨⟨Z289,Z1008,(R u57 Z2080 57),Z3417⟩,⟨(R Z489 u106 106),Z1199,Z2411,Z3902⟩,⟨Z696,(R (R Z1472 u30 30) u157 157),(R u60 Z2667 60),Z4005⟩,⟨Z878,(R Z1843 u164 164),(R u57 Z2924 57),Z4117⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z905,(R u101 Z1895 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u7 Z336 7),(R Z1072 u69 69),(R Z2221 u123 123),Z3506⟩,⟨Z529,(R u57 Z1239 57),Z2484,Z3945⟩,⟨(R u71 Z749 71),(R u95 Z1600 95),(R u101 Z2742 101),Z4034⟩⟩,⟨⟨(R u65 Z70 65),(R Z938 u3 3),(R u101 Z1938 101),(R u95 Z3246 95)⟩,⟨Z387,(R Z1124 u94 94),Z2267,Z3665⟩,⟨(R (R Z572 u28 28) u140 140),(R (R Z1335 u89 89) u94 94),(R (R Z2566 u58 58) u178 178),(R Z3967 u14 14)⟩,⟨Z798,(R u101 (R u65 Z1698 65) 101),(R Z2804 u126 126),Z4057⟩⟩,⟨⟨Z182,Z970,(R u120 Z2049 120),Z3325⟩,⟨(R u42 Z455 42),(R u95 (R u71 Z1169 71) 95),Z2359,Z3820⟩,⟨Z628,Z1431,(R Z2645 u123 123),Z3988⟩,⟨(R u65 Z849 65),(R (R Z1787 u3 3) u33 33),(R u120 Z2899 120),(R Z4090 u48 48)⟩⟩,⟨⟨(R Z296 u69 69),Z1020,(R u42 Z2126 42),Z3430⟩,⟨Z494,Z1210,Z2418,Z3910⟩,⟨(R Z702 u94 94),(R u95 Z1580 95),(R u120 Z2679 120),(R Z4010 u48 48)⟩,⟨Z882,Z1855,(R u57 Z2928 57),Z4121⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z909,(R u101 Z1901 101),(R u62 Z3166 62)⟩,⟨(R u7 Z342 7),Z1083,(R u60 (R u42 Z2226 42) 60),Z3525⟩,⟨Z538,(R u57 Z1248 57),(R u57 Z2490 57),Z3950⟩,⟨Z775,(R u95 Z1604 95),(R u62 Z2762 62),Z4039⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z945,Z1957,(R u120 Z3298 120)⟩,⟨(R u1 Z396 1),(R Z1128 u94 94),Z2276,Z3689⟩,⟨Z587,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2594,(R Z3972 u14 14)⟩,⟨Z802,(R u42 Z1727 42),Z2821,Z4064⟩⟩,⟨⟨Z186,Z983,(R u120 Z2054 120),Z3380⟩,⟨Z467,(R u95 (R u71 Z1175 71) 95),(R (R Z2380 u106 106) u126 126),Z3824⟩,⟨Z635,(R Z1442 u124 124),Z2650,Z3993⟩,⟨Z866,Z1813,(R u120 Z2909 120),Z4103⟩⟩,⟨⟨(R u7 Z314 7),Z1028,(R (R (R u42 Z2140 42) u58 58) u170 170),Z3449⟩,⟨Z503,(R u120 Z1217 120),Z2427,Z3920⟩,⟨(R u7 Z707 7),(R u95 Z1584 95),(R u120 Z2686 120),Z4017⟩,⟨Z887,Z1868,(R u60 (R u57 Z3000 57) 60),Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4147 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,Z895,(R u37 Z1879 37),(R u57 Z3012 57)⟩,⟨(R u71 Z320 71),Z1050,(R Z2191 u171 171),Z3475⟩,⟨(R Z515 u3 3),(R u120 Z1223 120),Z2466,Z3938⟩,⟨(R u71 Z736 71),(R u95 Z1590 95),(R u37 Z2703 37),Z4023⟩⟩,⟨⟨(R u65 Z63 65),Z918,(R u37 Z1915 37),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u71 Z365 71),Z1103,(R u60 (R u42 Z2237 42) 60),Z3635⟩,⟨Z547,Z1288,Z2541,Z3959⟩,⟨Z788,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 Z2780 120),Z4045⟩⟩,⟨⟨Z157,Z954,(R u37 (R u7 Z1974 7) 37),Z3317⟩,⟨(R u65 Z424 65),(R u7 Z1141 7),(R u101 Z2304 101),Z3754⟩,⟨Z596,(R (R Z1391 u89 89) u123 123),(R Z2618 u179 179),Z3980⟩,⟨(R u1 Z817 1),Z1754,(R u120 Z2834 120),Z4071⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z997,(R u57 (R u42 Z2070 42) 57),Z3388⟩,⟨Z480,Z1193,(R Z2404 u48 48),Z3896⟩,⟨(R Z651 u69 69),(R (R (R Z1469 u30 30) u31 31) u157 157),(R u60 Z2661 60),Z4001⟩,⟨Z875,(R Z1839 u164 164),(R u57 Z2921 57),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4157,(R u65 Z25 65),(R u65 Z25 65)⟩,Z902,(R u101 Z1890 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u71 Z330 71),Z1056,(R Z2218 u105 105),Z3500⟩,⟨Z523,(R u120 Z1227 120),Z2476,Z3942⟩,⟨(R u95 (R u71 Z745 71) 95),(R u95 Z1595 95),(R u37 Z2716 37),Z4028⟩⟩,⟨⟨(R u65 Z67 65),Z924,(R u101 Z1935 101),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨(R u71 Z369 71),Z1118,Z2254,Z3651⟩,⟨(R (R Z569 u28 28) u140 140),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z2562 u58 58) u178 178),(R Z3963 u14 14)⟩,⟨Z795,(R u95 Z1642 95),(R u120 Z2792 120),Z4053⟩⟩,⟨⟨Z178,Z964,(R u101 (R u71 Z2000 71) 101),Z3321⟩,⟨(R u42 Z444 42),(R u95 (R u71 Z1163 71) 95),Z2329,Z3810⟩,⟨(R (R Z621 u5 5) u14 14),Z1425,(R (R Z2642 u113 113) u123 123),Z3984⟩,⟨(R u1 Z830 1),(R Z1763 u106 106),Z2843,Z4078⟩⟩,⟨⟨Z290,Z1017,(R u42 Z2121 42),Z3424⟩,⟨(R Z490 u106 106),(R Z1205 u56 56),Z2412,Z3904⟩,⟨(R Z699 u94 94),(R (R Z1473 u31 31) u157 157),(R u120 Z2674 120),Z4006⟩,⟨Z879,(R Z1844 u164 164),(R u57 Z2925 57),(R Z4118 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z906,(R u101 Z1896 101),(R u57 Z3118 57)⟩,⟨(R u7 Z339 7),(R Z1075 u69 69),(R (R Z2222 u105 105) u123 123),Z3519⟩,⟨Z531,(R u57 Z1242 57),Z2485,Z3947⟩,⟨(R u95 (R u71 Z751 71) 95),(R u95 Z1601 95),(R (R Z2748 u113 113) u125 125),Z4035⟩⟩,⟨⟨(R u65 Z71 65),(R Z940 u3 3),(R u101 Z1939 101),(R u95 Z3247 95)⟩,⟨(R u1 Z389 1),Z1125,(R (R Z2270 u106 106) u124 124),Z3666⟩,⟨Z576,Z1341,(R (R Z2567 u58 58) u178 178),(R Z3968 u14 14)⟩,⟨Z799,Z1712,Z2806,(R Z4058 u48 48)⟩⟩,⟨⟨Z183,Z971,(R u120 Z2051 120),Z3327⟩,⟨(R u42 Z456 42),(R u71 Z1171 71),Z2370,Z3821⟩,⟨Z629,Z1432,(R (R Z2646 u113 113) u123 123),Z3989⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z1788 u3 3) u33 33),(R u120 Z2906 120),Z4092⟩⟩,⟨⟨(R Z298 u69 69),Z1021,(R u42 Z2130 42),Z3443⟩,⟨Z496,(R u120 Z1212 120),Z2420,Z3914⟩,⟨(R Z703 u94 94),(R u95 Z1581 95),(R u120 Z2680 120),Z4011⟩,⟨Z883,Z1865,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4122⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z910,(R u101 (R Z1904 u69 69) 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u7 Z343 7),Z1089,(R u42 Z2227 42),Z3545⟩,⟨Z540,(R u57 Z1250 57),(R u57 Z2493 57),Z3952⟩,⟨(R (R Z780 u14 14) u48 48),(R u95 Z1605 95),(R u62 Z2770 62),Z4040⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z947,Z1958,(R u120 Z3299 120)⟩,⟨(R u1 Z398 1),Z1129,(R u37 Z2278 37),Z3690⟩,⟨Z588,(R (R (R Z1364 u28 28) u31 31) u155 155),Z2607,(R (R Z3973 u14 14) u48 48)⟩,⟨Z803,(R u42 Z1729 42),Z2824,Z4066⟩⟩,⟨⟨Z187,(R (R Z992 u28 28) u148 148),Z2055,Z3382⟩,⟨Z469,Z1182,(R (R Z2381 u106 106) u126 126),Z3825⟩,⟨Z637,(R Z1443 u124 124),Z2651,Z3994⟩,⟨Z868,Z1814,(R u120 Z2910 120),Z4104⟩⟩,⟨⟨(R u7 Z315 7),Z1034,(R (R (R u42 Z2141 42) u58 58) u170 170),Z3469⟩,⟨Z505,Z1219,Z2432,Z3924⟩,⟨(R u7 Z710 7),(R u95 Z1585 95),Z2689,Z4018⟩,⟨Z889,Z1869,(R u60 (R u57 Z3001 57) 60),(R Z4140 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4148 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,Z897,(R u37 Z1880 37),(R u57 Z3013 57)⟩,⟨(R u71 Z321 71),Z1051,(R Z2193 u171 171),Z3488⟩,⟨(R Z519 u3 3),(R u120 Z1224 120),Z2472,(R Z3939 u14 14)⟩,⟨(R u95 (R u71 Z739 71) 95),(R u95 Z1591 95),(R u37 Z2706 37),Z4024⟩⟩,⟨⟨(R u65 Z64 65),Z919,(R u101 Z1932 101),Z3211⟩,⟨(R u71 Z366 71),Z1105,(R u42 Z2238 42),Z3641⟩,⟨Z548,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2547,(R Z3960 u14 14)⟩,⟨Z790,(R u95 Z1637 95),(R u120 Z2783 120),Z4049⟩⟩,⟨⟨Z158,Z956,(R u101 (R u71 Z1988 71) 101),Z3318⟩,⟨(R (R Z436 u89 89) u105 105),(R u7 Z1145 7),(R u101 Z2311 101),Z3755⟩,⟨Z597,Z1421,(R Z2619 u179 179),Z3981⟩,⟨(R u1 Z821 1),(R Z1759 u106 106),(R u120 Z2837 120),(R Z4072 u48 48)⟩⟩,⟨⟨Z285,Z1000,(R u57 (R u42 Z2074 42) 57),Z3390⟩,⟨Z483,Z1194,(R Z2406 u48 48),(R Z3898 u14 14)⟩,⟨Z683,(R (R (R Z1470 u30 30) u31 31) u157 157),(R u60 Z2662 60),Z4002⟩,⟨Z876,(R Z1840 u164 164),(R u57 Z2922 57),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4161,(R u65 Z26 65),(R u65 Z26 65)⟩,Z903,(R u101 Z1891 101),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1058,(R (R Z2219 u105 105) u123 123),Z3501⟩,⟨Z525,(R u120 Z1228 120),Z2482,Z3943⟩,⟨(R u71 Z746 71),(R u95 Z1597 95),(R u37 Z2719 37),Z4029⟩⟩,⟨⟨(R u65 Z68 65),Z926,(R u101 Z1936 101),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨(R u71 Z370 71),Z1121,Z2256,Z3661⟩,⟨(R (R Z570 u28 28) u140 140),(R u122 Z1330 122),(R (R Z2563 u58 58) u178 178),(R Z3964 u14 14)⟩,⟨Z796,(R Z1658 u94 94),(R u120 Z2795 120),Z4054⟩⟩,⟨⟨Z179,Z966,Z2011,Z3322⟩,⟨(R u42 Z450 42),(R u71 Z1165 71),(R u62 (R u42 Z2335 42) 62),Z3813⟩,⟨(R (R Z623 u5 5) u14 14),Z1426,(R Z2643 u113 113),Z3986⟩,⟨(R Z833 u145 145),Z1765,Z2845,Z4080⟩⟩,⟨⟨Z293,Z1018,(R u42 Z2122 42),Z3425⟩,⟨(R Z492 u106 106),(R Z1206 u56 56),Z2414,Z3906⟩,⟨Z700,(R u95 Z1487 95),Z2676,Z4007⟩,⟨Z880,Z1848,(R u57 Z2926 57),(R Z4119 u48 48)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z907,(R u101 Z1898 101),(R u57 Z3123 57)⟩,⟨(R u7 Z340 7),Z1076,Z2223,Z3522⟩,⟨Z532,(R u57 Z1244 57),Z2486,Z3948⟩,⟨Z758,(R u95 Z1602 95),Z2753,Z4037⟩⟩,⟨⟨Z87,(R Z943 u3 3),(R u101 Z1940 101),(R u95 Z3257 95)⟩,⟨(R u1 Z392 1),(R Z1126 u94 94),(R (R Z2273 u106 106) u124 124),Z3668⟩,⟨Z579,Z1355,Z2586,(R Z3969 u14 14)⟩,⟨Z800,(R u42 Z1723 42),Z2817,Z4059⟩⟩,⟨⟨Z184,Z973,Z2052,Z3328⟩,⟨(R u42 Z460 42),(R u95 (R u71 Z1172 71) 95),(R (R Z2376 u106 106) u126 126),Z3822⟩,⟨Z631,Z1434,Z2647,Z3991⟩,⟨Z864,(R (R Z1791 u3 3) u33 33),(R u120 Z2907 120),Z4094⟩⟩,⟨⟨(R u7 Z305 7),Z1022,(R u42 Z2135 42),Z3445⟩,⟨Z497,Z1213,Z2421,Z3916⟩,⟨(R Z704 u94 94),(R u95 Z1582 95),Z2683,Z4012⟩,⟨Z884,Z1866,(R u122 (R u121 Z2981 121) 122),Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z913,(R u37 Z1910 37),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u71 Z361 71),(R (R Z1097 u30 30) u150 150),(R u60 Z2231 60),Z3546⟩,⟨Z541,(R u57 Z1251 57),(R u57 Z2497 57),(R Z3953 u48 48)⟩,⟨(R (R Z782 u14 14) u48 48),Z1606,(R u62 Z2771 62),Z4042⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z948,(R u37 (R u7 Z1962 7) 37),Z3300⟩,⟨(R Z410 u137 137),(R u7 Z1132 7),(R u37 Z2281 37),Z3691⟩,⟨Z593,(R (R Z1365 u28 28) u155 155),Z2613,(R Z3974 u14 14)⟩,⟨Z804,(R u42 Z1732 42),(R Z2829 u56 56),Z4067⟩⟩,⟨⟨Z188,(R (R Z994 u28 28) u148 148),(R u120 Z2056 120),Z3384⟩,⟨Z472,Z1183,Z2382,Z3854⟩,⟨Z638,(R Z1444 u124 124),(R u60 Z2655 60),Z3998⟩,⟨Z869,Z1817,(R u120 Z2911 120),Z4106⟩⟩,⟨⟨(R u7 Z316 7),Z1041,(R (R (R u42 Z2143 42) u58 58) u170 170),Z3470⟩,⟨Z509,Z1220,Z2434,(R Z3926 u48 48)⟩,⟨(R u7 Z714 7),(R u95 Z1586 95),(R u120 Z2692 120),Z4019⟩,⟨Z891,Z1870,(R u60 (R u57 Z3002 57) 60),Z4141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
