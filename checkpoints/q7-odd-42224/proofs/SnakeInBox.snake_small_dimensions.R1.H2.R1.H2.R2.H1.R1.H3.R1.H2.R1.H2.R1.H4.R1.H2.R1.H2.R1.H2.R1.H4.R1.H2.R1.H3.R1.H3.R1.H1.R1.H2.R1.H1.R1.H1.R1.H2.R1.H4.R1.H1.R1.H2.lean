import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2425682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369446043676) (lf 57349) (lf 57349)) (lf 55528088969251) (lf 5436416017) (lf 128108608659625)) (node (node (lf 7379382255801213173892) (lf 125357748158536) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1925293) (lf 48934106603545) (lf 1007735)) (node (lf 1946329107) (lf 1515673) (lf 123709890977949) (lf 141304291885280)) (node (lf 1794207) (lf 44535120437257) (lf 1859683) (lf 3195229))) (node (node (node (lf 1409359877) (lf 13087604776) (lf 1409359877) (lf 1409359877)) (lf 95119098552453) (lf 14430150867) (lf 1941613)) (node (node (lf 918828891648401540) (lf 17046683727) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218125) (lf 5973286937) (lf 1040503)) (node (lf 86321931657349) (lf 17181311136) (lf 9298167940976811344028) (lf 3211535)) (node (lf 990879889489035404) (lf 745549) (lf 486445941139456068) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 116559775957036) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15503581351) (lf 121510599237843) (lf 110016824868412175078228012)) (node (node (lf 1695903) (lf 139653010145376) (lf 1695903) (lf 1695903)) (lf 3288719405) (lf 1794139) (lf 8523833435)) (node (lf 118207768879251) (lf 46734143692805) (lf 123710025195735) (lf 3309863)) (node (lf 53328528793629) (lf 1679437) (lf 4353900032388126785574) (lf 1695751))) (node (node (node (lf 40133852274697) (lf 14362894422) (lf 40133852274697) (lf 40133852274697)) (lf 128104984289447) (lf 4353854988144777773126) (lf 8523735087)) (node (lf 11879456905) (lf 417811) (lf 68725718605853) (lf 69827243663455)) (node (lf 88520954929289) (lf 125908377182341) (lf 436900847076180048) (lf 3211591)) (node (lf 15100813469) (lf 8707854109071898083468) (lf 7047274569) (lf 17046757502)))) (node (node (node (node (lf 1106053) (lf 109961632350236) (lf 1106053) (lf 1106053)) (lf 24741763391493) (lf 114912724066449) (lf 128108541542568)) (node (node (lf 1155085) (lf 14227767375) (lf 1155085) (lf 1155085)) (lf 1417261) (lf 5973401673) (lf 1007715)) (node (lf 1946361877) (lf 8389107757) (lf 123709890928845) (lf 3227907)) (node (lf 33537319477269) (lf 3837319128084159971336) (lf 7181492323) (lf 3244383))) (node (node (node (lf 4630683653) (lf 116559507521576) (lf 4630683653) (lf 4630683653)) (lf 774711505958748292) (lf 14430134419) (lf 68726792478821)) (node (node (lf 253959) (lf 125358553464916) (lf 253959) (lf 253959)) (lf 4228259887) (lf 123709622509769) (lf 8523800663)) (node (lf 702645114753925252) (lf 565315) (lf 1826911) (lf 3178773)) (node (lf 6375612447) (lf 745539) (lf 130307766132933) (lf 10470088732))) (node (node (node (lf 319495) (lf 126455380754476) (lf 319495) (lf 319495)) (lf 22542605918217) (lf 121510330785941) (lf 139104127590605)) (node (node (lf 1140957193) (lf 138553901154406) (lf 1140957193) (lf 1140957193)) (lf 3288702993) (lf 14967087323) (lf 68726792364093)) (node (lf 10671546515) (lf 97926090784102505085681668) (lf 140202833862815) (lf 3309885)) (node (lf 53328528777233) (lf 5436448781) (lf 9076870068535266394310) (lf 14228185172))) (node (node (node (lf 79791760533807327459983364) (lf 15302418532) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128105521160357) (lf 119311441748167) (lf 140203773485287)) (node (lf 7674638256168252833928) (lf 4026941476) (lf 68725987057741) (lf 572024230805094494)) (node (lf 7969714099905612644488) (lf 1630279) (lf 123710025212113) (lf 3162443)) (node (lf 15100813457) (lf 778319) (lf 57731273269289) (lf 10201096216)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 55528088969221) (lf 1008921229322190992) (lf 7315742819)) (node (node (lf 9887797121270329483268) (lf 15033172047) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 59927477723173) (lf 6510288981) (lf 811059)) (node (lf 5704458261) (lf 174826577051678) (lf 123709890863261) (lf 3326211)) (node (lf 414348759850450956) (lf 8560262142083443769540) (lf 15772459235) (lf 3228003))) (node (node (node (lf 11074084997) (lf 126455112319016) (lf 11074084997) (lf 11074084997)) (lf 56627600613411) (lf 51132995625029) (lf 7315693645)) (node (node (lf 9961593105864873607174) (lf 123159664394326) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449600047) (lf 123709622493337) (lf 2089207)) (node (lf 954848893111279748) (lf 1614019) (lf 69825498701911) (lf 3178785)) (node (lf 1319071) (lf 1794253) (lf 8707908163813707907236) (lf 11543830572))) (node (node (node (lf 1368199) (lf 13423370312) (lf 1368199) (lf 1368199)) (lf 3837138962656239321096) (lf 990910679573217476) (lf 1135037413930598604)) (node (lf 5435957257) (lf 11879702701) (lf 1827035) (lf 68726725247036)) (node (lf 1253401) (lf 125907840344261) (lf 8265145767599913156766) (lf 3309887)) (node (lf 10805829789) (lf 14832771277) (lf 9076870068535266164902) (lf 15033491552))) (node (node (node (lf 110510650499205) (lf 16913031292) (lf 110510650499205) (lf 110510650499205)) (lf 8560118005452542083208) (lf 8191327264458147414166) (lf 7449976913)) (node (lf 369322658711633939) (lf 4026826772) (lf 51132995575837) (lf 572022031244836926)) (node (lf 7969822190145161560200) (lf 98531217821735768159698950) (lf 141302345474257) (lf 3293515)) (node (lf 6644097059) (lf 1827023) (lf 7047258185) (lf 13892780056)))) (node (node (node (node (lf 1597603) (lf 138548935098396) (lf 1597603) (lf 1597603)) (lf 88255274378863047984037892) (lf 5704933395) (lf 15906726115)) (node (node (lf 112710479126669) (lf 15435874383) (lf 112710479126669) (lf 112710479126669)) (lf 11879686309) (lf 5973385241) (lf 2023635)) (node (lf 83418980732527781374738436) (lf 17248428193) (lf 139103053717661) (lf 3326217)) (node (lf 14832378013) (lf 8560262142083443769480) (lf 8634112179769926238370) (lf 3285391))) (node (node (node (lf 13221601413) (lf 13087637548) (lf 13221601413) (lf 13221601413)) (lf 11342766243) (lf 414379549934632980) (lf 7315497005)) (node (node (lf 1695889) (lf 139652339056726) (lf 1695889) (lf 1695889)) (lf 1433767) (lf 1008925627905638552) (lf 8523849851)) (node (lf 47830836387863) (lf 1613893) (lf 69825364418591) (lf 3178789)) (node (lf 1826975) (lf 1794243) (lf 1892455) (lf 1597575))) (node (node (node (lf 22541666164741) (lf 1695939) (lf 22541666164741) (lf 22541666164741)) (lf 97318121824421) (lf 990910679573102740) (lf 7449960551)) (node (lf 9731940489) (lf 11879686289) (lf 68725987057755) (lf 17181941980)) (node (lf 396334361072549896) (lf 125907571875973) (lf 53332690051153) (lf 3195205)) (node (lf 88521223381137) (lf 13758931085) (lf 7047274597) (lf 15436144742))) (node (node (node (lf 110511187435657) (lf 13893173320) (lf 110511187435657) (lf 110511187435657)) (lf 1433773) (lf 9076798001593970114710) (lf 60480388137008)) (node (lf 1728659) (lf 135252279607446) (lf 105181121531399715726917660) (lf 140204243271902)) (node (lf 1286291) (lf 8486466157489704943750) (lf 9445746397716005191840) (lf 3244369)) (node (lf 1368227) (lf 5436448841) (lf 860201) (lf 125354526933016))))) (node (node (node (node (node (lf 548869) (lf 94568469331996) (lf 548869) (lf 548869)) (lf 3020202019) (lf 6510223377) (lf 128108608430249)) (node (node (lf 7379454313395251101828) (lf 126457259802696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433763) (lf 53332287348809) (lf 974947)) (node (lf 46731190509587) (lf 12416524441) (lf 139103053766869) (lf 3162371)) (node (lf 1794195) (lf 48933166948361) (lf 6913040483) (lf 3244381))) (node (node (node (lf 2483101701) (lf 109962437656616) (lf 2483101701) (lf 2483101701)) (lf 125905692598437) (lf 14698586323) (lf 7315742821)) (node (node (lf 139271) (lf 17047347326) (lf 139271) (lf 139271)) (lf 1062946280693858444) (lf 123709622509781) (lf 974951)) (node (lf 117108525703317) (lf 140749837828256) (lf 9298167940976811278492) (lf 3244303)) (node (lf 1302559) (lf 876621) (lf 486445941139456036) (lf 10200743943))) (node (node (node (lf 1105927) (lf 117659287601196) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 119311307530437) (lf 139104127639781)) (node (node (lf 1695919) (lf 126459138850916) (lf 1695919) (lf 1695919)) (lf 3288719401) (lf 6376104027) (lf 2072701)) (node (lf 10671562903) (lf 55530236715013) (lf 140202833862875) (lf 3326247)) (node (lf 53328528793625) (lf 5436448837) (lf 4353927054535982366758) (lf 1105999))) (node (node (node (lf 40134926016521) (lf 15033172035) (lf 40134926016521) (lf 40134926016521)) (lf 128104447402121) (lf 4353854988144777773078) (lf 69826438324327)) (node (lf 14026940553) (lf 4094058533) (lf 53332555767885) (lf 69827243663423)) (node (lf 119307817394327) (lf 7822338331541218279556) (lf 436900847076180000) (lf 3227975)) (node (lf 10805780625) (lf 1695823) (lf 7047274537) (lf 85772107743256)))) (node (node (node (node (lf 1204357) (lf 10469629980) (lf 1204357) (lf 1204357)) (lf 55528357437477) (lf 123709085556881) (lf 128108541313192)) (node (node (lf 24740957921293) (lf 14228774996) (lf 24740957921293) (lf 24740957921293)) (lf 33538393350181) (lf 48934106505241) (lf 1007699)) (node (lf 46731190542357) (lf 8389107741) (lf 139103322218709) (lf 3252619)) (node (lf 51129505521685) (lf 3837319128084159954952) (lf 6913024035) (lf 3277151))) (node (node (node (lf 4630814725) (lf 117659019165736) (lf 4630814725) (lf 4630814725)) (lf 1026913085091496068) (lf 14698569875) (lf 59930565189677)) (node (node (lf 385031) (lf 126458065109076) (lf 385031) (lf 385031)) (lf 7449485359) (lf 123709622509721) (lf 7986798679)) (node (lf 954848893111279762) (lf 581699) (lf 53332690034775) (lf 3211543)) (node (lf 4228112407) (lf 12175328519692063703106) (lf 130307497435301) (lf 11274616839))) (node (node (node (lf 581639) (lf 138550008840236) (lf 581639) (lf 581639)) (lf 26940786663433) (lf 121510599237829) (lf 139104127590573)) (node (node (lf 5435957261) (lf 139653412798566) (lf 5435957261) (lf 5435957261)) (lf 3288670225) (lf 14832853203) (lf 68727664902236)) (node (lf 14429642899) (lf 97926681079912863791333380) (lf 140202699612375) (lf 3326269)) (node (lf 53328528744465) (lf 6241755205) (lf 9076870068535266394278) (lf 14362001415))) (node (node (node (lf 79791760605864921497911300) (lf 15435874371) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104447385737) (lf 122610110881943) (lf 140203773452463)) (node (lf 1204243) (lf 4026941460) (lf 53332555702301) (lf 572024230805094462)) (node (lf 7969822190145161576596) (lf 56630687899719) (lf 123710025212065) (lf 3195211)) (node (lf 8264866511433774596240) (lf 909391) (lf 860261) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (lf 3020201989) (lf 1728595) (lf 7449960547)) (node (node (lf 86321394720901) (lf 15034081376) (lf 86321394720901) (lf 86321394720901)) (lf 486421748326440996) (lf 53332287332377) (lf 679987)) (node (lf 1946329093) (lf 12416589985) (lf 139103322218653) (lf 3350935)) (node (lf 414364153214640148) (lf 7969930299079227113608) (lf 15369789603) (lf 3342691))) (node (node (node (lf 13221568645) (lf 138549740404776) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 46734814781461) (lf 7315693613)) (node (node (lf 1187975) (lf 125358687682646) (lf 1187975) (lf 1187975)) (lf 1450159) (lf 119311307448473) (lf 16577781975)) (node (lf 1237015) (lf 1630403) (lf 53332690001951) (lf 3211553)) (node (lf 10805829783) (lf 1925325) (lf 1044961022799544484) (lf 548871))) (node (node (node (lf 1630343) (lf 647235) (lf 1630343) (lf 1630343)) (lf 468396903785332744) (lf 990910679573217428) (lf 1067481769849749676)) (node (lf 3288604689) (lf 11879702697) (lf 1794259) (lf 141304224653533)) (node (lf 3246771085906328846344) (lf 112713432342661) (lf 9371954918371161129118) (lf 3326271)) (node (lf 10805829785) (lf 15906513101) (lf 9076870067985174806694) (lf 15301640199))) (node (node (node (lf 92919001325701) (lf 17046683715) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123400) (lf 9076798002144061571222) (lf 7449976881)) (node (lf 10134659219) (lf 12349390998) (lf 68725718556701) (lf 140754603131118)) (node (lf 10671595667) (lf 127008023060679) (lf 141302345441441) (lf 3342667)) (node (lf 441380253823434787) (lf 1958095) (lf 7047258153) (lf 116558433779736)))) (node (node (node (node (lf 873787397950718084) (lf 139648446742556) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552483) (lf 6107619411) (lf 1941739)) (node (node (lf 112711552868493) (lf 15436734566) (lf 112711552868493) (lf 112711552868493)) (lf 15906250925) (lf 6510288969) (lf 1859795)) (node (lf 86321931657363) (lf 12349472928) (lf 139103053652125) (lf 3178765)) (node (lf 10537312397) (lf 8560262142083443753096) (lf 1876069) (lf 3342703))) (node (node (node (lf 11074183301) (lf 109962706092076) (lf 11074183301) (lf 11074183301)) (lf 11745435815) (lf 396363501956268052) (lf 68726792429645)) (node (node (lf 1302663) (lf 125359358771296) (lf 1302663) (lf 1302663)) (lf 1958063) (lf 977398781112287384) (lf 8389615723)) (node (lf 47830836371475) (lf 46734412161093) (lf 105784551419033653416149022) (lf 3326245)) (node (lf 14966579351) (lf 1925315) (lf 61029808365639) (lf 13422362631))) (node (node (node (lf 40133852209157) (lf 14227767363) (lf 40133852209157) (lf 40133852209157)) (lf 92919941079177) (lf 1761367) (lf 8523735147)) (node (lf 11879456909) (lf 11879653521) (lf 53332555816989) (lf 16980476124)) (node (lf 396334361072533512) (lf 125908377247941) (lf 53332690051105) (lf 3227973)) (node (lf 10805813401) (lf 15906611405) (lf 57731273498697) (lf 16912449543))) (node (node (node (lf 110512261177481) (lf 116561655005256) (lf 110512261177481) (lf 110512261177481)) (lf 15772016813) (lf 1777753) (lf 495455339618631728)) (node (lf 1220629) (lf 135252279607446) (lf 105181121517887267174711324) (lf 17249067261)) (node (lf 14698127507) (lf 1646665) (lf 9445746397716005126304) (lf 3342673)) (node (lf 1859747) (lf 6510223437) (lf 7047028777) (lf 126454038577176))))) (node (node (node (node (node (lf 548883) (lf 10469531676) (lf 548883) (lf 548883)) (lf 6778298403) (lf 101553310987325458780586000) (lf 128108474212521)) (node (node (lf 7379454317793297612932) (lf 138551887888456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1925283) (lf 6510288983) (lf 974931)) (node (lf 5704425491) (lf 12416524441) (lf 121510733455517) (lf 3187075)) (node (lf 119857371906194) (lf 3837319128084159971396) (lf 7181475939) (lf 3277149))) (node (node (node (lf 4630585349) (lf 11274936360) (lf 4630585349) (lf 4630585349)) (lf 125905424130181) (lf 14295916691) (lf 8389501035)) (node (node (lf 385041) (lf 117661971955796) (lf 385041) (lf 385041)) (lf 1433647) (lf 119311441764553) (lf 974935)) (node (lf 117108257235077) (lf 140749837828256) (lf 9298154428528259072156) (lf 3260687)) (node (lf 2214846487) (lf 745551) (lf 468429893160960036) (lf 10201653272))) (node (node (node (lf 73735) (lf 123156845821996) (lf 73735) (lf 73735)) (lf 1384489) (lf 119311307530389) (lf 130307900350637)) (node (node (lf 927837191354318982) (lf 138553766936676) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941055115281) (lf 6376087635) (lf 68727732019261)) (node (lf 118208171548823) (lf 55531042086981) (lf 140202833862871) (lf 3178801)) (node (lf 18143888220177) (lf 6241787981) (lf 131407277777063) (lf 1695879))) (node (node (node (lf 40134926082057) (lf 15033983072) (lf 40134926082057) (lf 40134926082057)) (lf 97318121808009) (lf 4353827965996922093590) (lf 69826438291503)) (node (lf 11879587985) (lf 4094058517) (lf 68725987057749) (lf 69826975227967)) (node (lf 119309428007049) (lf 8412634141899923931268) (lf 436900846807679008) (lf 3260743)) (node (lf 123705863905425) (lf 663631) (lf 7047274569) (lf 92369177608216)))) (node (node (node (node (lf 1335429) (lf 13892812828) (lf 1335429) (lf 1335429)) (lf 2751766533) (lf 123709085524113) (lf 128108407095464)) (node (node (lf 42334217805837) (lf 14362001487) (lf 42334217805837) (lf 42334217805837)) (lf 59926672416805) (lf 5973401625) (lf 1007667)) (node (lf 1677893637) (lf 68723570745373) (lf 123709890928797) (lf 3285391)) (node (lf 51131384602653) (lf 128107668906183) (lf 106993846205060452603936802) (lf 3318163))) (node (node (node (lf 2508919334607006007301) (lf 123156577386536) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1026915284114751620) (lf 8043744303020015894674) (lf 68726792478765)) (node (node (lf 647199) (lf 138552693194836) (lf 647199) (lf 647199)) (lf 4228243495) (lf 119311441666201) (lf 17114783975)) (node (lf 954846693886673028) (lf 680003) (lf 69825498701915) (lf 3227927)) (node (lf 6375596055) (lf 1695949) (lf 1062977070778040516) (lf 11275395112))) (node (node (node (lf 1122439) (lf 139649520484396) (lf 1122439) (lf 1122439)) (lf 26940786647049) (lf 121510599237781) (lf 130307497500845)) (node (node (lf 2214731785) (lf 139654889193596) (lf 2214731785) (lf 2214731785)) (lf 11215841098488869093392) (lf 1810651) (lf 68727664902204)) (node (lf 14429708439) (lf 97926681115943859833552900) (lf 140202699612319) (lf 3211583)) (node (lf 10625473221738958618640) (lf 7315497029) (lf 8781695141208057757862) (lf 14362402902))) (node (node (node (lf 84122371432581) (lf 15436636262) (lf 84122371432581) (lf 84122371432581)) (lf 6789194545579406164104) (lf 118211661586583) (lf 1076488969238724782)) (node (lf 1543675923) (lf 3355738132) (lf 68725987057693) (lf 572024230804963390)) (node (lf 7969822186296669536392) (lf 98530627489893313900199942) (lf 123710025179297) (lf 3244363)) (node (lf 1335331) (lf 1712335) (lf 7047258185) (lf 109961363914776)))) (node (node (node (node (lf 1335443) (lf 125354795368476) (lf 1335443) (lf 1335443)) (lf 6778363941) (lf 5839167571) (lf 549499634927362146)) (node (node (lf 95117487743109) (lf 15301640271) (lf 95117487743109) (lf 95117487743109)) (lf 486415151055273996) (lf 5973385289) (lf 549504032302579762)) (node (lf 5704491029) (lf 17248493745) (lf 139103053717709) (lf 3178761)) (node (lf 414364153214640140) (lf 8560226109437932765320) (lf 15772475619) (lf 3178861))) (node (node (node (lf 10000375941) (lf 139649252048936) (lf 10000375941) (lf 10000375941)) (lf 10846892702916925472774) (lf 51132995510293) (lf 8389501005)) (node (node (lf 1302673) (lf 126458199326806) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 123709622395033) (lf 2023655)) (node (lf 17044108140563) (lf 1728707) (lf 69825498701855) (lf 3244321)) (node (lf 14966595743) (lf 1794255) (lf 1062975421309026468) (lf 1597447))) (node (node (node (lf 1122313) (lf 1695811) (lf 1122313) (lf 1122313)) (lf 468400752277372936) (lf 972894631594852500) (lf 1135037413930401964)) (node (lf 5436088337) (lf 11879686313) (lf 1810525) (lf 140754468831452)) (node (lf 396334361072549908) (lf 125908377215173) (lf 9371950412022486253726) (lf 3350935)) (node (lf 123705863954585) (lf 14832738501) (lf 1908841) (lf 15301927012))) (node (node (node (lf 110512261111941) (lf 17047249022) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034107016) (lf 9076770979996205891734) (lf 7315529777)) (node (lf 1220755) (lf 16510288038) (lf 68725718491165) (lf 140754603131102)) (node (lf 1302685) (lf 7896134315035445444742) (lf 9445746397716005191888) (lf 3178833)) (node (lf 11208532131) (lf 1712209) (lf 57731139051561) (lf 117657945423896)))) (node (node (node (node (lf 1089541) (lf 94569274638376) (lf 1089541) (lf 1089541)) (lf 125905424130211) (lf 5839151123) (lf 1958123)) (node (node (lf 95118293049477) (lf 16912449615) (lf 95118293049477) (lf 95118293049477)) (lf 11611185293) (lf 53332287234073) (lf 16510632146)) (node (lf 117108257235091) (lf 17181376688) (lf 9298167940976811344076) (lf 3244301)) (node (lf 14832345237) (lf 647245) (lf 55531981545509) (lf 3252619))) (node (node (node (lf 13221666949) (lf 11543371820) (lf 13221666949) (lf 13221666949)) (lf 15503532199) (lf 414377900465750036) (lf 68726792429613)) (node (node (lf 1433735) (lf 126458870415456) (lf 1433735) (lf 1433735)) (lf 16040452263) (lf 1008925627905540248) (lf 8389615707)) (node (lf 10256777031044682629126) (lf 55530505183301) (lf 105785658228184424664121374) (lf 3211559)) (node (lf 1318945) (lf 1925339) (lf 4353927054535982596166) (lf 13422878792))) (node (node (node (lf 40134925950981) (lf 14228676692) (lf 40134925950981) (lf 40134925950981)) (lf 128104447402149) (lf 47834326425623) (lf 8523735143)) (node (lf 14026940557) (lf 797232803100295312) (lf 68725718605909) (lf 140754468831452)) (node (lf 88520954929301) (lf 117111747289221) (lf 53332689952801) (lf 3293509)) (node (lf 10805813393) (lf 14832738445) (lf 57731273498665) (lf 16912539772))) (node (node (node (lf 110512261243017) (lf 117661166649416) (lf 110512261243017) (lf 110512261243017)) (lf 1417379) (lf 53332287348821) (lf 60480119504944)) (node (lf 1677893651) (lf 16510140566) (lf 123709890978005) (lf 17249067233)) (node (lf 1794205) (lf 40136939708425) (lf 9445746397715736690848) (lf 3342675)) (node (lf 1351717) (lf 6510223433) (lf 7047028777) (lf 138548666662936))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087506460) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020234789) (lf 123709085556937) (lf 128108541542600)) (node (node (lf 7379454317793767399558) (lf 139651399532616) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 128654538801314) (lf 53332287348761) (lf 974899)) (node (lf 15944596496389) (lf 4094009373) (lf 139103053766813) (lf 3195139)) (node (lf 1286173) (lf 3837319124235667931144) (lf 6778806307) (lf 3211615))) (node (node (node (lf 1409392645) (lf 13892911144) (lf 1409392645) (lf 1409392645)) (lf 125905692565637) (lf 14698602707) (lf 7315742765)) (node (node (lf 647185) (lf 123159530176596) (lf 647185) (lf 647185)) (lf 3288719399) (lf 119311441764505) (lf 8523800679)) (node (lf 117108525670533) (lf 1597507) (lf 9298167940976408625308) (lf 3326223)) (node (lf 4228128799) (lf 876623) (lf 486445941139210276) (lf 10469212167))) (node (node (node (lf 188423) (lf 125355869110316) (lf 188423) (lf 188423)) (lf 26940786663461) (lf 121510330785989) (lf 139104127639725)) (node (node (lf 1187857) (lf 139653278580836) (lf 1187857) (lf 1187857)) (lf 3288703017) (lf 549490837760467026) (lf 68727731888189)) (node (lf 14429659287) (lf 55531042021381) (lf 123710025162911) (lf 3244349)) (node (lf 53328528777241) (lf 7315529805) (lf 128108608413863) (lf 14227767303))) (node (node (node (lf 79790579942186610048679940) (lf 15301640259) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104984289445) (lf 4353854988144777674774) (lf 110621361574202983892762670)) (node (lf 14027202705) (lf 4093943829) (lf 53332555767837) (lf 69826438225983)) (node (lf 6789122479188201341064) (lf 8412670172895966150788) (lf 436899747296051232) (lf 3342663)) (node (lf 15100813465) (lf 647239) (lf 7047274537) (lf 94568200896536)))) (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (lf 6778331173) (lf 1008921229322191048) (lf 1925227)) (node (node (lf 9887797112474236461060) (lf 14362992726) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 59927477755949) (lf 53332287332425) (lf 811091)) (node (lf 46730922074117) (lf 1423205656064000028) (lf 139103322218701) (lf 3293443)) (node (lf 51131384569877) (lf 128107668906121) (lf 15504023779) (lf 3342687))) (node (node (node (lf 10000343173) (lf 125355600674856) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 1744981) (lf 8389501029)) (node (node (lf 647215) (lf 139652204838996) (lf 647215) (lf 647215)) (lf 7449468967) (lf 123709622493385) (lf 17114783959)) (node (lf 954848892909928580) (lf 811075) (lf 53332690034719) (lf 3277079)) (node (lf 6375858207) (lf 1679555) (lf 1062977070778040484) (lf 11543085063))) (node (node (node (lf 1237127) (lf 13422362691) (lf 1237127) (lf 1237127)) (lf 468400752277372964) (lf 121510330671253) (lf 139104127393965)) (node (lf 3288473609) (lf 97318524526761) (lf 14967070931) (lf 68727664771132)) (node (lf 7895918115861830975622) (lf 117111747322053) (lf 140202699579551) (lf 3277119)) (node (lf 10625756950164884652048) (lf 7315628109) (lf 9076843046387410583718) (lf 15033171975))) (node (node (node (lf 92918464454789) (lf 16912449603) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123428) (lf 9076798002144061571270) (lf 1144045712696787118)) (node (lf 5570224147) (lf 32988704571412) (lf 68725718556749) (lf 572024230268092478)) (node (lf 7969822190145161576584) (lf 98531217785703672605851654) (lf 141302345474265) (lf 3260747)) (node (lf 2617548835) (lf 1695943) (lf 7047258153) (lf 10201194520)))) (node (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (lf 6778298373) (lf 6107603027) (lf 16040960235)) (node (node (lf 95118293082253) (lf 15302516836) (lf 95118293082253) (lf 95118293082253)) (lf 3984766962290204639244) (lf 48933972287513) (lf 2023651)) (node (lf 5704425477) (lf 17248493729) (lf 121510330736797) (lf 3211529)) (node (lf 10805813397) (lf 8560262138234951729288) (lf 15504007331) (lf 3211631))) (node (node (node (lf 11074117765) (lf 11543273516) (lf 11074117765) (lf 11074117765)) (lf 10847144907794593103878) (lf 414379549934633028) (lf 8389500973)) (node (node (lf 1433745) (lf 138552827412566) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 1008925627905638600) (lf 2023639)) (node (lf 47830433718291) (lf 1859779) (lf 69825364451415) (lf 3277089)) (node (lf 1302679) (lf 1925327) (lf 1062977070777794724) (lf 1105987))) (node (node (node (lf 22541129293829) (lf 1597519) (lf 22541129293829) (lf 22541129293829)) (lf 468400752277356552) (lf 990909030104334484) (lf 1957999)) (node (lf 5436219409) (lf 97318390276241) (lf 53332555817045) (lf 17181941996)) (node (lf 396330512580509704) (lf 117111478853765) (lf 1843297) (lf 3178821)) (node (lf 15100813471) (lf 15906480325) (lf 7047274597) (lf 15435874311))) (node (node (node (lf 92919001391241) (lf 13422420040) (lf 92919001391241) (lf 92919001391241)) (lf 11745468579) (lf 9076798002144061472918) (lf 60480388137040)) (node (lf 1237139) (lf 16510288022) (lf 105180088500219139439820828) (lf 140754603065566)) (node (lf 14698143901) (lf 8486430125394151096454) (lf 8302034753247350751392) (lf 3211601)) (node (lf 1351843) (lf 53331750395977) (lf 860233) (lf 123155503644696)))) (node (node (node (node (lf 872488965) (lf 11274838056) (lf 872488965) (lf 872488965)) (lf 125905692565667) (lf 102157552558725185994768402) (lf 1925347)) (node (node (lf 112711552966797) (lf 16913129596) (lf 112711552966797) (lf 112711552966797)) (lf 15906218149) (lf 6510288921) (lf 2023543)) (node (lf 117108525670547) (lf 17181376672) (lf 8265136760400524181660) (lf 3162383)) (node (lf 14832345229) (lf 630851) (lf 59930162274341) (lf 3187075))) (node (node (node (lf 13221798021) (lf 13892943916) (lf 13221798021) (lf 13221798021)) (lf 15503515811) (lf 414379549934518292) (lf 68726792233005)) (node (node (lf 1433759) (lf 138553498501216) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 1008925627771322520) (lf 8523833451)) (node (lf 10268893331) (lf 55531042054213) (lf 105785658223678075989245982) (lf 3227943)) (node (lf 18144022470681) (lf 1053962173398220994) (lf 4353927054535982596134) (lf 647175))) (node (node (node (lf 22541666230281) (lf 14362001475) (lf 22541666230281) (lf 22541666230281)) (lf 97318121824393) (lf 52232641372183) (lf 7449927727)) (node (lf 10805715081) (lf 417827) (lf 51133398294557) (lf 2089087)) (node (lf 119307280507029) (lf 125907840311429) (lf 53332555735073) (lf 3342661)) (node (lf 123705863938193) (lf 15906480269) (lf 860263) (lf 17046683655))) (node (node (node (lf 6198790635083801870468) (lf 123158724870216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15772000419) (lf 5973401685) (lf 59380607877168)) (node (lf 46730922074131) (lf 1515689) (lf 139103322218715) (lf 17249050849)) (node (lf 1302675) (lf 44535120453641) (lf 9445746396616225063072) (lf 3178845)) (node (lf 2751766563) (lf 53331750363153) (lf 128108608659657) (lf 139648178307096))))))
set_option maxRecDepth 524288 in
private def p2425682 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10da554c1dd15112a9e36f8700954b164c2da471f8e3e02c2551c58f0d66174a550c495092221fa54fc5f110451cc605881cd0e3f1c7c3cf8730933f0a8c0bc899e953b1ae44b5ca11087210fc365802b03fe106420b863511c5259616c82d112c91e6637e879912d5274e1f883ed0af911de18589d288e311c434c847695370c2c5244a998d660dcc23b4a97875a0ed42924a95822210e2549c5ff0b591c9639280b09523124424c87f6951f083c4234a8d87b61472545c49108fe22c2544ca8512e61482543c3f506d20e52542c3ad076a1472541c0e907ba025c2924a8182221f8a53fc30b145d29f606282d1064129ee08889fa94f3105423f843694ef044421f44338d1e10cc2d24a758c4216da539c22314e3163c2d945b18446163c2d84a6f828e11ca4aac2f705ea050c4aa4a6d827e059a535c23b05e929a609f811b02cd299e0ed81e70a41299601d812e94c7177c2fb888294c3132c264846e93b31a844ec4a5f842a081c4174a5d904223f4400492d85b624b252dc6b10de929660a3816e94af135452848df8766237a52ac41508c9294e1d783b90a3929461848a4a949f0ff433f4a4d861225dc47745278b1e1722290c527076214824d0c0751341292e31b86d094931ae43674a47826614a42394a458c3a0a1a521c97705d5290635c86ec947f1e7c38180068eb71e743ad4a3d841e168a51dc23d00fa09ca51cc6d10d960b9c4de4a378d5a28d62cb869c94670bfc49b4a3185aa0c72517c115141f283c1754a2d88ae116421084bc945713b43674a298212056a3b9c7730755289e10785ef04ad289631086da94471a642284a21894a257a50fc421094a114a50ec3ff0711286e088815a943324dc0998154942f139421c4a1580aa2832509c68b087127c619f89f094230bb4507c6930871283611782548e8b0b6416880c4859b0b343a280b09417071c2b34a09893a27da4f0c49d13c1281e37f88c08e431c840584a058b0616f24a2c2151289280e107810905d9280632789c093ff08f417a49e98bb227a24fec4e7087127ee20a843893f3042c4f049f787fa159a4fac14b05f127ce3b683aa93e3160c2d049ef867e17b42d349ed80aa095a4f5c11509ce27924f4c5830c66168a4f3c5a50d1e10ea4f2c48f067e10fa4f1c14705ed27860e389da93bf0ce421f49dd892e276e032815a93b31a8c46549d78c0216ba4eac1110875274e08a82ea93a3044417649cf857e0c6a4e6c3df0341272e0b0826c9393193c36e49c784720bd24e2c35b0b69082610482568edf1e14386c3ab0e1a1dba4e1c22f0b81270604f82a2937f01942508156937b1a242d149bb932e089413885af0b660f5c0198362937317ec1fe8388936f163c35983730bfe173a4dac60104dd26ce35486b912b926c60db81849337140c4cd49af82220bc24d6c30905d126ae1ed861b077d26a607a89a7899a06124d2c30506451e663568281037219b437b47258e4a1e643a749a38c5e1b324d0c22504e11ca607280c48233001c08c87030f3e1ca24cfc227043e006a4cec35b08a1266e21184569333163c1aa85ff0b65265e11283610b6526560a180c4932716442d64991824a11523b4c0e5056e0312382c7050ed20eaa4c7c14706e611d24c6c65d0a621bba4c5c5830b4526263d08706930f100c33f498589a21be24c1c6b91035260635c86cc92ff185c15d866e92fb1054231497b85d61bc6349843a8ddf1bc434086ee92f31a1c34686ec9287079c4a149778d1a1b3a4bac547018925ce13c896492e30d542d6496f8cba19da4b6c6fb0dad1dae3b583aa92d7152437a49698d620bda1b3c85906cd259e2a286af0de925960ba80c492c7139421f49618246257e28c842108a524be0be83be86cf24bc302836692bb14c4376495b880e15fa4acc5310ac907d613981f504e9255e272856692ab08ec06249538b1e16b24a8c64b0b5d253e310894d89aa1b524a5c3d707aa1b523b2c7990ec90d9e1d683ed07de0d9c1c9494986e61acc23a49478d7218f436649458c66169a4a1c6ff064925061aa85b2927f08e417c493d8df624ee35886f29273006c1988333072d24de11d82f2926b006c499c23905e524c6169823b04e524be1f683ef073124b616980c4925718cc33f49298b0617642d249278846114a492c02305d905a60f38168922f1a6c2c9891708a9248e1b985ce924318cc2f585a6923f192c36b491d896604740b6491b89ce124421f485d90ba006a48cc7c91116031248bc11d0035245620a847f0875244e0dc81849223197c32c890f81620eac390890d8f421daa221c69b088616ca485c5190db124262108474920f109434e49058cba19e2481c5310ac5240628c86da91ff188436b48fd8a2214041df48fb891a21f247cc42108dd23de31086cc91eb0474212845291e713cc36748f1816201ac38f879f0e291c9e3b3871381621c4c39348ef840e0ba2476c21505d123ae0eb81e9018923a619c843a91cf083c17448e5800e02c438387a10e411c2e003870b0e11238e00383ab0e121e743b648e18a161b5246fc3bd0a491d1638f879f0e8923760f0832087770eec00d48db87f613ac2b3452b89b614ac2b148d991b2121424d887c91b322c4244887e91af121424f87f491ab229424288a691a711ec242849b10fa2294468c35508a1233e2f585df1185) (q (ReplayFast.packedGroup 6 0x27e2569c47f13f525fe1f9897e922f0cdc48b48f1808a23c2469c49111a5286e24c8a1a8b6318042d84a8b8bb2262a498c2ff126108de0248236846b012411a441f865a107a2c6c32f0b190d2e194834a8ccf0fac333453f87d214fa29dc3e90a7514f61f4853c869b0ca41a6434986520d22035c04500d501a6022806880cf0114033437180960dc21b7c04b06dd0db6025836c880b0f94202413d808e04f23b4c3f30ed10d8e198836281070134041407f809a01fa040c04d0101021e026808688230fb4208440f87da103a0a7c04f029d090e02882428cdb0fcc33648d5951623522a9c3f10aa510b619a842c86cb0cc41b2466f87e619ba2ccc3370b3115561f885548aa30fc42a8437986660de21bac33306e90dde1998376810b01340424a45857629124d4c19d13512afe1f883ed157d2b461fa867c925f1f143dc8281125d2aee32e8aa98b0616fa544ca130d9d29fe37e832293570c2c2798a48853b0a744d5832114fe126454887e30dfa0c2c2798a490ffd29fe52e831b05fe0c844d5829d0fc620040888a7f10361a8435c87e30222202c40287a7157529fe40588050f4e1bf43b6881293131acc1b985c88e57001c4c4872a8edb1394554470989e629fa14ec9ab053a1fc4088849910aa1f041f183f107e60c6c17f8827157a228c35c86a1151217e4384896b0c4a1db255ec6b10df12aee2fc870912d6189455d876d8d922af417582f10eda2b3617082df041a1c2a4b5c6eb0cf20b0c566470982221ae432d86610cba1c243ce876d12d62af626e8abc8e130444384873f15a21a4c17082df13aa001c11b80590056094a568c7910e120bb410681ff041e001c2c68acf88321a52566c6e90cf206bc16587258e4a0c4214ec9ab025e10bc14e8017001e04b40d0809712e529c63008a70958f1a5c2da490d8a760eac48687868e0f1c1c0034ac580de09b255fc57711252af627783aa956b19743754ab18d6a1a72557c6770cfe196c165890e953b06a42b04a9789ca1b2a541c5570e0129f627284911421267e27286ce926b1a442d1479f82960bda14ec935053a1e7a49ac9350542267a533c111061613cc521479f834200ec0bc812c8e07001c10c87030f3e1ce252ec4f31561295e2d18a198d220bb24f6c30b05d5267e4b981a102fa05e430d812d077e00bc4b2c3d301d124d6151827d013a05e400d419f800e163438887550f2504be52b812f033e200c08a88fd86161354521457d8602148635b89e2833f20fc3d8883909aa259429087e70932044452981fd033e24d2290c57d12ca0c5418c82bf09aa20fc3d88839107a20dc3d78521103a24d447e86fd0ade183c42686b90bf229ec31a86cf13da2abc0ce847f02d6051c421493592ca15f418a842f0d861c0435884cd05ea147415a81f907660a1a290c2db05a61484062811b0242050c49a49658afa135441f87b1107220f441b87af157e1f9c24c8111099a267c40e896511fa1bf43078a9d1099267e17f831b037a07740e88a19018915f641f8ab50afa207417f82db05a60c7c0e88abc8afb2ad426a857d0fce1264088883f0f6220e452981fd099a25940cfc8fd033a067c0ba817905660a14062801b01c2277c020496589aa1f9c0888499107a20dc3d7842f0d8614741e08aaf11bf1aec31286ca8afb10bc3618a670a4b0c0418f452186020b6c16980c50627050c0b3825f05e504be4b28ac705aa04bc26a86c3085e148416882d9152e133429283c1062615f437e8315158a2af446f8975133d0c4e0eb83131579267e23f84990fe925d635b814d05ed15f6361842f0a422a5c56382d105b204bc26a82d5099a14941e8857d0782237c5618a7d1589237e26a8a7f11bd15f623d847f093215f43fa87a512e9237e361842f152e237c29084d50f4e20144058a5d0fc612640888a8314f504be56382d905a20b54361842f152e14845338301133e03140a18301133e0c7c17b82f30ade05fc35a824302d600340974acb89921bd2563cac70d722afc361842f09aa133429283db07ba0a8c0fe8a530fc62b2618586ce94a712645294ac7957e1b0c2178a970a42135413c8ac311d60c8437e8ac58ffe206c088830b14852b0e02780510fc22b0635882fc957f1b0c2178a6713570c0418d499f8022013c004804d025e059a4b2c99f09aa07844d582d5057e25941f98827157e2a2437e893a957f17e442a87c107de0f8c1f884d506020c7c37e856f11461ae453d86350c4a1b3c4f68aaf08fe223c542c14708e127b607d82e713da05c24b2c9650f722a124b2c96513552af60628ab9809e014417949ab83c2135446e831b0dfa0bfc18089ab15130f8c3e0885511461fc4413849902222a2453d49ab8a02135455c8499022228440fe819f13552aee31a8aae935713541518621135629ec43a4ab98fd62a1614088fc94f71ae4365499f933e1354542804f00a21f4424882f305fa0c0435b87a514f61f32542c2d90d8610bc5428972956f1f9410787f8933f1b0c4cf8051009e0bf43588701156b06641904ab382220baa554ca170d161b2c544c635150718945574a53822228424cfc6c3085e1334554831b05fe2aa428e83dd07b627040fb83d114a62a244cf822b054600c45414ab1861604545214aaf942210e410681ff0832105c4714aad8a7214dc4874a7d8dfa1e6453e4aab8866) (ReplayFast.packedGroup 6 0x1692393c5bf0b7a08cc3934a4782aa291c2b147278e4e0db25efc453178b00f41b2410780b2041c0ad499586020bd417b8241132918ae3158bc497bb106c20e88e297b71adc0a3890891cb04e409b88e487070e0c012849f092201a45ecc3490e461c5a5ebc3550b662f5634d845497a714c42b04bd18d5214c43744b298d52118459486e8979f123c21f8b370676243a5e6c6370d992f2e0a58429129127ee24089fa922319fc33c840307f624425e4c493142d2f1e2798a88978b16145914bc3834a06b42b14bad80be2eb40ad42af855e0aac1274bc18b0a16825dfc9bf034a27725dec68f0b812eee4f985870e152ee63d38805121d08461a3821113cd2ede0328386976b128443d476f863625d43a244f78ede13da5d9c06507112ec62778baf8c6a1b2a5d6c2cb01aa19fa5d5c3e507d215825d4c32d065210da5d3cb5f06952e961f283eb0ced08062c382009747188436489df0b692e8620c80f0973f163c2ff85ae973b03ec4744b9b912a219c3e9890e97330b24589420980b208225cbc36d0b812e5602c821104ad2e4e0e381549723027c1f04b4396722d0c318876a971f126407f813502a92e363cb8666971718c4311859f0ee61c4420c80ff08752e2644f8019001e005c3e44b8782120baa410c88b10410b161628256838b017c0e2815a970b1a944be4b83857e0c825c0c20f05d92dfe1078a5696fb21a44f942018402168a5bdc1c316f306ac0aa4b778392159a5bac1fd049d2c4e33f8b1308061c825b9cb4d08721e165ac878496e3093c011825496df01941294b6d89ae158a5b5c047008a0562297c52f0ac5281e37d8a0696d30f941f5867c96cf0f141e1843e8e930cd419b869c800f001c3a44b6587ca0fa42b24b63879a10fa5b0c2c300ca0ff412a82af0cf92d7e02c802b04ad2d7637d88a096b70fec271856096b310e41e5843a8f0b1c343c284f896af1cf411b4b55831a10e25a9cb4d0a752d46196832908752d3e32586da969b105c2618438898f105c26b852d098d2d2e20a84190e571cac09e4b49834e06a4376471f8e3e073a5a3c3eb07d21ba25a2c65b0dd12c4e33f867907f62c4a5a1cb390b4e0d143b54b3f904e2cfa5a0c63113e52cfe0078019002e1e4259ec65d0d4e1ba259dc0f502592ce631185850b452cde20b84d708712cd632d86230cf12a4e1a88a92920b178c4824b338b46093c2c0822f0b952cc632186da9043003c4104b2f83860552596c13305f92bee0078afa951f081c5474b2b808e01140ab4b1f963e11d2594c3690cae1722593c68d05d92c962c185dd0b452c8e10585a29643185c3364b1f829a154c23749fd8926042c4fe4b1d8b92173c15e866e96370ce42d24b19820a045c4714b17858e18cc52742b7856e19b258ac6570cf12c4e32d876a92bb1aa44ae4ab58d4e2ad2588c0b10ec60dba587c5f5067e279a586c52d0a6a243a585c05f0396056a584c0650bf6095a583c05904a5022e162808b052d2bf60078afc960b0b1c12b4b03883210e2580c63313dd2bfe1fd890e95fb005c00c878c937301944dc4afb8032005c3d04af980ca12744dc4821803220823c5c78b0a752bde1fa839a95eb0f9c393837095e718842d14af18b6616bc1eb836295df02d416e4aed8d5a19a42e44aeb917617cc4164ae990c622443e788e495cf0c04572831b05a21d140a18ade95cb0b54571c30506352b8635b8185029a06e42394adf85e60bdc35a827d04852b76140801695b7224c24f87f095ab2b544494ad98036127c3dc4ad791ae22c424687f695ab121444749f78ffe128444348fb93ee23ec3f649f7891212843fa4875893e126c3f6487188e211cc359837690db164434e486985be0b84385486587b60f5c22b48618d42276411f879290bb1a5c17e408786c216dc2da80410d36021c1c7845490b301bc07448578da21b3427084f50d7627ca2e8c801041e20522e6c5cd0d2e1742428c183077120e6445827d0502003c410c0170f69201e19884568fd709e413e877d01891ce651f870b0e7227cc31d82188f3303043cc47d1893627da00dc7d100351f263ee88208f731e943f547b58f9221723d8c7cd100d1ea63ec87b48f431ea43d0479d8faa1e723c9c7e10f251e463d687908f1b1ec43c647818f7a1e021dfc7c5077d1dc63e187708eab010c3aa433380a60cca193c7b7064d0de61f7837886eb0fbc1ba437787de0dda3bec7c50ef90dc61f3837086df0f9c1b7436d87ce0db21b8c32b06e10dbe195836e86db0cac1b643bf8f720efa00cc019077d003e00783be802f005c1df401b90ca006a410c87100351fae3f5801a900f218400d47b590da006a3d0c80700351e76434801a8f2721d400d47919042006a3c6c83900351e06428801a8efb216400d477190ae006a3aac7b500350ee61dc801a86670ccc00d4327864e006a19ac33500350ebe1d7801a86630cc400d4337866e006a388c7550e211d4e3aa87528e971d543a547438eaa1d0a39dc7550e751c663aa871887571e341d540078f1a001a3aec78d0eb916363ce858c8e7f1e7439f472d8f3a1cb23b1c79d0ec51dae3d0876a8e0f1e8438347598f421e02391c7a10eb116363c8858c8e1f1e4c2c6441f8efa107a1d5c771075502c639180b0800f1c3c00347118e22001a558c58f1561255618189549377003c4dd49f9891e))) (q (q (ReplayFast.packedGroup 6 0x304e3558c129a1b089468e492385fe248a5f1c3e917c5337634d8d0c996f0bfc66e414980220522645c2ff1a0d262e2f1898a987f0ca46454bdd8d8230fa5dcc32d17b92d2e0238b4a963f202c5dc49bb8d6e2c7a3ccc0bf0f3126864d089ba931f12b44c74c398c0232da619c2c3186527c62498c388bb7176c4f84cef8c0a33ba674c60519d1131e36084c69527163c5494b8588fe2e1257ac04b15e927d635b89f49a031adc6804aed8b2a2bb257ec83f15f90de6029837886ef014c1bb4d3f8d2e00e401b85b49a7b068404e81790f2534a6451800f1a5134ee18a82b305e634e60fc82429a6f1a5c578408381be020a69ac0e300fd34ce1aa84549a63191c36b4d2f87fa17841c24d2d87fa0e12695c343042e1692694c8a30032005c3c94d27812a002c01f803105320a7c07483e103320612692c01500162142691c5e106d6304e60984649a431a5c2d74d1f934e1b6a68ec60506b233bc67385b697e708f435a8bf280f70b6c03d4d1b8c960a8a562c2db1589346635b8ccc92471ad411e86031a32248a5f1c5310a5a2f8a4d0c6051341346634b89fe9a2f096418d4d158c0a16b2689c355132718144c94bf38c022fca688c6430dad343e310867691d3160434788e90b6532861028ca086eb014c1ba40e192ea0312040c0e1010209c2686c45108a600f407983369a17333417b4d098a361b72683c31d063e0b4c6364d058bc2197465a4d0386ca115a680c429029611e21ffc3ff0ac933fe19e834311c533f635c86e899f704cc52a4ce18766338267cc42d0d3933de0a587c899eb18cc10a8a8a85f3013c02882f899e70b5c037822104e933c634d8456977b2ef42324cef80ea0d641ca4ced8c6e2602666c0f71999337617b82f50476337416d81b7018933ae32e8bd099d301d4112827499cf0f4c2084ce58d722ad2671c47d09ca14c435c86cb0ac219c45e84ce1877a147a66fc4d50db13376636831a99b70dcc1cb4cd98c360a1a66bc5350dd933563178a7a95771a9c55d4cd38c5e2a5a0a4c149018933462c185d70b7d05260a482f6999f0cb4194843c80f701ec13a4ccd836e053a1c6c5cb071a174a665c12309661162664c10d00b6056a663c5430de9331611f82f89987020c0b74cc182d600bc0b74cbf926a0bba65ec4f313f52f862fa8be08457002c00a822a81c309bc07082709977045408487f299731ae45154cb78b1e089410e83330b9d2bee4068afa996b0dac35485310b7a1a243744cb38d6a090a394c1b10e511276032849d02b532c6325896c995f005c0078128995b04545694cab94261b2a654c20f05c203f417646298d7618a4366463d8c7a085449a89ac994f18f41848ca5842a17ac6234bf98d2610645fc82ea887710ec651c68f0b4132862cf8b8b082e10ea64fc4db0a5a158a64ec3fd0ac12eee2c28bba993719742df42fb860a0b6c16980c502860bea64cc13f123924260a386b7094e242264bc2db06353256276830b0c5e1b42649c4ed19230c2c642c1091485314e35c89a298871ab464244e189c2314a4bbc30b05e20ba408081130d1a0b7c4bb870b0d9a138427a8c42991f26b4646c68d0d99250e18282d512852bce26d852d0ac1238657988e0932b1ad44ca4a1988a2114c19c80fb14321692645ca3f0eae0d22644c30b12ee0ba2643cb1b08b1321633586f29907139c5174c818606050c0b74c7f8552159c2b180d7035e02c263ec73f016131ee34888e698f3081410b88690e0e31de08082ea98eb0ba434885a498e708143854c71867e2452637c20f0b4d31b60ee81d1018931ae06780d10cfd26960ed89a4836b1ac418f831d036a1da2634c5810b69319e012834c97b70dcc5ed4c6581a203342b24c638d2216fa0f7c1ef05d1318635d862d0d99317e0de83228a7b1e1c29e4c5d8396056262dc1fd0b6531660888bc898af1a6422a4c5589b2314e35e86ce98a31b3c36683cf09b227ca627c1bd0635313634485a09897053c17e4c498e4202c4383886901fa0baa623c93505d1262e317820f131506d60da86f4988b25dc5594c438c5227ca5f0c33f17c131062f7820f049d30fe29b86a90cba1ba2619c5e3186530f631286bb0d9930ee330865b121d2b361788acd05d530e620a8111142d30de1fe85e112dd30d611785c28803018c2008c309867197c33e4c318bc20dac1c44c2f8bae1a9c32e8a049577175c55d4c2d8d121b2a615c3390b4130a635a823f05f9309e1fe8564984b2ad434485bc984714645124c21840e095a60fc36b0b850d8e1b185ac982f1afc60b4c1d882a11825a0c6231681306e21084509833197455a86ef0d7e2c3260bc6c1121d305643482ec98271a3c2de4c118b2a1a72607c12508aa00cc0b64c0d8a06114a605c6c10dd126461ab899095ff100c57f4c09857e19f2603c10913c12c961078b249633135c2718b1886c700fc1b14c058d260baa601c36b0b7930061a58bff8e221d7a5fec3fd0bf619f25fdc6330cf104c628186d8825704ac005813097f3001c1874bf7858e2c225f0c11117c12fd610f822707752fce2c785ce8b57115c2d586da97e312cc22a41958962114a013c1950326009c0484bef8d0a105420c85c10e0e2fb63b0836c97cf0ae45f34beb805627525f4c21705d92f9e0fc828697cb19c41c24be1841e28645f04be386da1d8c4f94be1841e) (ReplayFast.packedGroup 6 0x23c244836b1a46170c099822f05fe0bca1dac4e51889023e0478826875b0fbc1f985d50bbe149c44d43ab811e209c11e8bce832b0dac23040f18c6a1b42061c45f0b85030619c85a6817318d427a86d0811f02e406083b5030a03e407a83ad076e2bec078808f07e20fcc1858d85011e292426a84ed09e6224c0ca888a81730fcc1f88abd1146023c6c3818f02f203c436185f9048a21543e083e3018602e40ed8301063e0c6c38082bf05ba155c56f8147111e131444d865d156a2cf44b5867d035e14dc31a862507561c143a88775062202941568c1f080913162fc86b505ea08bc11f82550efa015404e812102e215bc0d0418f87e20fcc3508d8481e3023c2fc87f110aa1f041da83b7075a13140c780f1107e07f46cf88a314f626041858afb02f22b6c44b8ca91ac2080452b83cb021a04441a18c3e898b023c3f88651098a1c3e6cf88a28ca318dc41f862f112e0ed41db83ad03fa2b6c0bc8afb0616364a262c08f0dbe18dc41f870f0ca209f4262470f95aa1fc2262c2450c42023c31788970c6e20fc48687f10e1e030c12186b911362ad459e81af0cba1a841da83b7075a28f426282eb0c160c2c36485b715f60ce40bc843f0efa0d844454a3d8fe217e434885bf055a0bf4099815700be362a486c7f1076a02e41db83ad01f604240888afb111605e43be809d010d13161bd808f0d722ad459e81af0c5e225c31286350c420ed41db83ad05da0bac0ff820d06162bec0bc877d06b231a432e808f0d721a842fc88550f820f8c2de869517c613145dc890c8e1f023c31788970c42091434b8ac71a420ce430583551116126408889d517463012328c7f10d6a023c31788970b1e16e431286350bf2228c35c86a110aa1f041f783b707e6174c58e822f0bfe21e4250806504aa0b2c16186730cea1bac3748389035e2ab457a40f1811e1fc42fc8d9f11461ae435086c30f820fbc1da83b7075a0fcc0c7883f13020c2c57d817915aa25ac13e865d0cc2196c3be889b003a027435a8a3d0ba62c741178d990d2203c4127825305da0afc02a80fb054601042d4865081e31a3c34885f910aa1f041f181ff041e0b9c3878bad0e2203c43894d9987de0fcc51e85d3045e3664171869508261a726ccc5f904a6168c03288970bfe21e251ec5f90b02163c51e8896831f023c1f883f3061226046c24189831e06242b14d7583ce0c7a68cc6530db52fe60e485648fd7105408a8438811f227c2fc824510aa1f041f183b50186030405c83b707da0fc41f98d7711461fac41f82dd050e0b1c103801503da093c12b8185030e35e46d18893150a0a543f8805f011e2fe46d0889b0cba08cc33c863918312fe635b86b51b32223a4bec2f51a320bca14ac30103b60c6a047c5f9040e0b1c12782ad04ae227c42a87c10412017c6c58b7b0a6a070c07e85650e160fec38e808f0db6188414a47eb913e0fcc1f88d7711461a8412287c5076a030c06080b907da36a40c287eb1af2007404e8893150a2fe43f8830103b6048456f81a10266051c28c888f111614c44be4bf9830e0a2444f88550f8236ac26a85191aea222c529811103fe2fe26d5c289113e17e442a87c10db62d3c31088970402083c654870b0b461d1c1878c7a9b53227c1f983f11aee228c2fc824507de0ed406183b7075a340407b8179111e2b7c57d83010fe22b540848da70db62d3c3108b7f112d369e26a89fb1116142c44985311b4b071c2b14da389aa14640cc888b0636294c18087f09b430fbc1f981fb03f2174a6accd5905e131f663e823696ab06245aa4d9f87e20fcc55e4d9d8d162cf26cdc425066907ce2c381f29b33263444d4b578e0e19845ab4a29838e28a26cbc13308cd365610382f09b2704241784adb844e087c3be4a85950a2b6a6c8c3ef07e2128c6bf4d4d8442353265cc30b1971363e1108035054536363e280c101721faa6c5c7c107c61c926c0c2a704a52b561f783f108f6123424c8d80950b0fbc1f8847b150a2b524e9c1e713a5362610782529b0f0fc41f986b91b0b2af44514d8385fe0c726c0c88f111635fe35b88f89afb0d541c84d7b834205e4093877c9af31bfc0f085130af535de37d86f69aeb135428c8a95111535ce11782f49ae322a408887f89adf083c4614d6d905217cc4544d6b9752041438349c5843e19344e24d678c8a359a6b4c64f0c8e00626b3c64d00313596228819d08a9358e2f785fb1101358631785a69abf0d3c28b84509abb0d5c09384549ab71b5c1ed86d8943b018c50e4d59822621a2650c11117d232841764d57821e084207fc0ff1605355616582c3161919c6360852d0dd219c42b043438bf2019458482531516169c10082c3068604d63838b5681e304d40784d53882a14c435484609aa3144c36c4d4f842621a26a6c09d0545352e37682b10dd135260ee80930341351e10681ff0e15351638c87669a870c0417b4d418c9a16d2692c69b0b593476182807702cd317602f8c5c96e72d445b94bef865a2fba5f1c32b17c52d2e1968b4a931f1adc4c74ccf802234925e7c3ef07e617324b5cb4712d52abe5d28aae96d3333c5e7491196d224425b9c3e916e52fbe3478bee98ff2d9463f4b178bf62c5a67fc32919fd30ee1f58c3a95ff0f9457f48e5808e2392492c11712492ab61f48aac96c317ec5b04b7b893e2dea586c3e91619)) (q (ReplayFast.packedGroup 6 0x35ee03285fd0d4a1a8c34083fd16c226e41c5837106721d84391849d01f6043422b8c23869a13541e686ca893b2c2c24e81c315e9131635084c5119a1a9445c842113b21a7c2fc89a51a6a231a4d2c683134913163508d69118e083c34f89d90d4a22e4262888710e61f7c413810901fa308c40d4d698d421a7c4ec86a51172359e2108d358b1e1a72262c421098a1a72690c5930d39063e2ff818e9a0f1a8c4558cef9342230a66dc35708b132f621083550bfe12941b983970722357469a4cb780321e02657c4d501f6290a645c6810bfe163c47b89709847308c1a14b1b88421a0c0aa80fb0212257c22a88150ba22c6a56ac373094a10841aa88550bfe115428a851915da2b52029c04f00a611d20dac1b512752f864628be1115931b64538513101d31a6283882098b7141c3238b3e983f06ac0ac4bcf81f60ce45e74c05845e0bca5e7c4d508b12f1610785d1121623125d6c883102e042424e4a8f94be2a3c40e4ba38a52309a5bbc3610f412c1634d84470b692b9e2108854811f023c683492d811e24b256ec08f1ad12b6e0478d668e53023c39442fb811e0bea56ac08f195d2afe0478cb68293023c0a440e1811e0382542c08f191528f60478c6c932b023c4ca476f811e1dba007c08f001d005e047801693f7023c56e4745811e1d1200cc08f0031274e0478ae692ab023c4aa48eb811e23aa4b9c08f12e5031604780c493771a1c48f88e7118d0d4e03a835319b526d6426830911992696107862f0b4526860888826921b1934486494b80e20d4c204839a86bb0d7422c490d844e0d7c2db48a3811e133400b800f077e1d2244fc5190ae60a04401489b987226d2040c6010101225e228803d08a5224e228845312962f12447c623121d02062c78c391342020224bc685092e2a52445c68708a621e607d82ec90ab1294468483f840e2c12413c6871701203626a86da8fe304cc17b477d8d061df23e2c5ef0b451f061ac89528efb18cc2f78b228eeb2cc45f3475186aa1162387c8b30c96210a30ac563078a15922bac8ad1032145c2828b888ae71464281851515f513162cb869b06e612944a488f91376013c2648cdc831f1a14343811113aa0bb419c8c5a811f063c04743ef86d634ba1f6c65b0c290df6068867c82a7100c5bb408f82a6227c1be83ef07da1bfc2b9888f1b3e228c04782ff0d6a131444d45738d6e0df2293c74b061d0fb63f886b7111e12341f688931b3e228c447853102a6227c04786d909aa158c0de83f185fe0c7a1f6c153113e0fc41f68d79101a12346cf88a30db204246d343ef9b3e228c1be8153113e023c18286b70d6a223c44d84c50dfe0fba262c65d0bbe224c542853117a21a2434585bf08c612ee11783f382660bca1f7c08f060a35d21dbc7110ecd0eae0ed8ae486fb367c451808f05fe0eac44d865d0bbe271c1f783ed07e20edc1178cd10b7e170c44b85810d121a3c59e83f30fe22b5425d8d010efa0bdc34e8cef0266108443c888b022227541be81568977023c17f8d0a87e7023c17f83ab1136054c44f8d9f11460f8c447853106d6224c43c86ff096a274a1f1c1471a850ede04783ad85fe0bd21d5c9ff011d0d9e07e810d0e21054e38786c3011e0fb41f886df075a1c043a8815303ce149c445812f0aee12ac25a888f10f20edc1d5889a82a7149c44583ad0dbe1b0c38083670ae6054c44784150ea2023c1f186050fe212641f783ed098a04444ea8339072a01540ab813305e6097c18d43678ea2023c1f1860507de0fb41c883390a4e222c0a9888f082a1fc424c89d482a70fbc047875107da0f8c67787f10a4e222c24c86df0d860eb438083f1095211c41b3813300aa1dd40de81e102a6042c40643e38a4e222c3a886df0d860eb438085570d7221541f18879176215d42b984bb08b61f1426e83f31136197455a8b3d035e14ec3c3876b0c4a162430a43f3811e0fbc1f987c08f8b1ae404787c50d9618dc328883e8aeb1fc4293888b0dbe1b0c1d687010eea0784406810b09e615d44fd888e8aeb149c3ba8751011e0fbc1f883f308e204cc2ba889b0f831acc2c786010b911dd644586df0d860eb43808557025e2afa2bac65d0d421fc4293888b093217dc36f86c3075a1c040de81e1101a042c279843f0872054c347837d0b79149e3a886df0d860eb438085750eea21e4293889b076e36444474775811e0fbc1f686051af915d63a886df0d860eb438084a3095e223c43c83b70ae91d4636f86c3075a1c0404787c5112e18bc4c08a7b06120c2c26a883f101a0b540f0829d111609f46bd809d02f23632328c2d5053915be18589a2875b0eb41f683f1025e15bc4478ce3112615ec32881e10fe220340888cbc8ca30fb41f881e70af515be26286a1011e15bc34886b705ea08bc11e889b0bbe326a2b7c3ad025e11dc40686510ade1fc2328c3ad0d72023c1f683f103b615ec4498a970c6e20fc16a89a48adf0eb4262808f15660c24518883e898b0bfc04743ad811e222c17f84c5111e15bc44b83ef07e21adc6c883ad11f2224c252887907fa149c44d865d0cfa0afc18e45758a4e226a2b7c5eb011e18f42b744c58d72023c262889b0a4e225c4d183090adf20fc16a8d828a4f023c1d5c601075513161db88790cba1ae41f683f117a2224c257857509aa1434524830b10190ede32e85df0d42) (ReplayFast.packedGroup 6 0xd0c4b386a51166268445243438dfa259c35286a30dfa1a7c66387cb10be22d44598ad5041e125c413810901fa20440f0883f068621f2205c099031e1a84463847708161434523881a88ef1a8404c88c7134222ba205c6a10d4a22e4251840a868718bc1a1440b8be6083c413868301f6321a04cc18f08ee0a7c04c812f10c21a943be85091149026614f818f08ee0264088849d0d4a1bf435086870d3e259c37a88110a920784175830906422b0c3a2884281331a9435186fd0d421a7c4b386f50de622d43be88a50a9219ac1ad840b095e15b443e87c101f6042422b80991021102e2058ac311d5218637e89668133111456180c501320682205c5090afe102c56180c4907f1424257895a8f8301942fe869f137e04cc19082fd057e2832342c10913d9127634389ec88ef063c14f86a10fc21b0c3438d69115e044423b82eb103626d40f08bc4853f063c14f86850dfa1a9424e86fd12ce1a9434388b3041e17cc3e089d111491f0637e868311c11a160c7829f0d421a1c46688c70d4a083c45c868513a222ba342c50b0842128c445429f853e1bf4352849d0dfa1a144b3877d8dfa1a94351869f116a24ec6638669092d1a162878bac893b259c45b4497801e005c00c87b0853f1a8446686ff1aa2206c14f88870bfa019424b89bb107e213224bc307123e213214fc9d90b1e1a9445c869f095217fc4db837317962c7443086430f81063e3428687053e044424b818f18b227b4409418f8d460a7c0c78cef031e0a7c08889b9093a063e3be86a50d461a7c0c788bd116222fc37d893b0dea19a42a58d5b13bb005c00780190035063e3be8497053e063c4ee881915bb27e444249dd89321a1437d86d9134b135454a418f853e125c0c786a30d0a27f440b418f831e0a7a24bc497053e04445c08aea892f0a7c24b89a502221a843438add10fe0bac184884513ba06f45618bc4934b0a7c24b89a502221a943518687170222f4458858f0bfe26244db866b00a228f41758309108a2f160ba874505392e0614f849716c3044456ec6851791269608886a10d0a2f244604497853e125c4d28adc95d71a1c5c088ba95bb10bc68349a5892e0a7c08889a51373209c46249a5892e12763be86fb053e126408886a50d0a1a1c34f8827116624ec37a86690a960bb454a8a8f09aa1b743278add002e003c3ce44978efa0a7c351849d117a22fc2c786fb134a1b642ff84d5092e21fa24ec77d053e126408886a50d462bac4dc8b61093a22125b0c6fb123e25b436c8d5b0c86141c00b800f00322bf43c08b1b840e2fda575c6a311921bec48f86d91092135451bc20714a526e63be829f0932044435286850d0e163c2ff89a5116e0dcc57682ed13aa07f410383390b6e212c326817d1711269637d891f12da1b646ad86430a0e0efc00b800f003208a419885b28efb0a7c08886a10efa209c463477d853e1a84460849902221a94351877d093a221a3bec9d9031f163c24c818e8e471df446444c5801e08a214fc4c50d0e0a7c4538723101e324c08488ad104e0bac37d88a9060e247c42047238d4622ac2fc86830e4622a410789a50b4622b431086fb0dba342449d85070cd22082391c6a31156127c2fc86a5114a1a0434f859b146e22b4575887b00ca0ff424e89b9071604341b887610e460d341e684e90d952bae2c785ff136e0dcc4c4823f15da05e40be87b5104224345224a378df624ec37a8d5b0cd2152c410477d917a324c40b429f8efa0a7c51b868115d6204c2b788ba95d717e464989a5102928de14f877d146e22ec57589a4946f0a7c3be86a3146e230c2f989a4946f1df424f829f098a1a942fc89a51166108451b8d7b110128de2fc89a50d4a22cc21084a51796357451b879c853f1df435286a30d3e0a7c6c686a50d461a7c64988111ace205a14fc6a50d461a7c14f8d8c9407005c00c87a893c30d841ad83bf10ab005c00c8330853f1df424f859b0d4a1a8c14f88b5084235ec4418355094a359214fc77d02a2163c14f849f0bf2166c35286a30d3e215407d810d1b060544340887d097a01941fe89b907160dc419c876108b21c8c6114855893a360c43e449d96c212744dc429f8b1e1a9465e8c8b133217fc1848971053e210a3bec4c510aa278445f88c50efa209c08488188efb061c46285f3041e1a9445b8421093e1a8c4648683104e03ec3be85a510960ce450188850c1a26e41b48aed0aea115a501c339030e129422c82810ae927863438d7d13c2204c50188ba93c335f458d85f9178a042441389e111012f1637d8683178a20542d1862112d92c6e6be86a31636230c52388169b0b005c00c800f0f512c6e6be869f1b0a10842528373129223e42fc81330a9635f46c28421093e1bec58d81c71b162f1440a85151431361635288111166291e084882690ab131435286a30d3e361c6c286a50d461a7c6c6849f10aa291a6c6c8bd1ace22c269ac515175b192436a4a478d4a1a8c34f8a47084234d440b81c71759362e57d8ad58cd224ea523c811180e21f242ac6a50d46054452388bd1162108442a850315a9291e35286a30d3e362c45a88170842129442a8109038e13545234d8b86aa1a1c2c789990bfe07f44b882ed0c86192407d810913362bea6c3c6a50d461a7c6be8d859192359c45b4d8388421a726bec6fb1215131635084c5115d)))) (q (q (q (ReplayFast.packedGroup 6 0x30f45be443d994610f26dac3f9155936ce03b81709b63174c1b4846493870da44e14daf86560cbc2de4dad89ba1b3a6d5cb610bca0dac37385c29b532f9c6d3c3bd030927a610589e88bbb160c2ee8b2293ff1ad44ff425180d209426d1c24902b536660878d9888e710a40a584728ef7146c3bd47858f0a284a6d0c2ad0b7d1dee32486da8e331c643bd4d9f8e8e0c3a6cec34710d1366602c815a96fb290c17584dd16f9353e5598d4f135d2cb65f38b2c9b2f0d1421f4d9389c60fec2b34d91966e238a6c6c51b1b17193c36d4d4984fa35240bc87b89b0f21a41744d7b8d8214b4376432d865a0ca442d89d50fd133be1e58cee9aeb127c54887f29ad307fc5a54d6783fa29d263cc125122d309632e8c24845b16441164c0d8846303220fc711083d316e62d881097bf2f7c60d43e38e4202c463c83e29abf17ac2d24a058bb22812241c531090632726aec423113e0a0436d864f15f5356657e8b31108d33161ac85b696071974662448f820a2c0a06fc48f01bd35265a785070a360a0400740cb89ce04546a280b10392159c065819091c3140c4704d45822a284421c84191a8d34e64f084569a1300e41b243b7876e0dba683c6b9176230ea677c3cf0b4d303e0698c0e998f0b7c1708118998b16fc3448b3c923b24740928332997b36742314b618bca0dac5b04c8b80fa321e1aa8605072d31f634682e896c3365c5b04c778826118262dc8171a0a202262cc1ab08c510b6269842c92cf25544b3461589da290a295c6150a56243a611c53108c530461e68c3e981f035c2b24b6d8a5a2db2602ccf510992eb6383873d04692d86230868f180a1702403c335100d1df655c877d05e52c6617a8b11857234e2587cc6504ad2b0e195832d10be14c42304aab89ce32b24f7c98f1085090e4e7824293cb0dac4044683808e012c233404d809a1a0a4f1c64b1549273e0fc82fc84870bf415c8242931f14c45c247eb89ce1faa1ffc1c907fd259e6a383e292ab0b8463b468187ce2c422b6c047009629543e543e39ab20ba21a9c5030a2a1104608869d077e003c00c8017066d037e19f820f01bd0bee35a8cc481bf169406f8b0f0b0a161c58c40df867e2aac4f24099823604843d840818b2e2552029c05301be1a8c04c82fb0ff5014e34f8bad00a6259c2a286fd0de9014e4b380530d420264340869f06a608f417f82f3028e02043fe87f90ada268a1a9c96706a6026434f83e30fc9259e1a986a501321a7c3fa882b060627fa029cbad1792014a4a5c147094e242460783328d0f12b44a54053975a0d4c35280990d3e1fd43f286fb05fe28c404089230fce1fe402987ed0c6608544f787f2881714544fa4067870a0e2c1b88d4500cd0d4e5d680990d4a0d4c37e840b08d70c046ba440b8dfa259c3fa435388160c0455c89e306a6051c1798b61045e17e434382eb01f6059c02a89cf04a90d4e3528353116e22c44f1868108d6267c452446b8d4a0d4c45b868113c61a1c5d689a31166163c458840b06022ae434f8c8b06ea2f3442182e90d9e07f4276846b1022263c14a81770e89278e20586a506a60c0455c8ac30d3e278a561c8b706160c24408884303b6274a205c0990d420d4c3fe856d0fee1a044d187f90816267c3f9440b8b1e0264352840b0fe915b618583090fc61f9c0be827d050205e413c8ac313ea05d43dc8973147a1d1414e856d0fe500f601e85b286a72eb41a98bc9860223c655c88f086a72f245d686fb01321a7c56a83531ab627d6007801913e92f265d686fb0d4a02643fa8301036b2ae40da498f93c2350424b446b8b1e11ac322823f0b6a0d8448387b09297051c1b9898f179617fc4db8a9915da109c0288241047e153c19a80c51296003a5dac04918f92d861808b61148d2eb635080990ffe1a9445c82fb828e1a7c6a14297847a0bea046c639011a0a5a2a5c54b0df12e060f181d302c603145b0c24105e52bae1b08abf844e16d2523c1e303a60312506c07902e12546111895092c3129c4b049f5802e1ee24f6c00f002e00643ce49bb9002316c40e49b98c9616d24aac23f0b9d0be617c8954812708940498040934321b44f0406d80da05c2341c07901890d4e2a586f481331a7c04c86830dfa0d4c06f85450de9020617f823d13ea248c040495b89322ed2449c5f7070911ae33485950ba5026604c869f0d061a8c1a982ff138e224c23588f18df606d2449c01100121ea2391c2a511e111ae39183ad85fe0be455f422d8c8616d206fc6a30d4a22d2029c2ff047a0bcc027814d125a271c02984210df635f45188ad50dea0c8c0f5854b08d6037c449826d0a2a003c116435381321a7c1d64053847a10842528bcb06e6180c029846f0b9e2bb42a585970e920d4c00748e18a2a2772445c17d13b920fe1e58384904f17dc2f588808f8310bc2b985748efb08ec062468381321a7c4ec83ad847a0eb224ec421094a357a23bc5150a0634a20c7c4290d3902663508099106a1a9441588610d420264416818f1926200424e882908ee20bc653881d050205e40be817504fa09e43c88b3f158603142b6c1270a2e352224ec099105a2d840c7447781321a8c41886a51056163c205c69f1b050d0e1b88384853f1bec6ad418f81321a8441a86a3106220cc37d8ad50d4a20ac34f86f50a96356c59f4099831e102c37e8099053e) (ReplayFast.packedGroup 6 0xc72534c5f1188d09d67098275044a29a43d44e138472384a6e0c09d1b8139de13c8a3c9ceb108425384529c3f387c705ce0b1bbf04346ef4a2b85d60bc434682071456212448f88c89ce70ce411640e3909202740714e718c5e32aa737c6bd09b21b2a736c8511b0939ae16382089cd300c40744e67816e02fc0f54e658a1e13fc6888d84939322f437f89c90db21b5c27f86471b09398e31989349cc313cc66a430d861a260272fce3f109139760e085629417139c5054dd5979a2122060c6210181353646483090616212440b8d0d83c21434673c27d1b8217b604e8dd48b531bfc36e439b85fe08e44be41778c422602037c5d50bf220c42ab806f073605da0fac3550a32332a0bbc07d0fb20c143bd8d8502f61ea40fa817712590e6e2fc883100fa17543ec86430b22264c2d7821d1b96046c18281db14d901be03e8359024208940378cc519ce34341cd84ad06f100ce2d48a03118617b41bd800f1336303419c8033007e1b6c2588621117a181c1fe8d4d057e31bc4188db9860609d2501cb3106c2266c00745a99b722cc45018c0d169e12c442488bd07fa35341638831060a16a26dcc37b06ca266c5018c4f8c361b6a2d5cc4f184d16a65988a030846266c60685ab06721b6c23d84b10b5222f41fe85f71a9a0afc13a80550715353636d86210bee19fa68ec123034109ee11182d505fe1f643258d1d1a9a270418d8a3d04f609dc6dc4aa595b62a921dbc46308c204dc1db4e5b8396017c2b380d704ad396628b834f1995395e30886949cab13945264b91880e2e42647c309040e323a729c0fd1b7537ce23f8df2991f18dc6474e078e0e30fc39e80651612094c15382368c0704444d78a530d92295a138c07d0c0609c26c8c5eb0222124c5298217040a381c1a2848f1b21275e2c789d6923b01f425383030d6e051c484893f123a05b26f5cc611bd636b44f94cc58c0a33120a0c429028211d2728c4ed1c7d357e09f8d42998733046614bb9883a106c5dc8cff1abd215637d86d886af0d5c1a788549c9f31e43028c8b132e08741994ddd86aa37742da45d78b06175c2d04e4d8c2e0efe1df8019001e005c198833508a11d7611b874186921d743a04cbd8d5232f2725c65f0466170a724c2cb04a9391e103824e88d311a41ba4e4598221692721c4c7121d390616582c3121d38fe31b830d0da138f63ad87789c7737fc3794e3984fa1f9a6cdc58f133223444cb821d1b3538de29884669c6b102c36c4a2d86c228b2719c6b105e938c60be89fa95a32b441ca440b8a06102a717cc610da213a44f94dd98cb23762678ccf10b6938b62f58d6099f300542cb837319f138ae3178c7c9c531934322801698fb31f43664e2787620ef43294e258946306a711c50b08a137ee1638dfa9c431ba437782a9182d387e6308c509c3b082c5844e1b8366053a2e0c6a506d617942e04e19841e095a60fc1a7183d385e2118db09c2b18bc4544e13843a09ba708c3db0ca9383e34c84569a5f0cac194884f1a5e21aa706c5170a0a2772705c86905d603f43854c73842e31ca704c4e309ae10d46f3454f8a9e1be2703c111194210ea616cc2d0b45381634487c49b2f138c6cb4e038c362f9a700c5df0b7d27364e686da95971bcc36c8acb1ab61b5c30b8db09b1b36346d84dff8c3a0aec3364db1877e36c26fec417087136c600b8db09bf717bc105824e9bf3206428888be9bef0fa46fa4b79834e2de26f7c88d1bdd37d61f38c1d111937ce3528c1c922713444894df18d622af44c289129bdf217c3e5890e9bd713bc6f54ded8c3a2f9a6f5c63f0da103c627780f09b5b1af46d64de9968e1ae444e4de7977616921b1c3630b5d0d7e1af8afa9bcb09f43d44de38e16378608b8ddf84260bc2385c70b10d2080c4d64487841e31ec2d24397890e240a071c84904fa370203fc355072e0e44071807f006200bc5eb4ddd83fa0bc26edcbe705f937662c485bc8bc317842f188229baf08bc55d4dd19ba2114a6eac1270341374e025804507110f661ec84589ba3114444b811f0661373e261841b08c131e61aa8605128231e45eb4cdb824a336a6e6c65d0bc216f26e5c03f0661372610188e280db04940364dc78d260ba26e2c11f024e1ee26e1c04b009217023a1c7430f35357e31d85a0865f0ca41978d5f10cd37060bc87a88b33187c0fd8598885b03e42164db1801e00643a4443d868a18c421e478587621e126b5c1171ad5354e23e8d529a8b1ac417c49e3843e278a295cb650a5534f63528db09a4f2ea46a24785816a349a2fac6b90f09037e2fa80de8edf2ae43b74b038d4e2c0a612c6a718492eee1978bba929710844a54b8186022e02691c6ab1a4526ee13e8d3c85f30c0c17c42978d6a0a5a049c3db137501be03780928d03012c3404991896626425edc4a517b535d6358869c94e718045394d1d8a0e2d3a684c1e31a3927162c989c499bb013c66e44738d6e11ca51dc5571ae9238628588e08a971abc2a540818d6a02021ecc3d91a11209e18185d5119e28ec4134dbf8bf21f926accd590ef6211a6dec1051b770b841754c458cf219f41e3840497d71ad417a47858d7e1b04345878496fb0bac622869309de2df45f589ae9b73005c3d4471980d21c642024db78c922bf265bc017001e32da4e4c50f1391328e194832f0b411e3e3c7853a96fb)) (q (ReplayFast.packedGroup 6 0xff464a88c910aa232c24185310aca0ffc0c581c107c60bac3468d4a814300cc467812b118632544648459181a0ce451285a7042a212436d86470c9e3612019c03311921c0440b80a1115604ac3ec89b908ae0d841ad8e51109209f41408e6c9373205c34d8423084a3944424827d05021ea46c289e1044e3502380c03311920284455889910d61f5c380835519961fec4dc8849061218dc7058e6f1c5d26e63ec897b9cee339a380c03311920284455812b0aae2264435888314c60ff44bd8701109125ee31b867f0cee0b0418487759cde30f44c086d109d21dac5c6470182f2339c13e81db145a1ea20cdc2231371058e52381631465022e2598c8a806704ac05088ab011620c459886db0c9236145018ccf13361ea41aa888300660e6a045c775102e022c5a78848811717e443587d7060e0b1c10382f111de095c084811302020b7c51f8a250e2a19fc04583fd00d1028605088310336205c38088c90eeb2cc43bd876d82fa3612380c89910d61f643eb8e55109209ec08887fb03b62f1213dc4910ed90286050819b102e1f6454282ff0aae0eb4358870112fa09ec3ba4937822e25ec01582f0814304ac217819b102e155c18282750336205c0ed812b0922015403e807300ee220c53183fd07160d040d0893711921dec5a780a0927f09ac2d649378922226443587d90fae1394328848f10920c242d5c70b1bd509d62d581db0fb2059c0b88143096e24b4302827483371244273819b10921d1e1838a2e8b571f6435b81471a1224fc5198a470292059c03987a88337139c2488a2f06163022095c19b0b561d1c2ea85f9119e298c418822305aa24dc0958b4580fa36e249bc7470bf220c42d588cf033622ac3ec8b4f1192065c32847478b56066c3a388cb126e205c45587d9050e065c6f281750df61d1414e88c8926f24dc418819b115612442d580fb09ce28443848dc8926f066c4558937102e04ac4bccaab1a9d24de3a388cb033622ac2d587d905aa065c32883210df623223a3c19b1156124407d8b370b562d1429888b50e8e364c49b89790ace139c40b8c09118630546b788310d6e0eb260ac89910d61f5c59c89e713e60d1c60a4c09969e23224bcc19b0b5622ac2488937168a14c445a80fb0ab2123c21c869312f12e3e6398b3892f3232414488ab169e230c2be87fb156622ac43587d70ff604ac529818718e6367a49bc8ab0922155c36f80fb0fb21b0c2728a890e0234ec6f24747968a25e40cd88ab092203ec59b85ab10d61f643eb81bd0aba24dc0e58747053a341c6044747833622ac24880fb168a156c21c8693126e2acc52981c7091e16ac144886b0fae23245a7830f118631cc3a349378b561fec49b819b1156124407d8b450ab610e434981bd0b562e3c65c82ed1b9323245a78d6e971f2b944184b4592f2066c02988ab092203ec59b85ab113221ac3eb8b5b168a2dec0e587fb050e072440b4b7b98761ba47108a130abe19f25a2c19b11561244029897901f62cdc44c886b0fae158c2b284e5080623245128dc892f3066c02988ab092203ec59b85ab113221ac3ec87d7034614d43a28b5b124a205c14381970ff60a740e18b7b11922e3c3768979169e1afc17688c318e627ca492c4e71cb916ae0cd88ab092203ec029889910d61f5c4248e791d062cdc52888c90df6232c51285ab124a1fec743853516b63a243b586bf16893a263b0836f1aa6353a743c7d710d6226449287fb0922014c59b8b991b9214c46a7c57d116924962488053166e24945cc8dc91d12198461d8b130162138c7438d4e9d1319dc33c8559141e3a1e1458a109b932d6c5b44b99814a2e625b4cc3b1c4219e2492c49100a62cdc0e1853516f6364c0ad8b8f0dda25e435f82ed124a37222d5c491166e226443587d707fa19fc33b85ab05820b243fd8b69038614d461345ab87fa124459b889910d61f5c33f8677057e0b1c16082c910620c145b485350b552da632d8b6909c630ea741c8cf033622ac42480fb14a2232459886db0c92361474383071d053a1e2488a0f09ce3a0e0be881694a313945284e8189ca292a73cc849033622ac73c88311caa39fa73cc19b115603ec3ec8e79150a04aa73fc6d9119139e624887d9060a023c40b830709ce283a52cc4ad14b13796095819702ea1d141904d3b86120c2c4248937902e0a1e08d81211bc9066e07d8e7f1092066c464863706123234175419b9d021fec73f884901f61b6c0cd81c7102e049c08f87a90c4205f41cd861b1b0a20c432482070bf2295c461419b9cfe212474087fb01f61b6c36c849f0fb2056c0aa805502660a1c1838817024e047c3d4817d0736186c0cb819b1b0a0a0c69d83d301d239e2143c8490db618841788ca5040e230c4188b3107360bfc49b82869d0339fc4248125023a1ea4091881701f61f646ca883106063a026cac3071b293a06499814302ba24b418d4e7f9cfe03d46f246158616185273fce7f102e10bc07d801d024a1fec64988c9169e1b6436d82810c42193c6c284c10846225c23d88c3038e014c44c886b0fae1bec46585eb02aa295c46d8d6f040a20c474082e31d0a2eec47186bf1d053a160998137116a1adc17f82f69d071a542d080ef187e0fb467f4e8185d62554346869107da238a73fc127023e379273ec5170a0a39ee1408d849cf305d40624e13860a) (ReplayFast.packedGroup 6 0x1bc5078117048a0dec1fe87d106c6019c19c822d04d20702033c38b14f2033403341c1833223240198193115613542488a2f102e141c28d8d850c8616441b1812b0ff6283c07d855704d609d20ccc193006613540cc8a4b1091066609587fb0fb209e45238ae4832704ac3fd8033032623241858309102e21240ed827d02ea13340bc87a903320f6c73d41998fb21d1407180330aae39f4151851d04f200c41e880e90189064e09587fb0066064c28d8515102e25e445541938066064c1838849050213346c241938066205c2838d850c36205c140884900661464455812b0ff6124426a8053091e183c44c886b0fae25b4465819300de06640e086c10a5a2db42b08d4b1692100c72141c18fae21ac44c812b0922066401984d50ed61d8439981c107fa1f4464e848303520dc40e680cd0711070643588990ed61d841b78d53116a04ac2be87fa83330e840cc406f80de298a0cccd9316b60fec31c81a90cfe2e6416087308327124444c87d71186233c10a86330b460f8c2d38117068a131c5dd412b833200cc09583a3075504ae0e088ab033200cc26a812b1192146440b81c7032507060cc803309aa18f20ccc03309aa226443587d703820e8c24f88551156294c21f81fd05c60ce40cc88170a0e146c6c2860f045a36444614199806613540cc81c110aa22ac529849f074610fc01581fd0da61f5c18381c71416236c42484030322022404882a30e3a0b54693883090ab00cc0e085190a2a140c40b8d85060e1c8e140884883831c8c0194199806606640e086d70e4723241858309025e205c4248e7d1155070601983db0c3636140cc81c111920c2c09788170a0a22aa0e0c03307b6186c6c284c9093e066426a88990746141c281881711560c1c0e38a0b14a6286c42487d102aa100c011891f03822f0c6b787228edb233c3cd470188060b2c33f419983320eae09588c88333066401984d50746127c50788ab05fe0bc428c88311ade28ac40b43a3821204441d541998066066446483a3115614542818d850dc3186c36b43a38dc2205c1d1803309aa124c51746e187460664464803309aa1464455863d8926044450743ab9156146440b43a3833223240a8803309aa155c1d18817060e071c424831f1cce127c2b185290383247c46788c300661b5c6ad8647164236146bb85031196070445543a38332232401984d50fb2146445583a31092023c51b8830874700cc28d85071b0a183c28c88ab09aa226443587d7123e230c52982e31b210666019812b0616205c0cc831e82570ed4455803309aa324c40b86d10c6e39f442440e384fa3702050c62f0141034e3ec830b0612205c42481db02ea1d1418d40a18b3620c46b78c7c806704ac01988c3119e028440b80d308f6127c242849b09221fec45a88831156257c66588c9067218bc63787011061034e07180d3144a2322071c0e31156034c46480530066233c0508817118604ac1d185a70b460ce4347899b08ae1a6421089010eda22d442a88cb0a62118c30d8b2c8747034c46480e3115600cc0508817118607f410a8d6f109220c416a8a010745034e01988cf1186034c317863d109239bc0508817113221ac3eb86e105ce35bc10b8205187a1b4441884e90756238c72987fa8dc300cc46788c301a618bc31e88491cde038c45580a1102e22643eb8d61185a168c01484e91776339c07e81db0ff5034e07188ab0066233c050881701a6230c3ec863d12f62122069c0e31156028440b88c901a635f446540d381c622ac0698033119e028440b88c30256289437083391336115c34c876d10921e6e10a8a568edb363432389008dc3014c44c886b0fae31bc2d38bc10b4220c410a8217040a1a2434788490dc20ff41c5867f0cee033c1558b0d184e2d2416646e180a621ac3eb8883144222d429883b707561fea069c0e3115600cc46780a1102e230c1e080d309d233bc464821510920e8e3b6890081a700cc4618631119e0fec33f867705560e8c07188ab0142205c09588990fae15842b381a901a61c4c3cd86670a621b8445a8af50d961084464895f08ae129419c83851105038e01988c3119e157407183e30142205c46481fd0066230c10a88491ade20c416a8a010db61db6323876c8e03076c182807d095a05c21f1cb3713ce0d1460a40e38066230c467855d1192028440b83e3025622643eb8111020a045c3fd81db0342131c07184331c1210dc1a28bbb144a168a071c8c3042a038a2aec4e50c5e28e41ffc4e51ce1028601988cf1186325446480a1115607041f1c855119507260588b8f121d0706248811509ce014c21c841313d6220c56988b5087a2cdc509889910d61f5c1f187fb095a0ffc0e081c916f630ec2ae867d0dd619dc154888e87ff158c29486b714dd0f8e248811509ce014c21c86931426123c0e38a531b2231cc59a865b18fe1baa050c12b0066230c4678c95119222643eb80a10ff6127c08481c702aa236c5128a570db21b6c10a8d6f042e1bec42488311196191c3278e85193e36145dd8c2b1335028609580331186233c64a88c900a6226443587d71cea22d424280a1060e1b6442486fb0db6232c323864f07fe361444184b3181902860958e75116a028425983e311050ffe1fe8af3090614c4275856507fe070461d8e210cf90f8e3eb886b113200cc4618053090a))) (q (q (ReplayFast.packedGroup 6 0x2a8c01945b18b6200ca300c999006517fe4db80328ba725240194241848200ca2e3c5c7006508fe11f803286e70dcc01945c58b8a00ca2e7c66b0065173633480328b2f165c019423d847a00ca2e5c6ad0065172635980328b57180401945958d6a00ca2c7c5ff006513762dc866c88d7174c019444f8b9a00ca1c3c5cb00650de62e7803286ef172401942878b72233a134c5950065038e2c7803281a716e41bc40bd8b72182205dc5b90c0d02ce2dc8376811f16e4305406f89ba37f2028c4e511bd013e12780cf04a5010e2f5867c802704345f4401189aa1d42004c051009e0bf435b87cd0d6a00cc34f8699009e014405d8ac10fc2004c00480111572023c0698151091a0bfc3d6806f02521e8408480430fba1bfc4d386d88087179c05e80bb01661edc3e180430e120c2c48c8a49159a0bac27084d509ea1a4422989f3095e198c60187bc80df02ec05980bd011e0a1c3ee806f0176023c14387dd0d6e013c0288ac102fa155435a803315720bfc3d685e70f9a034c246869f0fc2004c004801101c61ef41348c8f13161e343ea8351125d0a1e37f8d5084d3013c02880bb15821f8435c869f0d6a00cc35b87cd011e034c2468ab905fe1eb42f3817d0aaa038c3de804300260024008865d191e25ac3c68621172224ba071c7b700860dac0328389070e0fd41e18d790fba1ae459e84011c96376455640d381a62ae2047cab9011e034e18087a4811f004c004801100362ae435a803305fe1eb42f3808e81430c2470f408f8d6e1f34027805115821f8429884850d6a00cc3db87c3008632f4581898d011e04e415686bf0d821c9457f81cb0ac9023e028804f167a1f6435a82fc80df04bc2868918806711ac464806f089e232401988bd011e0c040f387d901c618dc2d5406f850e22ac01988bd0142143440b84d51192397c05084d5119201bc01988bd14921e6446540a1816a0a1c45588c900de034c01988bd011e079c1808143198205ac08e87a91266330c6a18699014209a2143c8c9006622f404781e70fb20a1c2d5c9d310910a1e01988bd011e079c069812f050e113c2d588cb00de33b22d5c6fd0a9215e2227c7d9125a1d144188c8f10910a1e01988bd011e079c3ec829d109218dc6478831060a038e0378033117a023c0f3898114fe232a037c033117a01bc4648d4d01c622aa037c033117a1bfc36c8033117a023c3ec8513102e0c1c03740d3811e00cc45e84ab096222d4455828701a6038c464844f09aa144c6568816889f39fc071c12f06120c2c42480e3102d034e143808f006622f425888ab03ce1f6437f88c90612034c2278848850f0a1c464846b806622f437f846b011d0a1e23d808f006622f425888ab126e12ac45a889910d61f5c09783a3102e0a1c0718848850f36f42d540e3806622f404781e7050e038c0d043e38e86199a1d5c2eb022e04142d543a389e611fc517435d89c230f41d142758de61bd4522801512250666092835c811f023c0cc88ab04ea0eaa134c8d1118506660cc88c90ff61264088808f006622f43ec843b102e07841f1884904d2113e18a829c87c7066446487fb011e0c244d7820707570bfc41842698ff600cc45e811109320664464843b102e0784097842f0fb2038c1344199806622f437f86d9006622f43fd86ff0332230c08883ab0dae2124310876c833300cc73288bc811f1fec1f188ab093204440478831006622f43ec8199119210ec40b81e1191e2f1442441998ff60f8c45584990222023c4188033117a1bfc0cc8d6f19be2842225c5f31422253c52b443b86162f1a1f1c08f106209d601988bd04ea23242858033117a1bfc36c43ab8066272213ac033117a226443587d70d8635346478c3d109209d440b84e1074702e44b389f284eb00cc68688bc811f023c3fd87d904ea0424542881684eb023c18f87fb006622f43ec81bd11d628cc53581330d6e22d42468154811f023c01988bd0dfe1bf44648d4d11961ae46ea8033117a1f6416a831b04f223aa047c033117a1f64455808f0dfe1bf446488cb1356205c0f08651109209ae1848cec811f22ac135808f03322322047c7fb0932044444c886b0fae023c5be426b84d6230c3fd8499022200cc45e80530dfe1bf446488cf119618bc3018a7b0d72314c21d82e30b3a10c434a426b91861fec08888cf063a0b5442486330f35023e3ec830b011e205a134cde50341066601988bd1cca1b620c9c07d028e29645198a4682571ac437d86f48067014c01988310bf2064c09587fb0602066442482c711de081c1278693045e15f41798e33116a04cc46581c1890a308a0ccc7d900cd0336180831b057e1d140a18167142a0bca037c84900cf09e452389d28067064c01984d50332232403388c3019a22ac4678491145e205c03785070a361c8c6c240cd8332232401985030a2a361403388c30326233c391806f91da085473140678332232401980670a0614546c286431a26220c1fe8591032604ac3fd84d514c61f4424d81bd060a01bc02a838b067224fc116406f8a0614546c2806f045a07f410e822505e21ea407d8a6c80df112c227817080cf06644648193006613544558491145e205c283851b1b0a190c2c88067110618144c985af067207f46e3843680cf00cc0cc88c9032622ac26a8491145e205c283851b1b0a1644321812b0ff6) (ReplayFast.packedGroup 6 0x109401b84b319b611a201bc365084a1a6401b8459024a11a201bc42111b2103c43f84250d3211140b1846911620c140398167028623b42a8812b1182264c336823d10b200dc5624469860a271c00d4365860a114422b811d024a057c499801a843712cc496419980a60ecc10d869b0d3210942108365075e06640928073096621fc234847b11620c140b181670286154409588c1132619b411e80b70cde11aa1b2c305138d09c63198ca484db245c0b7421b860a114422b815f023a049449983ae818722fc027891d018620b414088e10db62d3c32789dd084609b4110821b003623d408e84b31a0509b6061882d08461b6c3278621169e0c1416a826d1336114408e812511aa006a136c8bb0672175c11e827104da01cc1b2491d809e22fc14088e1018620b45a788bb0db2281c17f87dd1bae25f246ac2ff047209b4137838f017621e62cb85950d391cd607d899a839f247405989088187030c14088e10db5030e2fc86210c96191c32788bb13ba083c63787c506721a4443c899a809f1cd441680c3114e1264088804f117e17e40e788d51299073e39a882d009e073c45f494d929a284246ac62116fe22ec32586430c9221144ee88179b2a1de60be88128e6b013c177c2ff05230c7c124c31d05661ca2061c04f114e22fc3fb80c3105a0c1470988ed05a623ac124829702860bcc14882ef11810a4649d84dd102e338436a4249860a23540048aa08187013c45f80c3039f083c10388bb123e2112061c7f7117e030c5e488c081871fdc12488a6809f22fc50380c3114e013c3fb81cf04930924148857d11a90a463fb81151026076c08a881301f617e402987cf0602019c2be829502ea211445882bf0566031447480c701b608bc0d0803309aa19744c982311ad61ddc62242498bf2229c02987cf10c60bb418080670afa211445888d5058e3654474891504ae204c1178025052a05d401988690566031432e89930ef2031c62241cf8fee081c4cc404f914e126408888bf140e030c2fc8291062a013c0e781fd041e081c45d88450c960a045a782a307ba13344ee41cf8cba126408885f900a61f3c4488a5305da1a343488693156a2cf42df8b5916f20ab45a683110e4a1d340e2875909f1013e24c811100a61f3c431804f045e2524099815502ae017c124805914a60bb44d78869031a1a3439a8b49039d013e2ca8499022217e44748845050225e4027827d136d013e2fc8053049e0bb4027825305861a3416f82e100b22ba45bc81ad0dd926de0fe820f1176192c5a782a3134f0f7445149798bf223a44228111137e21fc4bc81fd041e22ec325863c92f3044424c815700be05542fc80530f9e2244529824f05da26bc0c682c30d1a2d2438f48e9858e391a148c151048a25f4117879b0b2a342c17b813302aa06f418d876f057e391c42240c3917e281c453882d12f20bfc3fb8053152204440618155037a0c6c4be87dd04b2098411785df0521030e029813305fe0bdc17987dd0d6e08bc2ef865d1606030c45842918cba2aec2df88e911750a2e148828b0cf125e645f8a0712f20c1445380530afa22c446a899310fe01f4177899504e6181445d8cf51333019c4224995860a23b44a8c14305e50bbe02983050afa22c44c9887f00fa105432e85df117e08bc11d8abb0b7e2c0c48b88bb0b0216243028951108a26545b9830705dd265618280fb022a059c409814311da0a52177c69105de07f447449938cba177c1b58c3507e525e611e897893130c6c4bdc17511d925e6182803292e7050c06242b58572245a072c31d063e0ad40d980e50189257e18f831d03a61d124a9c595199a376a4a4c59505f924fe21085c90d39064e06281b1063500260048192819b002406640678012019a0b1c00902c524e60048e7690d70024435435780120d5a497c0091b9524b60048e4e8ca3002432849238012374248cc00918f1201e0048806852f002414b49178012291a3d4c0090f5123b6004892c8e53002439440e180120382475c0091509237e0048a3c919f00245fa466d801219b23a4c0090e91214600488508e8b00243a2433180120cc219bc009066d0ee600483b89197002449c43bb80120eea19ac00906690ebe00483ae90e3002443848c98012274a14ec00905391da60048768918700244b948bd8012245a062c009018922d62858e248f0b00241e883db013a05d43a282a304f21e14062472b808e1caa455c5351692158a44dc4a508dd22660848b92911f0b1c33c43f38cba0fcc69145b980121ee4198833508f6126456c8e230f69028635c80a0856f16e415b45998b721662441c5b91bfd00ce5f5803290d7366c019485593ae00ca424c5b91c7509c61388032906333e401948178b722c823fdc5b91a5d1f8669e80328fbb27fc01947d997e600ca3ebca7100651f5651a80328f9b16e462d47c38b722c621a9c3530065090e2dc82428f7b2f6c01942fb85f600ca14bc29700651a1e34380328f6f16e44ec47ad95aa00ca3d4cb8100651e96539803281030204019479b8b722c423ccca9900651db644d80328e87248c019438d871a00ca399cc3900651c8e62180328e13262401946b5963a00ca359c95300651ab661480328d3f2ca4019466d932a00ca335cbcb006519a654980328c7b2e7c019460b966600ca304caed0065181e55880328c07)) (q (ReplayFast.packedGroup 6 0x13945d544358bfa0fa41f583e50cee15845ae894e849b0dec2fe805307ca0f9c34287ef0eae0e241c2805500ba05a44448df7083a006c1f483eb168e1584346843517fa0934176441d87d60f9420e86770dfe23fa20ec053031b37a443088a082d3014c19c8853073a1efc1f483e7085e1e0c45087d5003612c439d846108ce1a4c20e813302d2083c0ff818c82d30bb407d81688fab014c1f483e70faa223423084130d260fa41f2856116ca13540c5880b0246115a3eac4a7183613545d5478387d20f9c1f280531bd21e0c00d8b470ac22d94346868b03161184405896111191e0e1f483e7096222d4285888d18ee11423abc05307ca0f9c34287ef06f6086423d849b0912125400d888d11121724210873b114237a428588f5112e1f543b8473b911a10842a2814710e11a162fe84a1176506365ff834c831706340c582ea8433214c1ce87bf07d20f9c1f28053102e1a4434785830b161a1400d886310ee1794413849b111a0e141c48025043221141a687570eb628fc3c183a5073a0fa41f2856116ca13ec0c689548433009419c849b073a0fa41f2856109aa1394444834d0842306c3af8457094e1cec07d87ef05d60bb403283090431218e4318889108b1a1400d8491108a0fac1f285df175619dc26a84e50c42222e44e8b5d0da9218e42288a1102e160c44a858107d60f941aa85df0cfa19dc3108d150b6a2094163883d044e087c3b884251ae91a162ef88451142205c2c188950b161a441f583e707ca014c37e88630fde170c445883d1962227433e82bf11ba1a14405488b90a602bc3df887f11de0ba47298213175921fe1848307113a3544405486383ce211445086fd0a49211640b868907d20fac416c0530dd1205e02985df102d209e2448194902f0f9c1f585bc90270fdc27485668047394c24f8053113204240e382eb02b60bc434682df00461f3c395853112ba31946a587248f9f2de466b477986aa12cc45e435d8d6e03cc17e89c308e90b5e00a800d02510ad61078976806f18bc70286ca8037006c15a803705ae0c2c409827d06ba1de449c85ec86bb0ad401b82d70616204c40b801a85af211441680371122218c3e782d706ba204a16bc2b512720b5a3fbc48b18610b5e00d82b5104e1fda14dcacd1a8e045c6c3401b806e229c00d8a5d1025006e15a82d70036082443f401b856a09f40bc801b04f20a0449c80370d860a6c445817d15190b5e15a827d02f2006c15a803b013a24e40d0878505ad222e15a809d034200bc0ba817d018a25944ee487f856a0a8c4e082b504fa0274718801a85af0ad4140888a859f0b5c16780c490b3245c11d89cb1465211615a8859108a06c413c80c4908b0ad417f82d5063a1f741408845016e21fc460896909ba03dc6f8487f806e1b0c5534859856a0b54424c2ff0635211642289390569211601b82b504fa0b5414e88a702f2006c413c5ed102f0a0470647f7856a09f43bcc1790035175e3588848880b0f0c1a48e3d080917060f18db28887078c33642b5908a0ad422143f98612251a15ac5d7006e211415a83f9047a0c0c71942b58bae17044228037061218dc647882d06021ac44e380370da238cc1d68d451abe0ad4409801b09e6229c259806c8b83175c01b8845061221fc18086370afa22c436686890b8208bc719476d991a23ba2ebc7f7006e2114184889110c61f3c31b8c8f105a382c42b89811026230435883ac87570c241d5408b86aa01f448c808b043a089406988cb0842047422a44698b260cda221c0370c6e0c244c088c087f3323c416435786aa2f5c22184568627038c34e420982ea1d120a0c30b09e61b42061c3730281013e25285d2806f22fc02780c3006e140c36d884506ae082441683b1077a194c21183f90625112635b869c8627014c30382ff05de281c5f383130afa25f21fcc4230a061814468835515ce12cc4cd80fb05e207f44a082ff0d2e342a104c8450a060ef41d88d19041221fc36d8621058e17e410384c10f9e218c44882570cf219fc02e83f90db2281c32d89f310d20ba41abc3070ef108261aa899b01f6205a01bc0c3009e22fc01b8845041220b41ab844910261fdc0848845060e0bfc02982f105de085450388bb0fba25f45f383130c36344a224c2ff1202380c4be435785fe1adc1ab83ad10250d5e35b818712ea1e7c0c24209852e0b1c2fc82070fee1f3c4318891140e2c2443f88e904ae0824117805f06ae165435b8231046619744588ad70cf2239465e86390c4e2ab21abc2fd199a03dc21084a515c2359434e89010c320d5a039c22f11d100de06188bf009e00dc416884500e60a5e36b86d90c362382039c5f90602014c50388e9045e15f41798033036e04fc67a8313030a07d445d4037908a00dc19c807313c2073c45d4073806e0ce4182884500e60a5c22488bb104e2512224c595047a181c212876c839f08544904073806e21140e78072862722c443f88d91325073e0298313088e073c06988b1060a1644045887f11b21a74358899311810c4e19c88bb042a24a2039c6db0c8633d445d403780e600da0aec6431a2501ce1828073089a058c18d831311d901ce0398455023a04940ae801a86cb01dc0b7415d860a24cc0a1815d033323b418d4073860a1a64220844900e605c403b82f880e71a640f182f8806f014c0cc83650d32) (ReplayFast.packedGroup 6 0x155e2ab86d89177108c27e88d0916b142427e8d28916304246ca48a196621dec00b40bf830a02fc66c48538b92108442943c9869202463ad84ac80bb2f64035401f803e0f24048402380ba008a15ac05d05690eae02e83aa8eeb01743ba427b80ba09ea050c05d0141072602e81c8913b01745dc489580ba2ed2449c05d1c5d223602e8dea911301745a0487780ba390242bc05d1c4120f602e8e08904b017447147ef80ba379a2fac05d0be91e6602e8c168f1301745dd472580ba1c92398c05d0e61032e02e80ca8ee7017465042cd80ba0b323b8c05d19fd1dae02e89768e77017460c473980ba3142393c05d18911c8602e88e48e3f0174393471380ba2e2a386c05d16251c1602e871e8d0f017448744f780ba13da32fc05d1685182602e87048be3017438645a980ba1daa2a3c05d0ee5133e02e8712898b017439044ad80ba27ca058c05d016112a602e8738884f017442b441d89ce28421f5c00b002a08a21f4c5f710450f9e37f87be87cb1bfc36e428f87fa197461b828f0cf90e9e05f8aee874b061c094439d8c4230da1ccc01909890c9620683928433133c34e418d89a61a720a2c65f058219f2057c05d0f121e1c3b1876b06da3762056c49109ca2a2202ec21900ba0632053c37309520e4202ec77100ba20941d383a5073a02bc05680a707321d0c6f7405d864a224c1d380a7015e02b41ce83a5028a1fbc1cc8def06e6172402e88890932163c192889d07d60f9430485f90e7619dc25485450c4211bc692842706a216a21ccc05d083a22220a2c05d11120fa41f381451be622320a2c05d1112163c1b985ff01c61c2415e81450be212b42a380c5009a10341cc45f1864a227427285f0828b12b41b98325113a017444483e907ca1e640a280c5009a0e6420684e50922158202ec05300ba06360c6889480bb0c9444e83e907d6017467e88a080bb017443b8219107a0e9c1d2839d015e02b405388b1090a127c6f786870fdd22c602e88770432038c1f483e711621354573888d08c2104c6ba48b1975620f2449c89311410636192889d07d60f94317818c914f079c0b5484588422f7a41ec325113a0e9c1d2839d015e02b4053805d043221dc25788a7174a17e42f588251736211430084d50a1a088c58f8e3f1079229e02e887704320c9444e83a7074a0e7405780ad014e18843178b9b1137163c0718970912722741f483eb0d7220b2429c37311351efe28786dc8ee3017443b441d87d20f9c6f9432590a60e941ce80ad014e1efc1f48053083a1dc4412832516ba1bfc2f885f909aa28944454891896a079c2bf4325883a20943b883eb07ca17e433b867d0c420afc163883d123e1b7444a84d5041e17c452987ef03ce0c04192488b974a2da243fc6a71b5521c63538b6090d71a9c4c940df80ba037a413c6ab104d218e0248bac87470c2c1d148618512357242cc30510b1022e259808a832b1aac0ca48458b5621aa40bc1db1a391f562f18e4a8d531aa471b47838d4e37322e0c3050b81030e25680c280130c0400445778966336a2abc50b18d912de2ab84b6897f155c25f44b98aae12e20f5c55703d5148e2ab85228a3f155c28f451d8aae147225ec557097910462ab8410881f155c20745538aae154a2a8c5570aa1006e2bb801a8af715ec00d45798af2006a2bfc57f003507960f2801a83d307a400d41d583aa006a0ebc1d7003515062a0801a8a03140400d44ff89fe006a27ec4fd0035079e0f3801a8947128c00d44ab8956006a254c4a9003512d625a801a8ae315c400d440d881a006a2b5c56b003515a62b4801a8a8f151c00d45498a92006a2a1c543003515162a2801a8a13142400d45118a22006a287c50f0035101e203801a8a1b143400d41df83be006a289c513003512c6258801a8a17142c00d46fd8dfa006a0f0c1e100351bfe37f801a895f12bc00d477191121074412805d10ee08641f583e50ee2163c44a80430f060b1c28a8503107a0a042d4477180ba21dc10c877104d2202c44a87d50f05202e32189708fab142c00d84d500ba21dc10c8bab093e12143f787bd11191dc63b888950f06145428185a88f071b6420e88250be6214c1d2839d015e02b43df83e516ba28945574771883a017443b821901c61d5c300835512e216a44cd864b084600ec43c82288eaf192433445f189222eaa2d4c019002e003c3b8441d8432066e11e82ff006506362f5867682d317241b9837880bb05a400d805d104a06343f7819b113a250c41e85a9111212542fb821907ce0f9420e86210c6622542d5838506721aca0cdc169003606343f781e70b52222402e8825083a194431b883c831b16a4444849502d2006c1f480531bea063410c85a9111212541f283e70bee0e1419f889501c60ce408881690036017441286ff03361f5c41e81fd10fe0bc22d4c5a90c4210722d4c5f702d2006c02e882504322e942f88895086a20f431b85a88be318bc2d4c89d0a1616a221ac22310a905a6029816909360fa41f2841d0c4237a4126c80d0ac105a624d83e707ca05a419c889282d301744128219049a05a444a441d8bee2e92126c49b07d20fac1f285f10ac219dc26a86210c5e222a0b4c5ab01c60fac1f285ad0c4217dc33b405d86f60f9c1f280530bfa1a143f7875707120e1402a805d02d222246fb841d0036093421a889d0e77))))) (q (q (q (ReplayFast.packedGroup 6 0x66c0b3825f04da00f40cd82f90f69097e181813f05e5059e01e825d0606059c169825f04c238cc3c943658606296c191855103cd097e1698167033602cc484825f007a0d9417c87b086cb066c01e825d060612241f942f9843a02ea169c19b007a09b611280ba84c7079c258817084bf00f443d816704c21e04112825e84c300f410e825e82cf04fc08e816684bf02ec0cd425b946609b20b3c3031466245c0b34239807a0c0c12d82f281c31f3440d407d8d1216fa01ec03d07e20b4c42c407786060c8c64088ec807b00f412f823b122e038403e8077047222e2070c303028e0d9407042398606325c6a2407780fa00f412f823b122e0c0c03b84ab060625a44b0816e80ef01f40cd86a3007a097c11d8261122e08e4117830306f6179424484b7026625a40b78cc100ee098c3c982f9023a22bc69b8921118d12de244836b0bca1a8c5de407d84be08ec25b86df033600f412f823b04c2245c11c822f060605bc660807d00ee098c17c887f0f02047469b89c090ff0c0c43f819b121f1a8c2f2890e90ff21fc01e825f0476245c1818947190206624a3c30300fa01dc070887c90ff1b7c0cd803d04be08ec1308917047208bc181837b10fe05bc660807704c6038417c87b10d2e047457889ca90ff097c11d84b7922e0c0c255c1430331098648b83030b8225cc0b5425f860626544a3411b890a14c465e409990e21bfa01ec16306060c6c04c86ff096212d437e84ab02c611ec0cd830311da0b6c4ca814305f208bc130825f02ce21fc34b80fb023600f469b411b833627044e58c711386231a04cc16303360c0c04c89d311da0b6c4ca81431a8a038411c825f02ce12dc09280b3121226e204cc19b0012034c259807d02c611ec18189d3057e23b416d899502863514117823904c2059c07d811b1172229404c85df0cba204456884e713bd046e0cd85df0235274e0b18ae282372724457811b13a5272e4e588b893a72aac40d49cd9392272e55d88b2939314c458149c383360c0c43549b9823a26e24e0c8811576221a4dcc7b10f0221c43c949b58992154245ac8b5100d21fe290847b12d20bcc541822f096222bc456887b114a1ae443f8ab4933322b409287c892ef3014463494790b20c6a487c36b0912243a39ac73505e1246643185be86af18141ab48b5844a0d8467841d583ca0754062488d884a0cd23c5c91911191b8e6d8851b13990d7e20680c48533149c2a3416585b21d14168827d02ca060414c82810f420d7c56340218042095a309c61306de2f443b086bf0b51184e371869508ee184a3c2c7e31c723712309c61306de1c563b184ac85a70b4c48b46d3896623422ddc53108c2035464e8680817f005c00c80be81ab03542b143a38a6212141d18b0e88ef14c434784610d1216ec5e840d581aa1582227c657089d0e8e2988c0e872b0bfc37f83f103ae23b418e422b8be21e2a0f4c6090e290376361830b136a065c40d40d981ba03641ca416582fe0312015c015001600ac0cb881b0502059434c86b71172214407a8d291b1623344b883a3118e34e4457416585020054005802b02ca23345a7827910a205fc07b80c51a521d1417b809b0c9e0bfc11582a282cb065c40d816503d2079c46441e9832e206c1858281002a002c3ff810901ee0bdc17f883505e207f410788c710a205fc6948e290e8a0a8c13c809b0189059607b8d43128d00ae0cb81650da600ac4578281116a11dc466881b04f205fc0628c9303d226e2369c27d0f2505960b28477119a065c40d82270da51ca616c8095054505962668477119a00ac457819710360a0445a8d2907b60f541ee82a304fa1d14394817f0f262a0c649831f12ee1ffc4638125160a01040b284548da725c44634477805622bc1408476805713540cb881b0f0a27044cc8a070da600ac41a82d505020a8c1ee84cd1a5100ae248811510e61f7c12285f912360ce4508848f087200ac10781ff118e1c442da85b70ebe038c047837b06962fbc1fd83cd048e19fa4ccc999032e206c26a89c1022a247c4af88c70ffe12645188835041e28424ccc9c11386281c4cc49c3832e270421789c91ab6270a4e4c1970f0a270421786d3062a0a8c1ee89c3899a147a4e0c12f119926e646487fe936f045450849998a1e13fc6988d288f0b07f426a8a5300ce1ffa0cbc28104121e140cb899902fa34a24ccc27d013e05e40ba8793007600bc151827907a603a406247858f0a24e44dd478582fa34a413e81790f0a1e4a4c9c309076925e602f8e4892ef23344b8c7df12cb18bc4a78205042e17ac0a0c30b0d9a1a3434486bb0d7a0bac2d086d1028204041e58771187d258603e8886929f0c2c71541e983ba07a448b881b128f324c3ff494588ee2d3a4a1c29512f924ce3028940925b2cc469440e18d6e29ac070492186d6160c19f85bd17ca176a48ec02b00520bc248ccdbd1bc5046e090811b0f251c3629a852d161a18c4386490f8cba304c25d85c291ff038c584887b0b1e2396127822f070d015e165805704ad238e2f28c0291c318dc33c430d8c6e0c3246ec4ff0a1e2082438c4890a6221c246cc22f06d211aa202c5eb0c66082c16382570b4e19fc63580250702101246ac37506ed1dfe0eb81e9018913ee27d86090efd232e0f0832091831abc2a286f48e5309e439448bf891a229245ec6390b51) (q (ReplayFast.packedGroup 6 0x35c16641198822014c42681190cba0fcc1178e030b8616fc2c0869d0842210c1b5883b06aa34543cd43f38cba104441b87af05ea0bf417f8301103a07ec31a842710063334210814b1a4221b43c68361024e115c28b88a283f71ae4029896a82332134071869d127e046417f8301103a1f9c0fd8263999a0bf20fdc42501c608bc11f8e030f1a0d842da8d2503fa163c129806510750466071893f10861a74212841300a60bd417b87dd045e08fc099881d0f1a0d840e08e030b6a34940fe803b0062163c1298263107601943f340ed908205bc42680ed02321a642ca86b703f50be637f829683f7210c2ef88370f5e062426a850b090a14c44e4898d0ac6035415681a70e49062632e85df0db61b6431086ff12de19e44698531131a2f4406b83fb055232f40d587988233046440182f90db61b6459882590dfe2f9c0c682f505fa07ec66e8301026611ec44c87e68233166c28c817d1ab103b6420816f109a014c41b87af108e17ac1f9881d151e062421981870a32242c48086ff0c422a2c2d182010b4e160434886890d1e0ce417680fb0052116449f847b108614c41d184631a9603b43908118886717ac17c86db0c42186c54585a317ce160417a82fd127e0c0466642f99006135428585150a062bf430f869d084a10846d38843036e12142988d430ac6071c3f341898bd605bc4268b391082014c3d785950d6e19744948a8b185e160c42183cd0c42238c17c89010db6200c285848517a22f8c0c48b2687e7211c2f5805300120bfc3f383f30b2a1adc32e884306ca12341798133197a14c41ca43f385fe211c1d6c7dd1bae0bd20b7c16f0d620bfc00487e7075a25a421988031096324c37e88c1199905be0b786b1106e1ebc40e843310960fcc57e817d1006112618580b9084d10ce37d8aca87e7210435883f310da2a3c42383bd103a17e441b87af131618bc15a8c6f006e1eb42e6880307961bf437c8175036a15442be87e687e70ef435884210c3a24ec37c86fd04bf06e42a8416f8d6221040b7829f1096097c00483ad0fce324c401425f90820a7c425816f07820ecc1d886b1106e1ebc40e84271006145c5f382f505fa0c040f28133199a10840da89e115ce115c41d80fb137d06d640e87af108e2a3c317825e82df0f041d986fd07e6211c69a884b0d621bf437a8549106e1ebc0b7881d036a109c40141b58dfa24ec46088cb056e06d41808952884f0c2c2708967187a12b20b7c6b105fe29ac476816e882317e42ef819b10390fce37e893b0cae20dc3d785eb07e6212c3178679057e232c401830b0ed6109c4aa8c7287e71bf414b4365845e2aa411e433b8946306a192c4210d6e128c34e8593124507be729886305be07ba17cc2e918ea311c16f82e1123a3042008c0fb002109ce2c9893284d31654134426d908204bc42584d500a620dc3d782731006141c28d851315fa124430782f90fce00245e4881d109a09b408b8365064a211c54785f3086610dc1a28302864b1354097884b1006141c28d8afd0a2612442c8832506720cea192c12f1096200c283851b15fa09642c887af00a61354289849105f21f9c5e4884d06ca00241368117103a183c11685ad03fa0c9419dca79086e210c2098448864b17e4192833b07f60f3441d896f0b1d0d9629686c116da352c06a88ab0e610c9641b87af060712b42a388690e960c3c17442f98922123c30788370f5e04445298b37087e07f419c822d108e365c63984ac84e7210426a8187022a09cc2488ad3108613342be86b70a3e1f9c1d98b2d113109ce097884b09aa143c27f8afd04e60b4e24c847f0fce15f44214273822a0e54136ca11087e07f47398a8e84cb0dcc2e9826511f109a6134869c84cf0ce453a42658376154a12fcca90bde097c3e285a7040230fc348801284c31ae4675425f8c5e17ec654820118de2ce4737877084b7047c09383ae84b3190c6db424792f21c1211cc48b06d6373c23281950b5204e429e4221848e19e20fbc41508fa14c434f41e586021f9c64787fc833312c4453416f8dfa1dfc19141678d3210942108e1b05ed058e18d831d15061dfa013c4db004d05863248643002d01de062804d03ca0c940b7836919f500f6489803c807f0b7c49b8702807b220c55e4009807a002413283030472058418d4009860600fc004814705e5002601f830312a223b4004803d00ee096c099813f02c612440b3819901f600ec1dc87b1082a263c50b87930f921bec1b2419982ce00240b1807704b604fc181803d02e2076c0cc82250f622aac3d0419980ee1704181817103b600f412d813f02ce24bc0b1819b01a600fc4a888ed04e602ec1c98411076206120b3c1f70079058e03b8009007e0c0c4a888ed007a079c0b8825b027e10bc14a8a6480ef058c01f830312a2066201fc303007a08ec48b8d168013002401e803f04b2265201fc931122e2b8a004c19b007a0c0c133816700121814069803f044212cc64c825f072601dc13081e315c5098620883af07a2288c4e340778336002406984b307260c0c64c81e7080e01dc2b88a23138e0eec1dc83be84b70c0c12d425f8606326401e81f7125d08860b38605044222a212ec5550035088601e81fd03362a2c3198067108100fe069803f0076088412e84b30aee098c2e0839307a2104212ec8a919ea21020b3c03d04ba) (ReplayFast.packedGroup 6 0x348435b818910f90ec6093811f0f0205f400c41f583ea22021c6c009104507d66be8887121608543198a8b0a420994411416780e60be40b381f500e50d3e164898683eb01e40fa85d3120107d628c8b3103ea165470b831283eb0d5419a811f024e03ec28c8ae700a62cc46be85df03ea0bb43488dc302fa0efc00c84971a52111419381888407087413941f583ea2404310811f024e14645738d7d040e084c10188d70bbe03ec029834f1586197433c828b05820bac34882e112310d3e2e0879282cf01cc72c834f12160e340b38127023e0ebc6be890107361dec310807919ea231c41782c71209059e1d983b10a32115c34c86e3062e059a1c6cd7d069e396424e83b30a32165c22c84570d361a64480897f17ce0e322cbc127023e0ebc2ca8ccd139d01ce126807900e6182c47580790b2e22a4414861f115e17bc16386330cf2195c49d461f915201e4290c5ef058e18cc29084048c17165c67a88a880e701cc4548cf50df622bc37f85eb0c66099441482c70a43082c6fd82010cf219fc12b85a70cc20fec012875c80e721ec132807287af18e433b40738df622bc35086ff0f8e216c41482c70bf20f5c039860b11d219e433e822f0466189c31c8403161a1cec374872512fa148434581ab03822292305c5f90a5f23a4117803280e717e432b865d0b1e038c2ca8073070d0f5e41485f9058e1bec45783d70cae197418085950fe6081c47f43d7905217e416386790cfa188436d84d510521bec45786ff07ae229420186390c4e17e416386a10f8e216c18087f31476081c127822f0bfe19c411882330a8e1cec57f836716f10f5e31385f90d421f1c42d84850a620c043f988e9072e19c437781c30a5d093603c83d70ae209322fdc2c71255093612688288703082c1bd82c70c6633d43068a270b1a0e0430545978db21dec6888c688703195c1c0867a849b0b1c12685fd0db21b5c2898621149d09362fe82070f8e216c37d86ff115e126c16383fd04ae2ff433f8063055e196c3108639161a09322b8c8eb04cb0bfc13289888aaf115c2b8845887af155c2cb890106f614641eb85d316620cd40be89e087bf1adc69043358a32280c598899b08ae228400c833487af14641eb83df10ca116440b85708ba7186c3294597823e049c0918d7d0aae14641bd8597066a1e4c19b8923097a24043108c37127d165e0918d7d0aae01e448086210bee0ff41bd867f0cee0b1c32b85c1186e165c11f859508d6360c1ba45c1873620d22c6c2150b4d155e0c386ff0aad15e659b88248ae3108425e455585ce03f461685a309d21e220b8c4b503ce05c229ec1c70fa114be1568afe89df075c3b4831c89a7134412f435f8efe15e42bf854906bd12de347889c895717240b7448b8c5e17ac62686cc887710842518452884f12bc45d44118bbe244218cc349005200940ad42d3838614ba15cc0e30caa16d212ec5f71a5907e62e5837681db1aec073c6bd0959035e33c80d70ced03960fe81b480f320dc3d780ed01ca01e417f8301103a1f9c08881f9109601bc073829104ba13bc5b1429182222b343648a5301fe351a073c0ed01ca01e418087e70222014c0fc884b00de0bfc40e80e7106e1ebc65584ef09ca1bf442685f903f6260435c8b7f084e196c33084ad0e7e0964136c2df05c621a411b8b0684b3014c17681ff1a8e163456741f980f203b4217826d05fe207418080e701ca014c3f381110f5e1bfc37d884d0bf207e45bf88470db609640be84d30c0e200c32e84e7142625aa0fcc0ed085e09b451240e780f203b418087e702220394217826d0db2212c03782ff103a20dc3d780e703f2294c07f843f1a8e0f3412ec625095907e607380ed01ca01e418087e7022201bc41b87af09de1b241758dbd126e0b7c312882481cf03b4072807900a60c043f381110876200c0ba82ff00de10bc136881d106e1ebc65584e509de078446582bf056603142fc8679018e039c32b857b127614a44268a4116f2222a0f2c621129906d62fe8b6e81b7245c026c04d14b101e607280da80ef105425a80b700f201dc5ce817082bf079c18f40e585a603b206dc0ed085e057c13680ed01b6200c08a843b1096039435b86d910862aac37f40e591e22134076879f05ea0bdc421813301ca263c37f415f81b60a440768803022a10ec42586ff1556210c35b82f512ea36a206dc0ed085e20dc3d7817d02ea0794132831b057e25ec159881d036a0b74425826d01b6039c20881a101f601bc13d86fd109a1ae45d8815f045e2f9c0fc824f16e2183c65981ff095a0bdc412886902662e820afc2f312fa051c0af825c836b0794132831b12f6207415f817d01da10bc478884d04da356437f8c41045e0bcc0da897c84cb0c6446f82b91285079618e831f0566237a0dac0ed0266051c4f7416f884212941324119879a0f1c1c540ed82de213402988410f5e03b44258119108e17ac3178a7b09aa109c2ca819b103a2a3c3e28c6f03f633bc2c086910672195c17680fb08b211f454181b50fce07946a180e505e911f625784a30867183446a44278d721ebc1f9cce50cba2cf40d783f2823305bc426805301da212c35c8841106e1ebc20881190b2a1adc672865d167a210c0d78bd10a6e0fcc31a86250a8e16a43a987770622029415682a90b860dac62243f392d619e433b82a901af))) (q (q (ReplayFast.packedGroup 6 0x25604a807885430a8403c427784ee01e2168c2d100f10a06140807884ff09fc03c46478c8e01e2322c64500f119361448652813b027403c42d585aa01e2114c28904510b7614482dc813f027c03c409b813601e2325c64d00f112a6327807885470a8c03c42d98c9601e2113c22700f10b1616c807880bf017c162414189520502076c63f0e1603b2387c34710491c36184878a8ca3194403c4703923e01e2376c4a70dd909e613c80788ddb108460d88f5112e0cc2045c605011509f613e80788dcb083c49446418d6e01a230dc0090afa20aa2eec6090f2a1902236c8191cde13a458f439d916e1c3c1bec6ff0dad0d0e165837c86071a6c4c8877884bf2a9403c4251916e221457388ac84231884325888f00f106de441898504be1be20b7c1890e4904ae2ca806880c70ff450e82cb00c619fa070cd311c6901a604c86e301c21fcc51d80530f461fa43f28dbf00d207f455b820d040e07fc03c864b19622d3c3ff84d5091e351c383876101be038c31e85b50fda0ce424183fd0685037e32e85bd186619f42b08567059606a405840698fca03843f986e3147601a406f8079058e36fc02987a30fd223a411782fd199a04ac5fe867d0cf21fb431085ff12da16f43ff412b8cae24f43ff865d062611b430140df969e13544db8d490fc501a66df87e50ff201a43ff86fb127604ac32b861f09a227d406580790c9e1b5a065c2c717f501a637180e11b7e1fe43f987e50fd2131c32f87170e7a01a403c89e90bf60b1c5808633080619e42d382010cc20d1c11b825080d31fe437180e1147636fc3f987e500d2029608b821080d31b8c6df87e50fd21e8c06f8289098e197c59c86c302de01a405280c70196230c3f140698e2e01a42628d81144d05be29a8b5b124a0c0a070c42f0dca01cc3f1807901321f94163830701c2081c310829281c3026437280e10ff210bc039839d06aa226c36d840b045a0fac68f81b70485038630d86db0c42166c3728e270dca01e404c87e5058e1b8c10585f3085e01cc3f1839d00a62ce42ee8b230bf619e4344868f0806195c070893d0ffd03861bd87a30fd21b7c330816f0e1a1fd446b86ed09ae038230dc6e500f202643f2842f00e61f8c1ce80530816186c28184d5041617cc1bd86e30fd225b43ff863313d205bc3fa88d70a6226f4374895d164622ac34780e08dcb0e7438186e50ff11c0e1aa864b169e278c205859115d61b9e446869c8dcb1b94310828108161b6a372c0990b361f94140840b1b161b921cec0990fca1b8c3f685fd073a1fe41fe85fb00f20a0420586db1b161884372c9f5031a160455b87c4873b026414f86fb0ffe1b8c3f285fd073a038c49f87f5199a0bf4117848311d21354338439d81320a7c37d87ff0dc6090c666842110da102c1ce86da8dc71bfc36c85130a161b8c3f18d31197601e418386d70c42190c3fc85eb042a32fa26ec4dd13091b8e27f850f13e91aee25788d08cf72cf452484c309ed19c65a7807884e71084212888d06ea1ccc139429f8db2344420540bf92da1bec14f861b0db2140c05f46558a161b6a155c67f055619da2f1c6a31409088e3028223168916f62f1865d07fa100c1fd82670b122c0c37786e904661a2434586bf0f3216f42d484d717d916262f1865d07fa100c1fd85310a6a1c7c2c48b0d17c61f5201cc2270b6a00e468d4209841224e414e43898712319c1c2406386e22bd43b08063023216a230fc6170dad184e28085968c17108c468421f843e01e22e9c019001e005c19945c1844601e22dfc05904ad16ee12080c48b330ebc1dc851c8b2f165c2878df88b2f2e242898afa8a432bfc33b407d8d4601f226dc5f7149d135e2998c58893b0aa40c486790b1e29d2233c53117a2099c377868d0d16184c23044458c62188c2fc86a107fa01941c5859f161219cc6aa82cb184e1bbc0d38856886f13643388e6e88371ae435086610dd60aa433e43bd89d22eba087c0ff0cba099c6ec85bd184a170c344868f0b160ab44558439086e2bfc0878677079a20921d9cd4b01aa13121d8c13d0e561cbc2c582310eca2e5a177c58b0462326a143cabf00f109960de895683d32de439241938fa221f2070c6e70dca196c330865d08c216ec1b784eb09b61c5205dc6d91a6215ca04cc39505fe23c400482ef033609944be80bb076201e45f383b3077a190c598859109aa147c0f48d1301c202643ff853d110d0266183819301321fd43e5885f0045064e3dd884f00461fb205dc00905fe25f411788f103360e542cc828703d2272c05d89c912ed02ee177800905fe25f411788f103360a1c1ca859903d208ec132839b05aa0c6c0c981bd0362273405d41e985fe0bbc13286b712ea1e7c0c681848177091406382ff001225f4117819b0f6e1ffc439881b118e00ac24f81090f26061400e8cf3098202ec668815b11b60dec32c81e900d50ec65a782d50446346c1ee891f05fe099414084cd063606c400b818481230ca4048834c866b0dac0ca8467083604e434342b1894623e2133c52d1815093626b843683eb10dc20c8417104906261588da082f712442728a7d03fa32ac133896282db224c366870b0d1a084c174408382d6020c0b64167956a16fc15681ee80e701cc28c824d00f2059c3dd884f1afa221c0fa8b310ef60ec419a8a0313c2108c0bd880710f2) (ReplayFast.packedGroup 6 0xd540bf812508ae0b5c028880f06aa05fc0fdc45703f6088e07a87a083f701444078ae710220d5422b803b0c02098440d8d750d2e06da0bfc051101e1a6c211842504be1e843d7864b0c8a2bea020c01100a2203c1aa8041099a097a020c6c300821334291404180a2203c361835503f612944088441024a192c1ee866900821e840bf82231aea098440d42238b821a5c240417f8c960a8c0bf872e8083089c020838f0eed07ee22a8bd503f50496028880f06aa1b0c18184b3024a2fc422c81fb88461094291825f0c961ebc1d7412580a2203c092811d03e309f43d0401180a2203c008847b09361214404881106aa1084573845509aa03ec1848a4280230c2431b8051101e0044408842118c22604368881b09aa1abc5738d2110121bb43f186c307fa136c2fb82ab0cee0b2432b846d0df2070c5d1401198aa166c02888050022202431b86d1112613a43ad83fd0bee0aac33b838913ca1dd2008cc55100a1e9c00887e302db394c6ef816c80230144407800909662004526820700220bc20e6c2810d6209e412184dd01ee26c20c1c3fd09360e2a04dc279030605fc0628745059e026c151419f9b9e13dc1e2883e82f714c441340c18db6030422b404f8842013a078c2d50445037e162831a81ab1bf43bf86f505ca0c82037c6fd04e9014602880df033501461b9881900a2206c35c8bb101be20143d388010bf203c406a87e309320444037819f095a1cfc1488b7f03f605ec330826c833f189432d81fa82f7096425640d586e620644008c8f0d6a0dcc40c805110361ae45d88053100a1e9c2488437152e338c3128811095a035440082910afa1f8a06ac3731032014440d86b919a620544cf83091506037c16a85ab1c262a040bd405186e6206406f88050f4e01443f184990222035427283b504f6258c1ff8cab0612200419c88150c4216c206ac3731032037c2e586fd0dea1c8c2a4877f03362004647872f0539014602880091001014606f85cb00a60dcc40c88050f4e323c2fc80f105361cc4272849100a209ec247855d05ce045c0e680d5082e1af47378695033e07c412782bf0cea099414e41cd892218d46c983fb037a19fc15f829c81ab0dcc40c80df0b96323c398805106e6206406f85cb191e201439881510be21cdc06a85290df2173c48b871481ab1244272856301aa06f40e6829d03461cba398c1e70dfa0a7437a82e58a921cba14dc7a7100a0dcc40c80f1191e0b9413d86b481e336f46d680f1187a0a6c25646c984f2031235ac1e70e2914fe24c8111135e2dfc3648a1086e7037c0cd88010b2a10bc2fc825d0fc612641b980e306260634209842d01f22a540c284d5029a19c4598876512910dce06f8595033620042fc825d0fc6044424c86c3100a1e9c40a85d11aae27444d78b7f10d218cc6cf425d80ce0c046b988e8843b2bd457c873083cb17240f28225043a1e84214831283cb16ac07185c90fae215419c86430d6a0da41b9825d1011043e0ff82df05d101de03b80c481bf037c40c88050f4e1c340f280df10321a8c40287a70ca206f440b87e3093214fc35c88370efe13942b18a09152e177c6c9810f0c4a2f8a41bc1e501be206432888170fc604440de849902aa04cc519453f83ca037c40c8651102e1f8c08881bd09320554402853f103b09e43bf453f8932044403786a309ca27c42b18a090bbe364c057853e902f09e448b48038dbe2a0a0f2c0df1032079440187e30afa1c540f38811037a139424889029007037c40c81e50d7220042f388050f4e1264088806f0cba07ec3128bb1052212b20f2c81b0d6207941218481029600f20f2c3010f3638ca06fc1e501be1b646888d5b099a2bea06fc0991002179c0f286a3100a1e9c37d86ff1036124432e85bd042219f436d82c709aa019c24780df0fc6351c52941e5902a079437f84910df6206c40287a70f5a27a402180670fc507960f287ad813220020f2c81503ca1f8c4f4824b86021eb20f2c245102a12642e8811103ca2c92021c5d90d46197455d85bd04ce08cc021896f0596092c31186310e76307c343445f88be1caa365c2ed18de2f3c365470b8d7214c438589b28fcf168c3e28a9e8fbb110c38a47399af614b4385cd4b0e49097e10f825e8a7f06b429f416d82da318438580ed0e7100d601a81288e0b0694382469f80d21ff22f4c5e918051206666824288331e8c00487aa8763126435180ff15a627e40e381551b322f0c1d841038832040c21c428985b216d20facb390b4e279c2d28631107a161c0fa40e1890214dc34f407981c201e205fc289017d088e1118078807300e403c4209841201e2039c28900e50ae614482b8817702ec03c4197832e01e23e6cd8b00f100ae015807882cb059403c47b7928a01e23d7caeb00f11ca63948078874f0a241d347ad92be01e2167c2cf00f10e66144839887d70a241f54435886a01e23d2c7a500f116c62d880788f3f34c403c406780ce01e22f6c5ed00f10336066807884eb0a2413a4799851238423cace2900f11e361448dec8f13218403c47799b1e01e23bbc90d00f11dc656d80788edf26ec03c4769938a01e23b2c28917cd1d7646780788ea71dbc03c474b907201e23a2c9fb00f11cce57280788e5f1d1403c471f95be01e238ac8c900f10a7614e80788ca70a24522464f918601e204bc09700f1)) (q (ReplayFast.packedGroup 6 0x23a4084822f0ffe0c0414982f312a2188409f8d1e804f010443987df12ce0164256803d119a1c0c33886ff09aa009c242849f117215f43ff40278e3a054c01381c700df019c3ff40638922045459b4059807a233430780590f6e1c0c33888af0dfe13540314059858e081c3138292808321cc3ef89670742016402088c680b317e41078c7b1112168a020c051007a2334020870300b21bfc4578063892228ba02cc03d119a014414087b680a30b1c103808c808317e427884eb079e0f141e588af0cfe121c16388c705b2195201ec8730fbe112201ac1e1001900b61638633041617cc5458679002318cc1058dfb055e18ac10083e3046d003600688150bd6014440787a7002220042e8802d058e37ec3198cf5191e3864117858d164608042ca8819004a16043478381017e0be4404881b111e01042fd8c6b0cae198440883fb112a0e0c3f0813b187d00b6028880f006a206402c802d007a206a02cc05105f2203a01ec6df00ce1f8c028880f001a00442e88801102a17ac40287a7093e010c01e88110082202430681b515f20ff4222822f06d2113c33b40418842129442984ab0992286201ec7a7100a0044400800d102a019c3f1849f0086174402985eb074600f434586c1137a07043188445027230ec233403d801a20542f58011100217441d1853100ce1f8c24f80351032014440780530f4e25746a581e90f120a0407d87c1018100d600680110ba2200440a85eb00a2203c40287a7131618bc7158e2d006e08043e286c707961a4436582ed005200d43f187a90e2900d66548707187e1cf40da8b09058608da016c6fb0175004600880090fc500460a8800d102a066c17f809919ea25f416a823b02c625a407b803c801b003440c87ad00a2203c016800d103215cc36d864915f6108c3108011017e206c2fc888f0cba181a016c011001a2064028880f100a1e9c30786430caa1874016880906aa057444d822d10021a8c2ef81fd058e093c119893d07d6206c32e867d04ce2bfc0d18da6805b17dc028880f001a2064008860f0c8600b432a849b100a1e9c05f8b311036135424186610cba1f4464e8811035214b40f2880100c60872016c051101e195440287a70bee126c1fe86770cfa18e416482c10dae1bec40d86a104ce2c3458f8c27034e1bba008c00d10320144407889f0ce100360208035002200340e689828023010416a802d187a00d4029801100a22014037863504f21dfc02c881b0d7219ea02cc6fd064100b603786c5001b00b403786350c4a188401a85df0082014c00886c300a2203c2eb86b5010e206c3f182811002339432e8b3d05de14a40d78059001a0a8c15f872f0cfa075c0c083f515f614242bd40598a52014440788050f4e0162016c06f0c6a189431080350bbe010402980110d86014440788050f4e1bf440d8ce5167a14a40d786b50fc6021c40082ef005a01660fe8227043e1e84075809b102214dc43b85bf104900b637e881b0502177c00682a3062a05943e1400d90021ad43f1852900a2203c40287a701120034075809b102214dc2a384ad10ee20941b38d4716be0164016409b894611ca006c051001a203a043c2d505fe09e40b1406f806a177c020805300221e9c03786fd010d01be01a85df0082014c3d3806f010f206c35c83f280df175c01a4041861200d431b80530022260440d86fd0bad00d601a881b04d601444078607084a05fc13e8b76806b165402980110dfa01bc39180d480230144407859b002201044048281006a200416a80870c962bec211809b019e181a04dc0411012004404385f70c420ff433b865709b60144140864b15f639bc01a88010936166c3d3854b10220dd404d85ab01c607e204dc3fd0cee0aac32c83ef186200946358091059a13a454e8812810f004401a880105aa06dc02088090d860144407859b04fa10d415180871106033c04d88b50f420f7429184c91a7e1be2067c3fd0bca126c3618051100a1e9c40d8a830d7225bc21b8b3d0cba106c70983bd0c4a19f458687e3095a072c067875b19920d340c14087802200d440082d504fa1de41114035806a01044048245002218840438c37039a206a043c01100a2203c140864b15f6108c30340358022019c0db80411012004409287e300ca014440782810bfa0914043822f04aa0afc151800d806a0032043c051101e0a041228129001b07c400687af06c21ca434b869b08ae269c04341298fc6014440780fb025226fc3d7813310b904963f1801100822024028880f001600540758159045e03d4092415980ca17f424d88050f4e0954129820d1a8e07fc16181fb0386309c0d6815883f702c462e8c0f08be28720dbc0110b82087c11387a1036e0c0409f82790e3d06de020880903fa00442e08801043e089c3d080f500a2203c3f181b5045e049614080f7111a0bf442886b713c212f422a4041802201444078355024a05fc020845705ae0144407835503f50106028880f0082113407d84d50022096444d835502fe04943f1849f0f4e06dc40d86b9115609840fe85c1044e087c40087a10bce2c2c176870b0d220d74408426180a2203c0088259113604943f1849f06aa1e9c2da85b70b021754302880119ca1974585849d0e4906de13e80f50f4200d401d828105462b1c39782b70a9e06da12cc64b0c8a2bec2668051101e) (ReplayFast.packedGroup 6 0xd341584445866a0e6a221c95b092a1fb2220c35d073510d619a83a0885b1d9432983868837124424288a4837728a4095404f809e06ec42944178de20bb21ffc12711190fce08f845287df075c49343e79106009a1f1c4d50a7a0f0a1eec475037706ec1d943cf8cae0e3a174c42d0d39045e17882e9022e0b7c41241eb813e0a8a0a0c30b0c52329c3b582b512aa08140a04187830e07aa1e4c1870a3d06160c38184801b144c00643c78a2200321e2c501001907460e8800c812f025c006409d813a00320cec19d00190486090800c824f049c00641dd83ba00320ecc1d900190f0e28c800c823f047c006409f813e00321dbc51700190ed628d800c82eb05d4006417382e600320bcc17900190ece36f855287631b7c33740278df2009a1d0c6f5004d0e6e3798026871f1bdc01343898a92009a1c1c6fd004d0e062e6802686e7153401343678b9e009a1afc6fb004d0d762e58026869b1abc01343358d62009a192c20f0d950756341833480ef075403b40e18d82038218cc8ab07650bbe250844484731aac11c42e58d060eda16bc6a70b790576353858880b7126402d4083866e0572005c00b0105039e35580e680730b6401c42cf8bf2223a166c6a708ed0aee35588e2856f12442ae42b38d46380214dc6ab0bd1060e2fb818280a30c1c028429586520f22148c5ef0bf5032e2f780ca85131a9c17740db8602036a126c4170499057e180815e83831a940e0405d804a0172143c6b90dd50a0e25089da84eb00241cd42738926282a136c591101507862c881e081930c044a8401f8192007a061c5c9018509961128cc48137128404d41638a16058a130c6d9052e1b5c323816280830c0c0204083823a020a12dc63509ed09662a1802684a7188464641138a2a1f32080c1130202209211ecb3705da279c6ce84ac8463324c3f9422385f61ed210ec2f1198e0ba210dc3c3078e169a104c0450092094a0fdc4651bdd07e62a2802683e332e40f4c209001905f60be800c8343068400641e586120bc20f0c6450f5d077e283800c82b3056400641db8d722f420ebc505001906b6221830100da19b204dc1ad110a127c4ad809b0a1a003426a8c9081ab0c2c184800d03c209f42f681790f01026e04d815111f6256c21080d507be220206ac1ad110a026c653827c8137054447d86b701aa256c210849f08f6211444b84510f02026c2a089a0835b03540a888fb12b6108424f847b0a16211421d889707be03d42dc40d588f6256c0a888fb093e035401381d7110a10840e68509035a0c2c184800d03c2027c13e825b034106b635c81ac83af256c24f82f8839b14244ce41bf84820e1a0d6c9a31101035624f86fd08f6054446081ad11f60354142828306be13f40df40d58d621bf437982bb0ca603520dfc5090031053e1ac8286802b00540a786ac836f04240db8d95105106de1838a5f135d06b624c88be835324d44e841a3893204444a6419f8a1623720cbc2bf18bd05fe4108495196d059610a8c47126a2744016405b8216016a0b1c6c309aa13fc2cb88dd195a13fc287849682bb0cc40fe820f05121e7209dc67d11c204ea0acc1870c2503ae35c80ea827b0c244c0413b87fa2212094c6ff0db1049661088328247323c41440eb8c6e2a5a073c36b1779020e09f808281bb10842528d32819f0d54213825e8183076c00640bf90463414415408d910a341445b4089831206bc06b408782460032039c00d111a248a037c02d04e1016e1838a0e80b3072c635815a80830d5410d811d084a2fc2016c30700e60032013c041119a00b4013883500121ffc5418c9311d60032020c027013220d201fc7d90b5608f407185950c0e265c139402d804e20d404c88730fbe233406e802d0ffe01044438e53187a00fc4638e2b0916268c639833d01cd00fe46680dd005a1ffc02089f71ca6009c43987df0b360164457878b156600fc4d7405980b200340208027106a143402d87d9064a0dd202dc059001a00b43ff88cd01ba01044fb8c3d110e17dc02d800d0a1a10bc06e8e5300a621cc3ef80fb021a10ec45c836b033e1b3c36880ed0c9e077c3b7405b919a0374175868d0d9a18dc0cb4059804e00b43ff88cd01ba014c02089f7187a394c443883510e61f7c08484e101720bac52182f1095a1a34349872d10d21b341098cc900b6188421a81bf02ae08e409e4041804e00b43ff88cd01ba20d402088c70c0a0164006810914ce0bac457868d06aa1b346b382f080b3009c2b88834808303744b88e2b001a08540cb402d804e002441a402b8a1a0032013c027001a091402987df005623342fc8041115e016418081db032e00b447488c7045e1dec0be82950afa0bcc0198d29063e22e41598133046208cc5988a07090a105423182dd09aa10e429980c71ad6131202cc027001a1ffc0cb8027005623340068041115e081c0168a53118e13543bd817d125901062178073032d00f63a98d0a805700346478196804f00f4466818710e617e4013830700ce00ac3ff828104fa1e4c084801d0082231c38186710f6e1bfc26a84cd115e147c60383b10eae221a020c1090bf221cc3ef820f19520bb434882df10d2168c2d287110c422224318875f098234a41f38063180e127c0e38318804f009c463802d041e0bc4084806e804f00f446685f9030e009c16382071b2a)))) (q (q (q (ReplayFast.packedGroup 6 0xd7c1e88260817b0d7c008824a80ab0d7c0088055013210d41c08141017a077c1da8b3e817b0d7c36e837308390156065824d14760d7c07a85830bb2026440f87ab10521f9408881a3042e081459b80bd0e26176c2d08445086a208c19c81c30cae14a450d85650bc60154543448d8f3e356c36c844b83be2082126c35f00220934049437389e20dcc25542e586ba0e6c0a0865711c20afc19082ab83a212aa008c44b01ea0aac17285f300210b9617280f5194e0cfc419444b860e09c407a4411801220a2172c2ab06be0d7417240278aa21e34013433f866a14120e1c1bd03860c8415f8410863f139c08581030af10aae67a80f4849b0304182835f063d068e54586210345060e24885eb067e0ff41268183070a01841b88af50ec622241554441988e155452b441d89521462049c6d701261b621e8c11108950f3e24f85f3041e294c0888b3909c608f2130c33500d107662488115083905960b283d0836f021c2598165141a147a0b2c1d90a3d05061b38440819705940658383063e05041c7856b0db105960db80cb04c20c1437180f50c6617ac0b24297967606820dbc30101960e0c3718297001a06dc130c81d04c10b961cd861f0dae356c326426181960e0c190872f07120e841a68260841717ac07a40cb8706144c06541f9869a123a0a0c4ef063d032e1c1843505a2032c0a0883301ea21bc29481f9116e17cc246820b058e18cc7358e1d0f8a1a3c17242d1870610d41c183890e5e0f3a0a0c0f5194e032c168838301ea10d42f587ab103e0e0c1c4872f0a9a15bc34686bd00260502168c0f50be60e0c31782d1079f09e429642d187060f3a065c0f505a2152c06584fc8a9f093c44240cb99ea032a2a5c2d10a8614f664787e485a30e0c2a582d10a7a13f22a5c3830fca14f618081e783ce14f2168c38301ea0b443d1854b12ca153601a83208a9717cc1c182bf0e5e0e241c7862f16291526107894e85a30e0c18082d087030d741c0839a8a8b103444843cf857e1cbc33c8389079d150e1c1815e8a7b120c299c72f071210d2296c77f0641148e180831c8a3f05d4364451d866a29aa27ac30b09e90b8e02982e30d8e1a5227ac4f50ed6081410b84e10c5220940808dba8a33191c59f44f589ea18ec368444b8932083c22544fd8dc61ff2172c6a50be62a2c10082e48943281c14b43d182ea09e425081a0823703d46b18a9e81eb046c46280f507a2146464984fc8a33046c46280f50616146435c83d1179a146e17f80090a22119c3bf451987a2145e1c1851387e20bfc19a8a6b0efd0f46417811b118a03d443387d3089103d608d88c507a20cd407a850585fe29ac26081dd192d132619a8383006a0bfc19188ed07120e8207ac0f502362314647882e87a309ac07a4317806a0e0c18f40f5852603d413e84c901ea137413e850503ae0a044f6427b812e06840be81790a3a0f4413e859881eb22a408d88c5025e0c5c08d88c51152219c3e980f51ae209ec4178651052707740e886c881eb09f406080f50525144616a8848862f0c5c454802b006a09f4282c2930993047c093879c862f00d408d88c505430a74090c1750e5d03d607a81210f390a4e0d08179099109261d0832107121cba08dc8670fa609241af86ff05260a84183802302361fe218ac49119050a8604c82490dfe0a4c28281c70212127c1af815b00aa2264099882f0506041c44085071152044c13c827d05021c7c4f68315062e140c211885103021b6c44b80c50542129407488b307ea2562283c49f1132042402984e713fa284450988ab1ad10a4e04c82490dfe0d7c283811b0ff2219c3e9882f14be17e41638bf71cd6143c454802d07862894149450f893e04444e88a53082e0b7c17084e31801046e0048301105e17e4474822f0afa00cc17988b30266046a027c3c30842287c027812710f20ee2286c1bd03ba07440aa81330ef9141e13c817d02ea05e413e828109821cbc3ce89ed012e07741da81eb00760682282c0670ff1140630c86170e1107ae25481ea89fb00243fc4249813220bc27e850114be09243fc89af115222c4226424986020924292450189fa1b5c32384a913da04c4454824b0ff235c424c8cdf141d13f641788670fa617e427e802d14be1404088849913a21a4c16f82e1082e2d641638b091cd62ffc5d3450189fa0c1c3fc80c10a4913f636b8647095227b426686d889e30dcc397832089d72f0c5a5425984b210d2006c00d0db113761db809f0341132604e879c898b177c32e88e0898305d4062431d863e0744397831c8957077406242d1863a0c7c168877e8943025c062449d890a2f4a223c447134112562c8821f0f5e1b9a247c1f907410f6e032818287a302541ed83d11cd20a8a245c097058a0c6c18087fd050209f40bc817d0f922e2406f888508122f8409387c103411026113864b0e51037e038840901d1032e33681e30602037c23680091066004600880ca890f2aac456448387060c8a127c00910660c0423682c7040e093c11782f5006615f419a890f116d11d6442849b08ea11de00482ff0ffa1fc444c4475866a1adc046447386ae24cc2c887c088db17e441985df0335119e11d897c88cb00ac01a84638342117e13e809d08a705e43e4444f80121ff21ecc3d903410eb635b82ff075911361e186d882e301540b842b183f2) (ReplayFast.packedGroup 6 0x29ec0988201041e32a463787c519de1a440098e0682e7024c01b82371051050631780f4812705cc07f803501ea024c012820f065e050438a84fc828303d410785f3004a12646ab811113a226bc5958140801b1bfc0064221893203d401287730d2627541a3859f028226ba049c09302e703fc01a80250541024e07f8025046e20cc37f809281ff03d401b802501fe1f1c42d8173056a22b437f8221049632ea110c0f502e603fc01b87c710b60ad44568025041e17cc17686910b460a04310819f07c905ce07f803702e622b442d87c709ea03d20b9c03701fe0e5441441298022335407a40ff852a05cc27e810b093203d407f8b511656088207fc12902e613f4085849901ea00442f58b2b01fe10e45a88a131bfa10f43478a5318e60a441f684ac825304a4012851b106504a626a8128852b004473080f4852318c431187730d260b7c1708a9513aa137c38742478d1a0b7c1708ab5055a218a110c5eb021612646ab8b7f041e32a431886230ee6294c16f84df1049069602280491b1100de01b8173804a1ad2098c0f50be6004432e8a8b04422aea08dc94902e616ea02bc96b05fa19841178246806f015c08d80f50be6004435c820f0d42091421780370c5e15246b0898b065e2ce426a8cef0f8a0ce427b85810d22130c17683250dd203ec32b8e0f08f9015e27e80250262015c17c8465033309f4138405786f603d408d80111952083c2f986a1085e042417c82ed0fb61a3434882df0f8a16943188c3f00ae2e5416186730dd61ba40d78724826303d408d820f09fa009409880350056026c09488850fb6118c584806501f60b0c165815b0e0a055a098c09b01ea046c107832f1952042417681c50d220b7c09882f9110904c610785f3161226fc1418d2b05861c840d2872a823b047409f81988237046c2578237004a04c441987ab01ea2594015803504fa0a440bc81270f21046e11b811b104600440128131106603d431786b90f56268c53d84d50ade00d40448295094620ac2ca827905020ec421985810fce34ac171820507da12da14ac02507b2049c08f827d0f2104c637f850b0262107436e42918342116404e8179066109c608f81270f9108de012851a811303d400886a10bd618bc35c80250b06197467280891679085653081cf87ba11ba0afc02500221afc14c406f876a112a012c011004a0fe407a4025804a03d410a8b0100de2c5c202406f81ea0854580863314d22a2c11b402580de082c07a8633042a057c163840503520a4410d8a27039e31ac012871882bf057c07a82150c662a2c1388237805a066c41941b7874e0c8a0afc06f01ea18cc1058215035213f40048833026b1bfc0af406f80de03d400889e9058e082c31982cf052219841fd8c41144e080465181cf009200945bf8135046e04143a0406f80de22140d9c099104501be07a8633042a2a2c0d981b700de20cc3a188b6836f03d43198011042a2a2c10586a10a6212144de882d0cc225742d1834f0d1e118426b8680836703d431982151516082c2d18691036616544e8869e836703d410582150c6600446518a8b098e197c3b0836f1aa6186a0b4c7090a0205a415e83b0809f1294335804e830b1d843b385a9099e1afc29a8b3c81ef052c3c0407981de055202ac7db10de008c3fe403d88ce0aaa014c33505aa0bdc0cd831b03660f9c26880f70309004602a81b70052004403c803c8197083c29f862f006e38b459c83051cde13a4025800115f20a5201ec151066a147c0ee803c80f3032c02a802901ea17ac31782b71cde01e41078c6f16fe00dc59c8305021a13a414a8049036901e600882930196015407a80110bd60adc17f882904fa05f41408179167e01e43c843058c5e39bc2f58a57021a110203cc12709b900a607a805500f217cc065820f056e18bc716803713162ce419785a31cde13a434885a9095a0bb43cb875b00520d2426d83fd0586199c33b407980aa032c07a8c9500f106de0658c9501e905963d184f480f3015400880cb01ea01e40b281b70fca0b54149831a836f18bc0608305079e06dc18d8823057e136a1e7c0c10e650c16399882882cb004403c81650fe608f63c281d1852613740be828113e905960088305018220a404384dd02ca068e0eb80bb85022cfa03cc0f500aa032c10582b680ab004406580f500aa10bc03c87db0176068c2f9820f03a2127c0e381090499074612287fd066a0c043e187dc8347015403c88330176032c0d1849f0799068e02a8079089e20ca05dc05500f2004405e80ba819b027c1f040bd8a3e077424540bb80aa01e4008883305fe14440e881dd0a3a031203cc01101960d7c3cf86d90176044c09884d5001e005c00c888d066202f403c83a508aa11ec0664055819603d402a81a3115a08f43fe83730196124c41983cd866a11da11ec23d06e7083c0ec423d801220ca0d1c055019603d405e8a3b047a17cc0d187f30f8e32ec10781c7049b32a45bf82ed020e301c34882df1c89068e02a80bd034508f60d181c3813220a20d1c0cb14760d7c2738261019b10d42948da480ab004406580f500aa1f6c43788ad092203343fe8111079e20cc17f850d0a21033607a80cb002201544568491041621bc3ed80c1001220cc1078b390fba0334545892901f60f3411e414190d2367a02ac0bd00aa0d7c008848d01ea)) (q (ReplayFast.packedGroup 6 0x1e5400141c99bba000a0e1c363000501fe03f80028373321c00141b1845a000a0d4c9e100050696573800283231ddc00141879a26000a0c2c7690005060e692800282e7345400141659282000a0afcce90005056e5638002828321b400141318c8a000a095c643000504a62d9800282370894001411386b2000a082c005069503d6325800281df192400140df86b6000a065c3610005031e2d68002814b16bc001409d8b6a000a035c5b70005018e2c9800280c31644001405d86a2000a027c3550005010e3028002807b06e41d9403784fe0ec423540258706096200fc43b006a0684666809d012e1ab408d8806803b108c34e401380060b1c07188850276019457c865711b20952008c00301c618042c781fd11c900162cd8003804a03d4002832900061fa4004881f041e24a43ee4003800a03d40018037192621bc04c881f041e0cba002c1a90009001e0048301094e1ef40a3800b05f6252a002c0f50006018c01b80050f8e1fcc51d8cbb038e324c4568099105235b400f4005806e004c002849f0c82235a002c0250026044c0028281000e04ac2058a250261001e01b8011000603d42f981a5041e071c0848107193e2dfc176886911110016009817301ea00dc00880250006018c0e3810916d6327c0ad809904f20a0413e8b3f0416060442888db000e031400e8005018e01ac02e8717178216a2009c037000603d4009849f02ca1ff2009c037002203d4001806319721f6c3fe81c70212004c41985f3003f083c12640138006004401b8cb90ffa03d43508899038e1f6c01282ff075a066c288897d116e17640d8818706ca14c409c80c70cc619942954007806e000c0e38011093e236c64f83fd184e1f44030853509aa30ec68786da800b00dc008800311b6327c07a80250c42188c36d860909aa1c6c2b3801f0321000e003832901ea000c00286e5103d001601280090079000e00380f507520e7c194800500061ecc0cd881f0be6083c3f74007819603d402785f300c6001c3e380430d86004c05240cb80c6001c02180f5009e02943e38151004a00dc00882ef10f609e40be8281052613043a5806f0242025c06f8296809f018c00381c30085001e052804f01ea010c1e1820b0d86083c1048a25000d013e0528011004a00dc02186a101ea127c1e1820b009e160c32e85e31b86032c298898d197a117426b8189144a035a065c0110d4200dc32e8267041603d42c18dc30566178c36d8621186e25bc33c836d07f6100c1538184809f010c01280110d42029401b849f04161b0c03c8621009e14c434180ca809f010c01280790c4200440528037093e082c3618089009e06cc1fe8dd3019707ac0034089813220aa03cc3c30db5004e107800781ea009449a8c4714ae168c009830f01fa161c0034043814a00dc00880f5093e01e43ed8089008600dc07a80890be6029403c849f0022083c0778e5b0fb61a8408280cb0d820b4c39c410581ea17cc03188ad006e127c008821b0ac2127429488b710a62214032833d0715032e07a8089014a01e40128063115a083c0778129020a183c2ba80ca825303d4346815f11cd04162d4803701ea17cc24f80111cb61f6c03188ad0d4222ac18c86870a5214c415788b70dd6214c1548b09110903be03c802500c622b426a80cb88be0a4c0cc81a08113004401b8079004a041203cc0a5006e03d403180790f8e060c414820f060901e6052803701ea01e42f980ca80f301e407a80110b061a842ec8dc3011101e603c81830f5501e609480f5002200dc05286b9093e1a8426c8183041605044c080ef0b0a168c102821705ce0b8c3e780791482352c39281cb18ca056a03cc037093e004403185310ab601e420f40ef802200dc07a8141130213a426c86b9093e1a842f884ad0e9e03bc5208d4b06220c141738b7881df1d8c008803701ea05044c084d9093e14c42ac855b03920dc441183851992155422081550b3a0b8c0778c72839300dc00885290a62214c4154183802200dc01281d0807b0bfc01e8510814b0094031818303521fcc1e181130db6191c05241a9804a019a0c1c183035207220e8c2ff10060c720e4c0250f0a00940e841a9804a00dc0a9801083070094031803700221fcc0a9c8030a45042e093811f0f7103fe0eb8456814b05f44fa4063806e1244217806302a20cb4052806300221a8407a8037092203fc023804b01521eac2b6898f185e1d0c0c187ba81ff018c00886a101ea00dc24885eb098e03fc27381c7021627f448d81531426236c3498347115630ec3758725055a0aa459a8679063e167c0f940ff839203d42f580a500c603fc0128221035207ae0fe8099050205d40be872f03d62cfa0e4c025014a03fc01b8011020b200c41982ff063902960fa80a482070b5c24e87f480c7004435080f5006e12442f5810509ce054c5d4810300c604545558d970872284c34788ab03ea106461d81c90dd6062430d819b0fc907d607a8373006d041605280ff020a1ff40b9c0990fc9041601280c10e29029607a8037092217ac10780a5020a08240b9410585c204141764173806e124400880f50bd60cbc2638b3901fe00940fa83450a8e149c08b40ff806e004435c8cd301e9024e029869505be0b84412865b12d500de01286b501ea05cc2f980ff006e024c42d87c700221fcc00688ad1c2a) (ReplayFast.packedGroup 6 0x1bfc36b86d91ab60c1c0bf419f801a1bfc36c86e109aa1d1c0cf417f8256135427f817f145d066637f82a8831b0a6435f8e56827f000c098ca5d025f216c3e384491051043e3bf805681970f141e38159025e2082055c0f5026205f441040a995661fa43d183aa8147132c1e4407f8db6000c071821707aa070a02ac20703b1010602e806a807f216c3e3801080670c1c18a402781c6082c0b440118e1a05b43f9400b99720c1c02a4007997222b43fe8add1065000e0088003060200fc00380270b2a00cc28a83531b62002c0d680a3077500ce0038595003a009e2ca842304b1007636d8c4f01de36c2008c003008201fc11280078022000c2a1801100fe000c003830106ba038c00e803305ee050c013406d81ea04c45c4405787060922008c00306021654008866d03c601fc02b84b1023a01b43e480a3847e0bd202bc003001220cc00388b70602165421780e3003a0bd417b823f026604fc4cc81c10f92104c34980cb04d223bc22b810f060e0eda008c26b00fd000e00180110942000c0088261007e1654071835f06460e041cd83a10cae14a4051862101de0b3c02b40a3893e01e436a803789aa3692008c0110fd221bc0cd881f01ca0934310807f06121db2008c0110ffa00dc0cd853c806f00442ca80e3047a00da008c07f0006066c008802507060e040518833015602a405040ab833620cc12680a08147066c001802507060e0405180a90155043e1cc825e8157188418483050d9a1a345c382e48153081425783eb07321e6410083d300760e9401a857e8147000c0128383070206a40cd859501c6031c04e83eb0732142419d8435088a0e242e28c4a8023066c03f85950022012e24f8053061205b462a80470096012405180a901561eac1038a4d135a06d426a84e918c21a4c3dd81a503f501fe01b80f50262165470b859504b100de07182a70b2a1a74211888d030a007e13f80188007007c3f48037000600fc40f822501c900de00f87e910de066c40f803701ca323c03f40e586520cac427809b063d00de00f87e90336207c194832b065e127c18f884e803f007c2ca8069000610bc016803f006e04ac07786210b2a038c7298225060a015c103810f04120bc408688e916ae0b3a02bc01d167d00de1268655013601e40848b2b0045000e1578655007e038c157824d0b2a00dc14a82af0a0614541e18003180e02741738cb6806f0abc12683251045007e01b80570ffa066c3f28c8f03361f943d1844900561e1400f40578b2a015c135819b002320cc0728885049a188400840e583360c3a02bc0370b2a038c02b80e501ea04c400e8b8881cb066c419859501c60934442818d021226fc099801d05020bf40d4822f01ca02720c6c02b0332007a02bc03700a601fc04d86b90b2a038c0cd83050436188407a813114f6260426a830b01aa007c07d8127023e2cac02b818d053d015e19883b90f220cec4df8283092e04cc09c80568437165407182a704360c2c08482f103fa027406f801d04fa1d143a4421b81c601fc153802b003e03ec08f827d01c6066c2ca83310f221e0407fc09d137e07f4099833c80ff013c126820b040a12bc067826501ea04c411380ff00fd00de01b87fd04d6086a11ec0f5026200744fa421b997208f201bc32f10ea10bc0cd80370002072e41980a196362212000c0a1027a0c2402580010f561eec316863f18aa024418f403783360cbc21780371066221460385fd0396188407a81310aea2e241ed83fd15f2108c19c867706d2155c228865704e212f411f821a839722140cd88330b2a038c15383db0672027410f86e6807b063401e8d00806f066c19788750b2a038c64980370c4203d40988a7b060a135427481cb097a00741df41cb868e188473786b900a61654071842110f20d140c681ca868f032c0938556868b1d543c8880712d61c0407d87cf187500de649832f0b2a038c153834506ea200c483819b068e1654071809d066209dc11f8036868f087c0fe87910f022c241498b82868b038c49f433d836a08bc17e432f865e0934310819b0b2a04f4419801188da0042197c2050b2a038c10f82270dcd0896217802d009e082c1028221044a07f439a8398864b0f8c14a432386be0aa2008c2c7162a004218fc5fd176d0c6622487e482db0c2462a816c862702740988db0861f2c6c41943058bf20fa20bbc177013903fe446804f0ba60ccc1258cb9023e03fa001c44700050c0e234800285f7102400142ef88e6000a002c0050a1d0b9e24a8002839b073400141e183c2000a171c3df0005053e0a78002807f00fc00140418082000a06ec0dd0005033e0678002844f089c00142d98b82000a169c60b000503c60788002857300141ce42b78606000a15ac75d000508461088002855f0b6400142a98e06000a01cc03900050a9e3d78002853f1dc40014299800a177210fc21f000509461288002852f1aec00142958ce2000a148cd33000509b614f800284cb1e94001416182c2000a12fc2b90005080e101800284b30c4c001424d9136000a048c0050121092e2138002846f0d5c001422d8da6000a112c26d0005022e045800284431d5c001421b8c06000a071c0e30005085e3598002841f18f4001420b8b1e000a102c601000508063a8800283eb17fc00141f384be000a0f5c6690005074613280028397))) (q (q (ReplayFast.packedGroup 6 0x1a6422b869b0846223415381e101ea36c2009c00304061a8c00e80250fb621bc13880dd05de004c45b811b0f82223430781870c42177c0a08335059a14c432e898d031232f413381ab0a410096010833f0612080c021804f027a292431084d503a205cc0c18457023e0cda010c2ff0406010c16a82d902be09bc0b2807b066e08ec34b8148803b127c00e40138406013c009401d91ae042c06e4019834a32bc06e4013846e115c08d888c800f09e40ba84c102f21cbc13d82fb0259000e00385950006038c2be82e8801f054442d87c7082200b410382c70bf20bc4010821c800f165400380690336003c08480130032000c00f803302fd006600380030b2a01a44ad82af0646066414a807f038e12fc26a81550266158c1cb8529032611c42e382fc8027003c003819b01c6082c1108013006200741af8381007e009400c403f800e00741af84350702003c00982210b2a01a401f84e700b500fe00180e30432208200ec007001e004c001859500d2066c00e801f004f12640cf401f916220a200ec007001e004c001859500d228ec0dd80450066216c0168022802708842ca800303320a540518258801f001c009800f0336000c0068a3b0b2a01a400f859502fa096400e84131349007e43d8b1b1051003e006819b0b2a01a4001829509aa077c1da8027003e003a013c59501f20962007ca3b004e00fc113800f03620ce453b403f8f22020c529402790f620a43da882107b6089c19c81b08027001c0cd80e3041608840098031004e0d7c37086d903be006600c800f007d009e003819b0006165400980310416009c040817d106100c62ca83eb04b2083c2158160804f001c0cd8003001a004c10580e3004e0b1c2fc803f0226031c094862102d200c433f84b915ed00fe11483310251009e105819b0b2a038c3c88113018e04ac216401384160abc10b820f043e05e44974007800e000c0048013004e00fc45688330fba01542a1403f8012000c01f804d0a8500fe18583010012000c0978115015a0e0c0f340278026001c0048003004e22b441981151b2a1f72013c6b90616002400188f3025d004e0038301007e0c5c00380090026000c013854f009b0c247408122804f03041808027063500fe0098007007e221412787dc807f09ac3ee4013800e0c040048013007e20cc3ee846d0a5d00fe10580e101820c040048003007e0e0c241852307020b740658544807f013452880c1007d0136004800302461f72009c00701820c0400186a1002622b433680b7016a013445b847f00ee000c45685950a621fc45c24013800e030400980cd04d600fe14e8027858a19b2009c00700261394401852306122922009c20b0602002400180e30026051c06180270246053c11140138b2a000c07188a5090a076c32b837706d21aa40998d42802306440074007800e000c2ca8011115a1ff4009803f0336221441989f9070611144588367021d00fe00188ad09321654105819b01c220cc458810f038e139c0ec889913fa041c0ff84ea8027000c00888ad0ffa12640038013004a0e0c2648035070220cc23681591712014c4428b1b007d014e0298003115a1654071820b00ba101c07080a70af622dc2948389183a03141b480d906f20f8411788e900d9004e3fe80ab033620cc44285fd0b2a004c05e40ab800622b43fe886f0fb60dec0cd883308da02ac002ce6b040e0012070c59501c60d9c0df40ab82fa07aa008c0ab002100561858315035900460038011002a00fe01a859500ad00460018a3b065a0384008803f13261e8a070c1e90006024e0be82810a3e20840ee82c505f605e4096827a802b0e0c222843503f20e2400a8652800f024c00380030b2a03840cd8121115a1f6c43784fd110a20cc2218cbb0bfa01940e28283177e055c09982fd045e06d412a820d03fe0b0c5a58b550e4d04864d5819b000604ba070c093000e02ac00188ad09fa126408a819b106621bc3ed820b0d42165407188b1038a0a042368121045e09041d8870906ee22dc1b4841501c224546f98a55026e14e45ac8339187604fc34686bf05da351c256413f8dd625ac392862105862dd4035412184161654071838704f20ec2055c19b027d024e00380930b2a000c0cd817d013e110c0e084fd110a20cc08885fd00ca078c0ab409f915a048c0be803501560a0441080cb013e04840d082a3007605e40964093800e03340e0817d03d6066c419820709fa044424c886f0fb6082c2ca80e314a6105c17685f506720f2c218869103ea1884013846d116e39ac070809283eb082c10b41c1806a09ac15040cd8336000c4568123012305f405582811042032c02e84070199001e00181c10122066c003409182fa07042ca819b012207ec3fe8885106604442fe8065137e078e09982fd045e06d412a81fd040e0afc036845f054502460cd817d0d42000c51d81c110b61f1c456887b0fe620a400885fd050220841e0829310062e0c21b83db09b62d7c3128090838307040cd820b0b2a038c0f181fb0ffa20cc08881eb040e0bb434681f7116e1c243c681f483d701b414081eb171107ee35c899f061207c20f1c20b0006038c42d87c7115a0044140882100ba03d406341c18336000c0be81ad1972139c3fe883314a6083428341ad846222b20d4c0ef0f7d058e50386d90dc207e40b1417f801a) (ReplayFast.packedGroup 6 0x1bc13f87b480771adc0c74025800e008c1838295004a13341e4401b82220abc14a84d503be0ed4529843f03fa0ce404e815b0061005e529828b141d00560038015002e000c32e842f0d4e177c46b8ac3003600ec108880d0097000c46b86a71586010c3d181028087000c0e38da50ace2dac0ae403b8fca20ac3d581c700460e5c016802f89aa0a5200dc0030bbe19741e18079189e03bc108817d167d005e21081a50d6e140c28a80310d39005604c80078036005c00a8007005e22b408a80091066365435a402f8006005c00d8015000e022c41985e70602047402d8509005e3654163812501f605c2017c24b1712013c21784b5019e2664025401b802e1ff400a80070036145c41988b105a1006e0018007002e1ff408486a310de1f6c00a837b003622b424c865d0bbe00bc41988b1038a0a0401d8b890782014c55a8b3d12d6010c5bc853705321c94308818880a7000c24c81090d1a284c03e89d10316368a021c0030bbe12643518ab5167a2de45a680af16a500ee0c0872f04fa09e4428877f018a1034038809501d100be0018007002e177c32e86a310de091401783071bc22acc1238c62805f005428d401b8006005c3fe8015000e013c12584af003620cc45882810f362e2428481a51446098a00dc0030bbe197408486a310de0914021801b060e0bac178868d0d22084c0b3401b80da0b640354017802e006c00a85428037005c003801b061a03c4098401b856e013c00a8007061a033c18581771492089c26a888d052d005e00d8017000e2974010c7f302120c2c09782eb0d1a0bfc36686370051006e00d8a9b000d006e00b8015000e13cc185812f130218dc28d40178006006c0698015095e092c0278007002e008401784d50a1200ea025cc5700c2015201dc30b191e290c64480fb03fa2f5462b8312805f00541c184af0496013c00382971446080434d8425074a00bc01d8393013a101c726839a802f000c00d80d3002a001c010804b09aa0c2c00b8c850fc9005e00a8509070612bc125804f000e010c10181b9072201d42b4888d071e0a441d280170c2e061a025c4af009e0a5c100869b084a03ec1d2803b013a0c2c0294021802a001c35c802109aa2b22010c6b9095e013c14b82010d3610941d2803b013a0c2c47b401b800e037407d88fd03490056010801b116e001c24380030042006c45b8015000e022c419805b09aa012c001830101160102025c003090a21bc3ed804a80b712cc027822d0aee0804169888d01f636540f9404180be000a010c015000e00841858009062a04ba010c2b70616013c27686d10c4202740fe8c88803715f400ac01b000e00543fe88b711ae071c0108833113204cc0208003066a090a020c00310de1f6c29882d70ac90086003848710de1f6c0038021060e008c1e64015800e005464987e90f460c6200ac007002a001c2768e3f0041006e00d80030ffa127c00386b70082090c099889880831adc24f8477000d006e00d8015000d006e00380dd01f61852003c0070082150c0018007008201dc00d805d115a21bc3ed805b1066179c163865d060215f445b88e9024a19e423f822f04660d0c31c862705e62ab40998cbc80b70024020401b800e010402d8c8f003501ee16384c480ef12d4043802b0401006e00180070082016c2f384b50a460e0c35c80030a460e0c18080350cba2cf418d8529057e1cbc33e814307ea05ac0ce801a80b7016c31b83010612260418b405b806a03c402d80808083000c003837b00ee1f6c43787fd00f620cc2f38083040e024424c811113a21a4c16f82e1082e39ac5ac8040812301ec04988ac810701dc02ec00700b901fe1c185330a9901760be845f050201b40ac8b89080e01741f0407b806a0bfc233831b05b6130203bc00700f6323c01a82a100ee024203dc007010601fc041807b1052024e02784af00560cec5118032810700d4009807701030a84414407f861218dc366868d015101ee18486371302132203bc04f095e00ac067845907fe1142003c003000e030400483010a4a200c02fc3350f85016e060804f0966021c15b829118ae13741f784251b62015615a831280832ffc082401380860b5416c82ff04de08ec1558510800f001c009837b009a01043ed886f0ffa20cc002c0030bce0012026c33f05fe119c155880307e101062728044800f004c217817d050207a45c48293000d004e00988ad007f1fcc3e3885b02da024a012c2d9008603d402040198d2e00c2009c00306f6004c00c87db10de1ff4419849f0bce0094103805f007e03ec13882ed03da0a143e0825111d239ac11988690e422cbc058403f80061ff424f883310de1f6c02780dd007e22dc26a8033066a012e16b849c804b013c025804f04e200943e081e108a5006600c8063009a0c24027804509aa069401f80fb0392014e12982ea809b013c025c17d03e5007600182d712dd0066027801d0612006402284d5007e049c08f810b064e012a022c309149a290c36886cf103e1eac3f280fd021a03b201fc4570d3200ce2408002803b000c351801d006603ec093811f0f0a2cac44683af0f220ee419985e7161600fc35c87cf008a1ec435b84a5039d011600186a3059a05bc4d94033809e037401283b703ae00cc01fc335050236c2019c0030d720a046758496806301846d8402588ae)) (q (ReplayFast.packedGroup 6 0x11142948657001e0c0400a849b07fa309c0cb867c802b000c00485df000e0974411400f80060004005835f088a195c19a83a10a52177c0038875002a09840e380991b4a135436a8c270422208a005c0010036003c0054013909e1eec2248822801f0c04020400b8006006c00388750ff60074005800f00261ff43d18448803b000c00388750ff6006c0478001003a007c011853d0ff9008e00185df07fa374c58d816d1065007e0018335000e05f41218279050209f401981750a3e00440a582ab0e5e025c04283af081e03a200ec0070046000c19a800702fa090c140827d0066004407b401b8006000400382ff003611d47288028803700240264013980e002a007c88519261fb2005c83319261f92002c1c307aa031a000c00300021a9c00384910cba177c6d7800500ce002c3dd801f0719002e00186a70cba099c1fe8c371ba619f40a286390c4e0b2439d8687161a069c61340058006000400586a70cba124413385df1b5e003c00283fd186e0a3c6e98012800b001c3f687bb000a06ca009c67d0c72189c6de828d022d003e001800100161244217800f1a0a0ff400982730c82012a009c42f0036190401d400f80060a5426a86a70cba177c2488daf000e1fb400d80430365002e00080070016003c075854e801f000c0058007001e15f4046400f8002002c65c80c10541002e0018001000e19742ef800b00460a3c528813b186e1ff414689ae8017000c000880309221a9c32e85df1b5e099c007800b07fa30dc0f88dd30cfa1ff441982cb0586044403283db05122efc4df80b102320d045a588690319003e00382ff001e0c72005c00703e22212000c003000e002c43d801d0006001c005887b0bca126c00080b3097e1fcc32e8d0507fa016c452867d052a1adc15f84d5042a282434d8429038e00e4029400b8002002c009402580060654347829a8017000c00380b3121200242ef80bf001601e401380668027000c000800710ea02642f087fb001601e40128d0507fa374c009829509aa1f440e380690d6e1fd2012c003000e17843fd87ed0f76208c009802f0085002e001865d0c42084461b88228003000c003800110f6002c00ec30110e215f4452400b800222b465c803e800300940008003000e02cc484808d017e323c0164001804a00740058000803b000c353865d04ce001c2f08daf10ea023c01e87db110a1ff40468833003a01946038621023200c402882990c1e15d201ec0030d4e197400385e11b5e1ae40ed8cfd077a00f405f887d0f962ff46aa8625186d00f600186a70cba33f42948803000e21d465c86b9077a02cc21086b708f204cc0a6872f064206f415582a504ee00f461b87d10c421354028804e807b000c353865d19fa14d413385e11b5e1fb43dd8823003a31743128686805b000c0038301016624240a98cb9110a21c445b40018006009435380070bc221d4011802d158600043fe8833116e081c1b58531196a0e8c34286650cc60fdc0ea400180061a9c5618309007a000447787f50d2605ea016c02508421adc01684d5076e075c0228141171100b62108025000e0b8c016403d8fca207c000402d807a00b410380fb03ca09c2028c007068e1adc01680fb0f0a047c3c08331060603fa027c00704fa013c1a3803d0f22223425e83f2809f0edc0d1403d868e00b408f87908063018c10f80a4805b000c35b80b3068e155c40380df007a34042688030804b000c003800910ea0bfc353865d0bbe200c6d78267001e0c74011813b07fa30dc16082c91ba618dc31c8627161a13ec64e400f801e000a011c8850fda213c3dd816c802700b400f80230fc9003e65c8474800f003c0098135000d003e009800700120c04007835f0646111421a8025009e26d436c404f8602051c06d82bd05e500960e981b6801f004c0048007004a003c0338027105215f424887eb0111003e00180250bbe0c0400486a3000e15f420d8ac300ce003c2b6801f105614c44e484bb1979009602784b30049009e001865d0bbe1a8c6d7826711d20a246ca8051059e01243138100804b000c18080090f86288c62b879b019226a200fc0030cba0152009c00700261b8c0038199001a0094013801e806f2d9c1eb401f8132007a012c2f9000d004e003801304c200940038013002a0d7c0e384350a5228ec1af8cdf0ac50096003801306be09b40038013002a0d7c21a852909a6127c01b81a4802b0c8c1af844d1ab61b643708a3b09aa077c03789f502222b4c00b84970cae0d341cd40138006004c01280150d4e001c51d804b0a62177c59e86890d7e1b0465e8dc3158626340d581890e4a2bfc5fc404b914a139c02580888027009400a80030d4e28ec32e85df1586099c00980590a622724341898d17a232f415681ab06221afc29088bd0e990166003837b114a1fd43e580050111004e0018a3b0d4e001c5618295002613540ef83b5007614c4341849d05ae02ea01dc8a500361fd2012c0070d6e01a400a8a3b0006177c01d8109038e05540998b2b0d4e19746d786b7004a090a01dc0030d4e19742ef82671b5e001c01d805b02222cac00b84d509c61b6c310896f00b2157c2ac81550dde06ac4454017800604442ef801680b7000c353865d0bbe36bc3e380991052015616b82c70cf900ee35b8007055e0a540ef83b50062053c01d801b00a7) (ReplayFast.packedGroup 5 0x40028543000a0004003800309fa145c00481630395002619a8007064601fc44288330212003c1414003800200141c185130006177c0038001000a0024006830b187a02e40598a5d00420ac400980110016112400a87ca8023000c18587e5103e20ac0848010801b001400084c9001900461758a430d2608e2007c1bd00ad003619a800d066a00ca006c383091d002600180b311f60ac401140058006000400485e7000a003432e86b5058e081c474820904ae19f433c823301a21884007837f184a1e0c3928689035e2cf2007c00706fa2212006c003000a0024000807b0d69001600180090bce09140008007001a13f432e808f001e0b1c33c862101421bfc32a86d5000a06a427f8018801f000c00384fd0136179c12286a303321f6c44280110572003c35b8109137e04cc12140118006019432e8daf06d61fdc01284011bb21f546da400f848a066415c817d04fa000c35b82810486004467b400d800600242f380070016003422d88fb002a09ac224800e802b000c023804901ce1eea007c003000e0024005800d0cba1ae459e85370a721a8c672845b11f60004007842f0056005406a836b0802348c3ea80470e49005635c86cf187a096c4c0400d8006001c00482450016000404780150616003200ac26b006a003c00a817d0502125c008818509ba047c1d7400f806a1b0c12282a1013d002e07287e88013000c003800b001e00244118489060221aa007c00b08b6000400388fb001e005c00d819f1065006e003845b11f6067c0018007110a0bfc435401784d6003e00180070016116c47d86a30002066432e85df1b5e007c41988230f561f94143836b17ba348c15d8dd90b8604e42c582ad046a035c39e86350b51002e30d800a801b000c35c865d0d460a1c59e84e1187a02e4007400b8002001c00688fb0f96005c005819f116d005e28d882a801b000c2ef865d0d46000400d800d060e0c3427e810905d61a343488ab5056606246d782f1042607ba006c007001a005c00e826b1065005e00185df0cba1a8c0118daf04d61ff445681110bea00dc00b882d156a130c0d7853b09f21d643c3401d89461084015889704ea01ca00dc0030002001c05981990036007c41987e50616299c00e812e8047026c22187f2803f000428d401d80061ae421084a30cba20b4367852909aa11c421d889701e60e9200dc001033200d400d8833010200560038014803700d42884015800602cc25184210056073444b807304fe0efc2a08d7e801f06bc115400b800618dc35c84c5156a2cf453d82c1059206bc26184cf0f1d000600180010bbe0cd4005835f0742))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425682 : (runProg 6 (evenMask 217) (s2425682,get4 s2425682 0) p2425682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  intro h26 h27 h28 h32 h56 h58 h60 h64 h91 h93 h94 h95 h96 h122 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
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
  have u13 := (R u77 Z599 77)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s2425682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3960,(R u1 Z3 1),(R u1 Z3 1)⟩,Z868,(R u56 Z2030 56),Z2677⟩,⟨⟨Z189,Z4108,Z189,Z189⟩,(R u93 (R u85 Z1058 85) 93),Z2227,(R u57 Z2919 57)⟩,⟨(R u26 Z446 26),(R u96 (R u91 Z1426 91) 96),Z2359,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u93 (R u77 Z641 77) 93),Z1831,Z2488,Z3743⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3986,(R u1 Z37 1),(R u1 Z37 1)⟩,Z902,(R u121 Z2093 121),Z2753⟩,⟨⟨(R Z296 u69 69),Z4130,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1112 85),(R u60 Z2243 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z477,(R u96 (R (R Z1656 u94 94) u95 95) 96),Z2378,Z3384⟩,⟨(R Z704 u94 94),(R u37 Z1875 37),(R (R Z2562 u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨Z87,Z4008,Z87,Z87⟩,(R u91 Z961 91),Z2144,Z2778⟩,⟨⟨(R u71 Z331 71),Z4152,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u56 Z1186 56),Z2276,(R u57 Z3117 57)⟩,⟨Z523,Z1727,Z2409,Z3505⟩,⟨Z762,Z1905,(R Z2618 u179 179),Z3918⟩⟩,⟨⟨⟨Z159,Z4088,Z159,Z159⟩,Z1003,(R Z2191 u171 171),(R u56 Z2815 56)⟩,⟨(R u71 Z366 71),(R u57 (R u26 Z1245 26) 57),Z2339,Z3225⟩,⟨Z577,Z1758,(R (R Z2456 u64 64) u176 176),Z3644⟩,⟨(R u96 Z800 96),Z1957,(R u56 Z2653 56),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3968,(R u65 Z19 65),(R u65 Z19 65)⟩,Z876,Z2050,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨Z247,Z4114,Z247,Z247⟩,Z1076,(R u60 Z2231 60),(R u57 Z2923 57)⟩,⟨(R u26 Z452 26),(R u26 Z1518 26),Z2366,Z3321⟩,⟨Z664,(R Z1843 u164 164),(R u57 Z2499 57),Z3753⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3990,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z911 u90 90),(R u121 Z2106 121),Z2758⟩,⟨⟨(R u7 Z311 7),Z4134,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u7 Z1137 7),Z2254,(R u57 Z3011 57)⟩,⟨(R Z487 u90 90),(R u37 (R u1 Z1666 1) 37),Z2382,Z3412⟩,⟨(R u7 Z714 7),(R u37 Z1882 37),Z2579,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4012,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z973,Z2150,Z2796⟩,⟨⟨(R u7 Z335 7),Z4160,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u56 Z1198 56),(R u101 Z2304 101),Z3178⟩,⟨(R u91 Z531 91),Z1734,Z2418,Z3603⟩,⟨Z773,(R u37 Z1909 37),Z2641,Z3922⟩⟩,⟨⟨⟨Z163,Z4092,Z163,Z163⟩,Z1011,Z2198,Z2843⟩,⟨Z386,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2343,(R (R Z3232 u64 64) u191 191)⟩,⟨Z594,Z1765,Z2463,Z3661⟩,⟨(R u96 Z804 96),(R u37 (R u7 Z1973 7) 37),Z2657,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3972,(R u65 Z25 65),(R u65 Z25 65)⟩,Z880,(R Z2061 u120 120),(R u37 Z2706 37)⟩,⟨⟨(R Z270 u5 5),Z4118,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1094,(R u60 Z2235 60),(R u57 Z2927 57)⟩,⟨(R u26 Z456 26),(R (R (R Z1574 u27 27) u29 29) u32 32),Z2370,Z3327⟩,⟨(R (R Z674 u13 13) u142 142),Z1865,(R u121 Z2519 121),Z3769⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3994,(R u65 Z64 65),(R u65 Z64 65)⟩,Z921,Z2122,(R u56 Z2765 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4140,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1149 7),Z2262,(R u121 (R u91 Z3038 91) 121)⟩,⟨(R Z492 u90 90),(R u101 (R u65 Z1692 65) 101),Z2388,Z3469⟩,⟨(R u77 (R u71 Z733 71) 77),(R u101 Z1891 101),Z2590,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4080,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z993 u148 148),(R Z2164 u122 122),(R Z2800 u120 120)⟩,⟨(R u7 Z341 7),(R u96 Z1210 96),(R u101 (R u77 Z2317 77) 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z546,Z1750,Z2430,Z3611⟩,⟨(R u96 Z787 96),(R u101 Z1933 101),Z2645,Z3926⟩⟩,⟨⟨⟨Z180,Z4100,Z180,Z180⟩,Z1020,Z2218,(R u56 Z2862 56)⟩,⟨(R (R Z410 u13 13) u137 137),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2347,(R (R Z3236 u64 64) u191 191)⟩,⟨Z598,Z1791,Z2475,Z3668⟩,⟨(R u1 Z827 1),(R u101 (R u71 Z1999 71) 101),(R u60 Z2661 60),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3978,(R u65 Z33 65),(R u65 Z33 65)⟩,Z887,(R u57 Z2074 57),(R u101 Z2732 101)⟩,⟨⟨Z288,Z4122,Z288,Z288⟩,(R u85 Z1103 85),(R u60 Z2239 60),(R u121 Z2937 121)⟩,⟨Z462,(R u96 Z1652 96),Z2374,Z3359⟩,⟨(R u77 Z682 77),Z1869,Z2537,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4004,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z945 91),(R (R Z2140 u58 58) u170 170),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z322 71),Z4146,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u85 (R u71 Z1167 71) 85),(R Z2272 u124 124),(R u57 Z3106 57)⟩,⟨Z500,Z1712,Z2401,Z3488⟩,⟨(R u77 (R u71 Z746 71) 77),(R u101 Z1898 101),Z2594,Z3914⟩⟩,⟨⟨⟨Z155,Z4084,Z155,Z155⟩,Z997,(R Z2169 u122 122),(R u56 Z2807 56)⟩,⟨(R u71 Z361 71),(R u96 Z1222 96),Z2332,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨(R (R Z571 u28 28) u140 140),Z1754,Z2437,Z3633⟩,⟨Z795,(R u101 Z1938 101),(R u60 Z2649 60),Z3930⟩⟩,⟨⟨⟨Z185,Z4104,Z185,Z185⟩,(R u93 (R u85 Z1051 85) 93),Z2222,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u77 (R u65 Z431 65) 77),(R u91 (R Z1391 u89 89) 91),Z2353,(R (R Z3263 u95 95) u125 125)⟩,⟨(R u93 (R u77 Z631 77) 93),Z1817,Z2484,Z3691⟩,⟨(R u85 (R u65 Z849 65) 85),(R u56 Z2023 56),(R u60 (R u56 Z2665 56) 60),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3961,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u26 Z869 26),(R u56 Z2031 56),Z2683⟩,⟨⟨Z190,Z4109,Z190,Z190⟩,(R u93 (R u85 Z1060 85) 93),Z2228,(R u57 Z2920 57)⟩,⟨Z447,(R u91 Z1428 91),Z2361,Z3317⟩,⟨(R u93 (R u77 Z644 77) 93),Z1833,(R u57 Z2490 57),Z3745⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3987,(R u1 Z38 1),(R u1 Z38 1)⟩,Z903,(R u121 Z2096 121),(R u56 Z2754 56)⟩,⟨⟨(R u7 Z303 7),Z4131,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1128 u94 94),Z2250,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z479,(R u96 (R Z1657 u95 95) 96),Z2379,Z3385⟩,⟨Z705,(R u37 Z1876 37),(R (R Z2563 u58 58) u178 178),Z3895⟩⟩,⟨⟨⟨Z88,Z4009,Z88,Z88⟩,Z966,Z2145,Z2784⟩,⟨⟨(R u71 Z332 71),Z4153,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u56 Z1189 56),(R u37 Z2278 37),Z3158⟩,⟨(R u91 Z525 91),Z1728,Z2411,Z3506⟩,⟨Z765,(R u37 Z1906 37),(R Z2619 u179 179),Z3919⟩⟩,⟨⟨⟨Z160,Z4089,Z160,Z160⟩,Z1006,(R Z2193 u171 171),Z2817⟩,⟨(R u71 Z367 71),(R u26 Z1293 26),Z2340,Z3226⟩,⟨Z579,Z1760,(R (R Z2458 u64 64) u176 176),Z3645⟩,⟨(R u96 Z801 96),Z1958,(R u56 Z2654 56),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3969,(R u65 Z21 65),(R u65 Z21 65)⟩,Z877,Z2052,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z261,Z4115,Z261,Z261⟩,Z1087,Z2232,(R u57 Z2924 57)⟩,⟨Z453,(R u26 Z1519 26),Z2367,Z3322⟩,⟨Z665,(R Z1844 u164 164),(R u57 Z2503 57),Z3754⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3991,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z914 u90 90),(R u121 Z2109 121),Z2760⟩,⟨⟨(R u7 Z312 7),Z4135,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u7 Z1139 7),Z2256,(R u57 Z3013 57)⟩,⟨(R Z489 u90 90),(R u37 (R u1 Z1672 1) 37),Z2383,Z3424⟩,⟨(R u7 Z722 7),(R u37 (R Z1888 u5 5) 37),Z2586,Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4015,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z976,Z2154,Z2797⟩,⟨⟨(R u7 Z338 7),Z4161,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u56 Z1201 56),(R u101 Z2307 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z535 91),Z1735,Z2420,Z3604⟩,⟨Z776,(R u37 Z1910 37),Z2642,Z3923⟩⟩,⟨⟨⟨Z164,Z4093,Z164,Z164⟩,Z1012,Z2203,Z2850⟩,⟨Z387,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),Z2344,(R (R Z3233 u64 64) u191 191)⟩,⟨Z595,Z1773,Z2465,Z3663⟩,⟨Z806,(R u37 (R u7 Z1974 7) 37),(R u60 (R u56 Z2658 56) 60),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3973,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u26 Z881 26),Z2064,(R u37 Z2712 37)⟩,⟨⟨Z284,Z4119,Z284,Z284⟩,(R (R Z1098 u21 21) u150 150),Z2236,(R u57 Z2928 57)⟩,⟨(R u26 Z457 26),(R u96 Z1649 96),Z2371,Z3328⟩,⟨(R (R Z675 u13 13) u142 142),Z1866,(R u121 Z2523 121),Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3997,(R u65 Z65 65),(R u65 Z65 65)⟩,Z924,Z2126,(R u56 Z2766 56)⟩,⟨⟨(R u71 Z319 71),Z4141,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u85 (R u71 Z1158 71) 85),Z2264,(R u121 Z3039 121)⟩,⟨Z493,(R u101 (R u65 Z1698 65) 101),Z2389,Z3470⟩,⟨(R u71 Z736 71),(R u101 Z1892 101),(R Z2591 u122 122),Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4081,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z994 u28 28) u148 148),(R Z2166 u122 122),(R Z2802 u120 120)⟩,⟨(R u7 Z342 7),(R u96 Z1213 96),(R u101 (R u77 Z2320 77) 101),Z3198⟩,⟨(R Z568 u140 140),Z1751,Z2432,Z3612⟩,⟨(R u96 Z790 96),(R u101 Z1934 101),Z2646,Z3927⟩⟩,⟨⟨⟨Z181,Z4101,Z181,Z181⟩,Z1021,Z2219,(R u56 Z2863 56)⟩,⟨(R u65 Z415 65),(R (R u91 (R Z1388 u89 89) 91) u95 95),Z2348,(R (R Z3259 u95 95) u125 125)⟩,⟨(R u77 Z626 77),Z1799,Z2480,Z3670⟩,⟨(R (R Z833 u21 21) u145 145),(R u101 (R u71 Z2000 71) 101),(R u60 Z2662 60),Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3979,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z891,(R u57 Z2076 57),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z289,Z4123,Z289,Z289⟩,(R u85 Z1106 85),(R u60 Z2240 60),(R u121 Z2942 121)⟩,⟨Z467,(R u96 (R (R Z1653 u94 94) u95 95) 96),Z2375,Z3372⟩,⟨(R u77 Z683 77),Z1870,Z2541,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4005,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z948 91),(R (R Z2141 u58 58) u170 170),Z2770⟩,⟨⟨(R u71 Z327 71),Z4147,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u85 (R u71 Z1171 71) 85),(R Z2273 u124 124),(R u57 Z3110 57)⟩,⟨Z506,Z1723,Z2404,Z3496⟩,⟨(R u71 Z749 71),(R u101 Z1899 101),Z2606,Z3915⟩⟩,⟨⟨⟨Z156,Z4085,Z156,Z156⟩,Z999,Z2170,(R u56 Z2808 56)⟩,⟨(R u71 Z363 71),(R u96 Z1225 96),Z2333,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R (R Z572 u28 28) u140 140),Z1755,Z2439,Z3635⟩,⟨(R u96 Z796 96),(R u101 Z1939 101),Z2650,Z3935⟩⟩,⟨⟨⟨Z186,Z4105,Z186,Z186⟩,(R u85 Z1053 85),Z2223,(R (R u56 Z2882 56) u184 184)⟩,⟨Z440,(R (R u91 Z1392 91) u95 95),Z2354,(R u96 Z3294 96)⟩,⟨(R u77 Z632 77),Z1818,Z2485,Z3696⟩,⟨(R u85 (R u65 Z856 65) 85),(R u56 Z2025 56),(R u56 Z2666 56),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3966,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u26 Z873 26),Z2033,Z2689⟩,⟨⟨Z191,Z4112,Z191,Z191⟩,(R u93 (R u85 Z1067 85) 93),(R u60 Z2229 60),(R u57 Z2921 57)⟩,⟨(R u26 Z450 26),(R u96 Z1437 96),Z2362,Z3318⟩,⟨(R u77 (R Z647 u69 69) 77),(R Z1839 u164 164),(R u57 Z2493 57),Z3746⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3988,(R u1 Z39 1),(R u1 Z39 1)⟩,Z906,(R u121 Z2100 121),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z305 7),Z4132,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1129,Z2251,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z481,(R u96 (R Z1658 u94 94) 96),Z2380,Z3386⟩,⟨(R u7 Z710 7),(R u37 Z1879 37),(R (R Z2565 u58 58) u178 178),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z970,Z2147,Z2786⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4156,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1194,(R u37 Z2287 37),Z3167⟩,⟨Z526,Z1729,Z2414,Z3545⟩,⟨Z769,(R u37 Z1907 37),Z2627,Z3920⟩⟩,⟨⟨⟨Z161,Z4090,Z161,Z161⟩,Z1008,(R Z2194 u171 171),Z2824⟩,⟨(R u71 Z368 71),(R u26 Z1294 26),Z2341,Z3229⟩,⟨Z592,Z1761,(R (R Z2460 u64 64) u176 176),Z3647⟩,⟨Z802,(R u37 (R u7 Z1962 7) 37),(R u60 Z2655 60),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3970,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z878 26),Z2055,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z267,Z4116,Z267,Z267⟩,Z1089,(R u60 Z2233 60),(R u57 Z2925 57)⟩,⟨(R u26 Z454 26),Z1520,Z2368,Z3324⟩,⟨Z668,Z1852,Z2511,Z3756⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3992,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z915 u90 90),Z2112,Z2762⟩,⟨⟨(R u7 Z315 7),Z4138,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1146 7),Z2258,(R u121 Z3036 121)⟩,⟨(R Z490 u90 90),(R u37 (R u1 Z1677 1) 37),Z2385,Z3425⟩,⟨(R u7 Z723 7),(R u101 Z1889 101),(R Z2588 u122 122),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4016,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z982,Z2156,Z2798⟩,⟨⟨(R u7 Z339 7),Z4167,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1203 u32 32),(R u101 (R u77 Z2311 77) 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z538 91),Z1737,Z2424,Z3608⟩,⟨(R Z779 u32 32),(R u37 Z1911 37),Z2643,Z3924⟩⟩,⟨⟨⟨Z178,Z4094,Z178,Z178⟩,Z1017,Z2211,(R Z2855 u120 120)⟩,⟨(R u1 Z389 1),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2345,(R (R Z3234 u64 64) u191 191)⟩,⟨Z596,Z1787,Z2468,Z3665⟩,⟨Z811,(R u101 (R u71 Z1988 71) 101),(R u56 Z2659 56),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3974,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 Z882 26),(R u57 Z2067 57),(R (R Z2722 u21 21) u181 181)⟩,⟨⟨Z285,Z4120,Z285,Z285⟩,(R (R Z1099 u21 21) u150 150),(R u60 Z2237 60),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u26 Z459 26),(R u96 Z1650 96),Z2372,Z3351⟩,⟨(R (R Z676 u13 13) u142 142),Z1867,(R u121 Z2525 121),Z3810⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3998,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z938 u27 27),Z2135,(R u56 Z2767 56)⟩,⟨⟨(R u71 Z320 71),Z4142,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1161 71),Z2267,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z494,(R u101 (R u65 Z1703 65) 101),Z2392,Z3471⟩,⟨(R u71 Z740 71),(R u101 Z1895 101),(R Z2592 u122 122),Z3912⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,(R (R Z995 u28 28) u148 148),(R Z2167 u122 122),(R Z2803 u120 120)⟩,⟨(R u7 Z343 7),(R u96 Z1219 96),Z2329,(R (R Z3205 u122 122) u125 125)⟩,⟨(R (R Z569 u28 28) u140 140),Z1752,Z2434,Z3613⟩,⟨Z791,(R u101 Z1936 101),Z2647,Z3928⟩⟩,⟨⟨⟨Z183,Z4102,Z183,Z183⟩,Z1022,Z2220,(R u56 Z2875 56)⟩,⟨(R u77 (R u65 Z418 65) 77),(R (R u91 (R Z1389 u89 89) 91) u95 95),Z2349,(R (R Z3260 u95 95) u125 125)⟩,⟨(R u93 (R u77 Z628 77) 93),Z1813,Z2482,Z3689⟩,⟨(R u65 Z840 65),Z2011,Z2663,Z3952⟩⟩⟩,⟨⟨⟨⟨Z35,Z3980,Z35,Z35⟩,Z894,(R u57 Z2080 57),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z290,Z4128,Z290,Z290⟩,(R u85 Z1108 85),Z2241,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨Z470,(R u96 (R (R Z1654 u94 94) u95 95) 96),Z2376,Z3375⟩,⟨(R u77 Z685 77),(R u37 Z1873 37),Z2551,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4006,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z952 91),(R (R Z2142 u58 58) u170 170),Z2771⟩,⟨⟨(R u71 Z328 71),Z4148,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1174 71),(R Z2274 u124 124),(R u57 Z3111 57)⟩,⟨(R Z519 u27 27),Z1724,Z2406,Z3500⟩,⟨Z758,(R u101 Z1901 101),(R Z2615 u179 179),Z3916⟩⟩,⟨⟨⟨Z157,Z4086,Z157,Z157⟩,Z1000,Z2185,(R u56 Z2811 56)⟩,⟨(R u71 Z364 71),(R Z1231 u120 120),Z2335,(R (R Z3210 u94 94) u122 122)⟩,⟨Z573,Z1756,Z2444,Z3639⟩,⟨(R u96 Z798 96),(R u101 Z1940 101),Z2651,Z3936⟩⟩,⟨⟨⟨Z187,Z4106,Z187,Z187⟩,(R u93 (R u85 Z1054 85) 93),Z2224,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u26 Z443 26),(R (R u91 (R Z1393 u89 89) 91) u95 95),Z2356,(R u96 Z3300 96)⟩,⟨(R u93 (R u77 Z635 77) 93),Z1822,Z2486,Z3706⟩,⟨Z864,(R u56 Z2028 56),(R u60 Z2667 60),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3967,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u26 Z875 26),Z2048,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z192,Z4113,Z192,Z192⟩,(R u85 (R Z1072 u69 69) 85),Z2230,(R u57 Z2922 57)⟩,⟨Z451,(R u26 Z1517 26),Z2365,Z3319⟩,⟨Z652,(R Z1842 u164 164),(R u57 Z2497 57),Z3752⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3989,(R u1 Z40 1),(R u1 Z40 1)⟩,Z909,(R u121 Z2102 121),(R u56 Z2757 56)⟩,⟨⟨(R u7 Z306 7),Z4133,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1135 7),Z2253,(R u57 Z3010 57)⟩,⟨Z484,Z1659,Z2381,Z3390⟩,⟨(R u7 Z713 7),(R u37 Z1880 37),(R (R Z2567 u58 58) u178 178),Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4011,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z971,Z2148,Z2788⟩,⟨⟨Z334,Z4157,Z334,Z334⟩,(R u56 Z1195 56),(R (R Z2299 u13 13) u173 173),Z3168⟩,⟨(R u91 Z529 91),Z1732,Z2415,Z3601⟩,⟨Z771,(R u37 Z1908 37),Z2630,Z3921⟩⟩,⟨⟨⟨Z162,Z4091,Z162,Z162⟩,Z1009,(R Z2195 u171 171),Z2832⟩,⟨(R u71 Z370 71),(R u26 Z1305 26),Z2342,Z3231⟩,⟨Z593,Z1763,(R (R Z2461 u64 64) u176 176),Z3651⟩,⟨(R u96 Z803 96),(R u37 (R u7 Z1971 7) 37),(R u60 Z2656 60),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3971,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 Z879 26),(R Z2058 u120 120),Z2700⟩,⟨⟨(R Z269 u5 5),Z4117,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1091,Z2234,(R u57 Z2926 57)⟩,⟨Z455,(R (R Z1524 u29 29) u32 32),Z2369,Z3325⟩,⟨Z671,Z1864,(R u121 Z2516 121),Z3757⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3993,(R u65 Z63 65),(R u65 Z63 65)⟩,Z917,Z2117,(R u56 Z2764 56)⟩,⟨⟨(R u7 Z316 7),Z4139,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1148 7),Z2260,(R u121 Z3037 121)⟩,⟨(R Z491 u90 90),(R u37 (R u1 Z1678 1) 37),Z2386,Z3427⟩,⟨(R u7 Z725 7),(R u101 Z1890 101),(R Z2589 u122 122),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4079,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z992 u28 28) u148 148),Z2161,Z2799⟩,⟨(R u7 Z340 7),Z1209,(R u101 Z2313 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z541,Z1749,Z2427,Z3610⟩,⟨(R Z782 u32 32),(R u37 Z1913 37),Z2644,Z3925⟩⟩,⟨⟨⟨Z179,Z4099,Z179,Z179⟩,Z1018,Z2217,(R Z2856 u120 120)⟩,⟨(R u1 Z402 1),(R (R (R u26 Z1313 26) u58 58) u154 154),Z2346,(R (R Z3235 u64 64) u191 191)⟩,⟨Z597,Z1788,Z2473,Z3666⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1997 71) 101),(R u56 Z2660 56),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3975,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u26 Z884 26),(R u57 Z2070 57),(R u101 Z2729 101)⟩,⟨⟨Z287,Z4121,Z287,Z287⟩,(R Z1102 u150 150),Z2238,(R u121 Z2936 121)⟩,⟨(R u26 Z460 26),(R u96 Z1651 96),Z2373,Z3352⟩,⟨(R u77 Z679 77),Z1868,(R u121 Z2529 121),Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4003,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z943 u27 27),(R (R Z2138 u58 58) u170 170),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z321 71),Z4145,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1165 71),(R Z2270 u124 124),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z497,(R u101 (R u65 Z1704 65) 101),Z2394,Z3472⟩,⟨(R u77 (R u71 Z742 71) 77),(R u101 Z1896 101),(R Z2593 u122 122),Z3913⟩⟩,⟨⟨⟨Z153,Z4083,Z153,Z153⟩,(R (R Z996 u28 28) u148 148),(R Z2168 u122 122),Z2806⟩,⟨(R u7 Z344 7),Z1220,Z2330,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R (R Z570 u28 28) u140 140),Z1753,Z2435,Z3632⟩,⟨(R u96 Z794 96),(R u101 Z1937 101),(R u56 Z2648 56),Z3929⟩⟩,⟨⟨⟨Z184,Z4103,Z184,Z184⟩,(R u85 Z1050 85),Z2221,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u77 (R u65 Z424 65) 77),(R (R u91 (R Z1390 u89 89) 91) u95 95),Z2351,(R (R Z3261 u95 95) u125 125)⟩,⟨(R u77 Z629 77),Z1814,Z2483,Z3690⟩,⟨(R u85 (R u65 Z843 65) 85),Z2022,(R u60 (R u56 Z2664 56) 60),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3985,(R u1 Z36 1),(R u1 Z36 1)⟩,Z897,Z2086,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z293,Z4129,Z293,Z293⟩,(R u85 Z1109 85),(R u60 Z2242 60),Z2999⟩,⟨Z473,(R u96 (R (R Z1655 u94 94) u95 95) 96),Z2377,Z3382⟩,⟨(R u77 Z687 77),(R u37 Z1874 37),Z2560,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4007,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z958 91),(R (R Z2143 u58 58) u170 170),Z2773⟩,⟨⟨(R u71 Z330 71),Z4151,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,(R Z2275 u124 124),(R u57 Z3116 57)⟩,⟨(R u91 Z522 91),Z1726,Z2408,Z3501⟩,⟨Z759,(R u101 (R Z1904 u69 69) 101),(R Z2616 u179 179),Z3917⟩⟩,⟨⟨⟨Z158,Z4087,Z158,Z158⟩,Z1002,Z2188,(R u56 Z2813 56)⟩,⟨(R u71 Z365 71),(R u57 (R u26 Z1244 26) 57),Z2336,Z3211⟩,⟨Z576,Z1757,Z2450,Z3641⟩,⟨Z799,(R u101 Z1941 101),(R u60 (R u56 Z2652 56) 60),Z3937⟩⟩,⟨⟨⟨Z188,Z4107,Z188,Z188⟩,(R u85 Z1056 85),(R u60 Z2226 60),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z444,(R u96 (R u91 Z1425 91) 96),Z2358,(R u96 Z3306 96)⟩,⟨(R u93 (R u77 Z637 77) 93),Z1825,Z2487,Z3742⟩,⟨(R u26 Z866 26),Z2029,Z2676,Z3959⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425682 ok2425682)
