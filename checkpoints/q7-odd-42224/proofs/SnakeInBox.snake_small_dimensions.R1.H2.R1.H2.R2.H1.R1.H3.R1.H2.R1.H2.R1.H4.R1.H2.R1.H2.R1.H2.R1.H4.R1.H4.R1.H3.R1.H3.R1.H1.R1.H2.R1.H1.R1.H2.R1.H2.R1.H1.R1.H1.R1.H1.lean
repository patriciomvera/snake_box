import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2450957 : Store4 := (node (node (node (node (node (lf 155653) (lf 819750800968704162) (lf 1761367) (lf 141304291885280)) (node (lf 1543675923) (lf 12953460881) (lf 140202699612319) (lf 3178833)) (node (lf 10671579283) (lf 137450900242586) (lf 57731273498665) (lf 139650191573046)) (node (lf 123705863938201) (lf 15369543813) (lf 1728691) (lf 123705863938201))) (node (node (lf 4630814725) (lf 8560081976655523119240) (lf 53332287348809) (lf 3326221)) (node (lf 10182728842672787832836) (lf 1466531) (lf 6913040483) (lf 3285391)) (node (lf 87971467575436) (lf 11732696719620923834398) (lf 7449976939) (lf 1753174)) (node (lf 11476983971) (lf 3837319128084159971336) (lf 16577781975) (lf 11476983971))) (node (node (lf 92918464454789) (lf 15906201741) (lf 123709622395033) (lf 3178789)) (node (lf 100615985488019) (lf 279253416822489110) (lf 486445941139456068) (lf 139648178307096)) (node (lf 12819112095) (lf 140200551833775) (lf 16980484331) (lf 139654889193596)) (node (lf 12148056227) (lf 6241755205) (lf 2056427) (lf 12148056227))) (node (node (lf 1433745) (lf 12819243183) (lf 68725718491165) (lf 3178821)) (node (lf 119309428007063) (lf 106115288719513) (lf 61029808136231) (lf 139649252048936)) (node (lf 35736342732817) (lf 141300197695649) (lf 1007715) (lf 35736342732817)) (node (lf 56628540153895) (lf 1728595) (lf 69826438225983) (lf 56628540153895)))) (node (node (node (lf 1204357) (lf 468400752277372964) (lf 4353854988144777773078) (lf 3187075)) (node (lf 10403111059) (lf 3691421747) (lf 1843297) (lf 3277139)) (node (lf 1286173) (lf 68723839311901) (lf 7047258185) (lf 1572928)) (node (lf 106113677861009) (lf 179226167279687) (lf 974951) (lf 106113677861009))) (node (node (lf 882795696314450053) (lf 163834346455083) (lf 5973401625) (lf 3260687)) (node (lf 30238247673875) (lf 32988906012708) (lf 6913024035) (lf 3187075)) (node (lf 2214846487) (lf 12953575583) (lf 16846266603) (lf 126458870415456)) (node (lf 1351717) (lf 8560262138234951729288) (lf 8523849851) (lf 1351717))) (node (node (lf 110511187435657) (lf 129754184630436) (lf 6241869907) (lf 3227943)) (node (lf 963870386419851410) (lf 531458844581478422) (lf 486445941139210276) (lf 126454307012636)) (node (lf 12819095703) (lf 35738356260897) (lf 1135037413930598604) (lf 12819095703)) (node (lf 11342749829) (lf 14027432133) (lf 68726792364093) (lf 11342749829))) (node (node (lf 3288473609) (lf 16040452267) (lf 53332690034775) (lf 3342661)) (node (lf 972865490711134344) (lf 101716973658265) (lf 4353927054535982366758) (lf 117659824472116)) (node (lf 53328528744465) (lf 1153027620231053472) (lf 811059) (lf 53328528744465)) (node (lf 10847144907794660253730) (lf 1522266157846519826) (lf 572024230268092478) (lf 10847144907794660253730)))) (node (node (node (lf 1089541) (lf 92919941079177) (lf 119311441649815) (lf 3260675)) (node (lf 945853788618670227) (lf 3691405331) (lf 436900847076180048) (lf 3244383)) (node (lf 51131384569877) (lf 35738356211759) (lf 128108608659657) (lf 125357748158536)) (node (lf 1335331) (lf 14362935495) (lf 8523800663) (lf 1335331))) (node (node (lf 40134925950981) (lf 1400995) (lf 5973286937) (lf 3277077)) (node (lf 47832447049751) (lf 101167217918116) (lf 15772475619) (lf 98966247473176)) (node (lf 4228112411) (lf 140200686117047) (lf 15772442795) (lf 1867876)) (node (lf 29139809902597) (lf 1794253) (lf 8523833435) (lf 29139809902597))) (node (node (lf 1207006482650996740) (lf 3288719399) (lf 14698569883) (lf 3244337)) (node (lf 18143619768329) (lf 9076653869361651925142) (lf 1062977070778040516) (lf 105564391079976)) (node (lf 18144022470681) (lf 35738289143840) (lf 1648378493627318318) (lf 18144022470681)) (node (lf 12148056197) (lf 1062963875027648652) (lf 68726725247036) (lf 12148056197))) (node (node (lf 5436219409) (lf 35737416622121) (lf 69825498701855) (lf 3260743)) (node (lf 972878685320454280) (lf 833265998702641304) (lf 131407143526567) (lf 105565330604086)) (node (lf 88521357631641) (lf 55530505183301) (lf 2023651) (lf 88521357631641)) (node (lf 127004935774371) (lf 14698602707) (lf 9445881521099733975230) (lf 127004935774371)))) (node (node (node (lf 1409392645) (lf 128104984289445) (lf 9076770979996205891734) (lf 3178761)) (node (lf 15944596496389) (lf 12148170899) (lf 123710025179297) (lf 3244397)) (node (lf 3394471143134332141580) (lf 69823350956063) (lf 128108541542600) (lf 139651399532616)) (node (lf 3615787041520735256611) (lf 44535120453641) (lf 7986667575) (lf 3615787041520735256611))) (node (node (lf 40134926082057) (lf 11879669901) (lf 123709622509721) (lf 3326231)) (node (lf 100615582834835) (lf 1499191) (lf 1876069) (lf 117657945423896)) (node (lf 6375858207) (lf 12819292319) (lf 68726792429645) (lf 138553901154406)) (node (lf 10773348921001831055364) (lf 5436448837) (lf 2072827) (lf 10773348921001831055364))) (node (node (lf 10537246853) (lf 4228243495) (lf 53332555816989) (lf 3244351)) (node (lf 396334361072549896) (lf 106115288719541) (lf 1062977070777794724) (lf 125355600674856)) (node (lf 53330676293663) (lf 141300197744825) (lf 139654017663150) (lf 53330676293663)) (node (lf 1368103) (lf 53331750363153) (lf 17181941996) (lf 1368103))) (node (node (lf 11879587985) (lf 12953460911) (lf 140202833862875) (lf 3244363)) (node (lf 10671595675) (lf 104465551409306) (lf 9076870068535266164902) (lf 125356540198966)) (node (lf 123705863954585) (lf 15369576645) (lf 2056403) (lf 123705863954585)) (node (lf 100617059360931) (lf 1769682) (lf 141304359002337) (lf 100617059360931))))) (node (node (node (node (lf 286725) (lf 1035923583082487970) (lf 47834326425623) (lf 141304291655872)) (node (lf 5570207763) (lf 106114751733905) (lf 1008928926708973726) (lf 3211601)) (node (lf 14698143899) (lf 1126004372394033306) (lf 7047274569) (lf 117660629778496)) (node (lf 106113677893777) (lf 1026932878649892996) (lf 1126035161941164210) (lf 106113677893777))) (node (node (lf 13221568645) (lf 8560118005452542083208) (lf 6510288983) (lf 3162383)) (node (lf 10182836929063844724740) (lf 1466515) (lf 7181475939) (lf 3309935)) (node (lf 10537353356) (lf 11732696719070564040734) (lf 7315742819) (lf 138552827412566)) (node (lf 15235080355) (lf 3837319128084159954952) (lf 16577781943) (lf 15235080355))) (node (node (lf 92919001325701) (lf 15906250893) (lf 1008925627905540248) (lf 3195173)) (node (lf 118209782145171) (lf 531458844581576742) (lf 486445941139456036) (lf 92369446043676)) (node (lf 10671579287) (lf 9371810785588483047582) (lf 16980484325) (lf 10671579287)) (node (lf 15369281699) (lf 7315497029) (lf 2056411) (lf 15369281699))) (node (node (lf 11678236816) (lf 16040468655) (lf 12839366271999406604316) (lf 3195205)) (node (lf 119309428072601) (lf 101717107875993) (lf 4353927054535982596166) (lf 100067638165556)) (node (lf 53328528777233) (lf 869299194036617376) (lf 1007699) (lf 53328528777233)) (node (lf 56628540137507) (lf 6107619411) (lf 572024230805094494) (lf 56628540137507)))) (node (node (node (lf 1335429) (lf 468396903785332744) (lf 4353827965996922093590) (lf 3195139)) (node (lf 12013723795) (lf 3557187619) (lf 53332690051161) (lf 3342675)) (node (lf 33537319477275) (lf 68723570810909) (lf 7047258153) (lf 138551351017536)) (node (lf 123705863905425) (lf 179227241021511) (lf 974935) (lf 123705863905425))) (node (node (lf 1122313) (lf 11745452195) (lf 6510288969) (lf 3293455)) (node (lf 30238650343447) (lf 32988906012692) (lf 15504023779) (lf 3219847)) (node (lf 4228128799) (lf 17114341567) (lf 15906726059) (lf 1835104)) (node (lf 29139809902627) (lf 8560262142083443753096) (lf 8389615723) (lf 29139809902627))) (node (node (lf 110512261177481) (lf 129754184630412) (lf 6376087579) (lf 3309863)) (node (lf 1253401) (lf 105015642742935) (lf 130307766132933) (lf 1277980)) (node (lf 14966579351) (lf 35738356162593) (lf 1957999) (lf 14966579351)) (node (lf 15369314469) (lf 15906480325) (lf 68727664902236) (lf 15369314469))) (node (node (lf 5435957257) (lf 12819226791) (lf 69825498701915) (lf 3162439)) (node (lf 972878685320454294) (lf 106115288604825) (lf 131407277777123) (lf 125356405981236)) (node (lf 53330676293657) (lf 9445602264933327044768) (lf 679987) (lf 53330676293657)) (node (lf 10847144912193109418018) (lf 1761491) (lf 572022031244836926) (lf 10847144912193109418018)))) (node (node (node (lf 1409359877) (lf 97318121824393) (lf 9076798002144061571270) (lf 3285391)) (node (lf 15944596496403) (lf 12282405043) (lf 436900847076180000) (lf 3277151)) (node (lf 2213753419977885646860) (lf 35738356211743) (lf 128108608659625) (lf 126457259802696)) (node (lf 2617548835) (lf 15436677319) (lf 8523800631) (lf 2617548835))) (node (node (lf 22541666230281) (lf 15771984035) (lf 15101272279) (lf 3326229)) (node (lf 10256777031044749778962) (lf 12349513906) (lf 15504007331) (lf 100065759117336)) (node (lf 6375596059) (lf 140200686117039) (lf 9224444023324234498218) (lf 138553766936676)) (node (lf 55528894308389) (lf 1925339) (lf 17114833147) (lf 55528894308389))) (node (node (lf 86321394720901) (lf 4228259887) (lf 16846119067) (lf 3309873)) (node (lf 144128933447761928) (lf 9076626847213796245654) (lf 1062977070778040484) (lf 109962437656616)) (node (lf 35736342749213) (lf 35738289045536) (lf 140203773485287) (lf 35736342749213)) (node (lf 15369412773) (lf 1712209) (lf 140754468946156) (lf 15369412773))) (node (node (lf 9731940489) (lf 35737416572945) (lf 69825364451415) (lf 3342663)) (node (lf 1269787) (lf 864792845495894168) (lf 9076870068535266394278) (lf 109963377180726)) (node (lf 106113677910173) (lf 55530236715013) (lf 2023635) (lf 106113677910173)) (node (lf 100617059377319) (lf 14430134419) (lf 9445881521099197104318) (lf 100617059377319)))) (node (node (node (lf 2483134469) (lf 128104984289417) (lf 9076798002144061472918) (lf 3178765)) (node (lf 29139004497941) (lf 1499315) (lf 1153045214564909216) (lf 3309933)) (node (lf 88521223397517) (lf 69823216672815) (lf 128108541313192) (lf 123159664394326)) (node (lf 11208532131) (lf 44535120437257) (lf 17114783975) (lf 11208532131))) (node (node (lf 9740061028098951421956) (lf 15906250923) (lf 15101272265) (lf 3195163)) (node (lf 118207768879251) (lf 34638307680279) (lf 57731139264549) (lf 125354526933016)) (node (lf 3468267126628559306774) (lf 17114325175) (lf 1639370194860933196) (lf 139653412798566)) (node (lf 10773348927598900822020) (lf 6241787981) (lf 17114816747) (lf 10773348927598900822020))) (node (node (lf 13758603405) (lf 7449468967) (lf 68725718605853) (lf 3277119)) (node (lf 396334361072533512) (lf 101717107974313) (lf 1892455) (lf 126455112319016)) (node (lf 18143888220177) (lf 141300197744817) (lf 1007735) (lf 18143888220177)) (node (lf 30239321546787) (lf 1513254010118275088) (lf 2089087) (lf 30239321546787))) (node (node (lf 14027071633) (lf 106114751783081) (lf 140202833862871) (lf 3260747)) (node (lf 10537361555) (lf 137451705614506) (lf 9076870067985174806694) (lf 126456051843126)) (node (lf 123708011454623) (lf 13490495621) (lf 2056371) (lf 123708011454623)) (node (lf 127005338427555) (lf 14497235140) (lf 141304359002305) (lf 127005338427555))))) (node (node (node (node (lf 286739) (lf 1384489) (lf 52232641372183) (lf 141304157438144)) (node (lf 1812127763) (lf 864788446912512144) (lf 1144037465621479582) (lf 3342673)) (node (lf 14698111123) (lf 35738221977629) (lf 7047274537) (lf 125357211287616)) (node (lf 123705863938193) (lf 1630279) (lf 2023543) (lf 123705863938193))) (node (node (lf 13221601413) (lf 8560118009301034123400) (lf 53332287348761) (lf 3211535)) (node (lf 10182836931262867980292) (lf 1482805) (lf 6778806307) (lf 3342703)) (node (lf 10738704524) (lf 12953575607) (lf 7449960547) (lf 139652339056726)) (node (lf 15235113123) (lf 128107668906181) (lf 16577650871) (lf 15235113123))) (node (node (lf 110512261111941) (lf 15906152589) (lf 1794139) (lf 3309861)) (node (lf 118209782210711) (lf 531458844581576726) (lf 468429893160960036) (lf 100066027552796)) (node (lf 12819095707) (lf 1581121) (lf 15906676941) (lf 12819095707)) (node (lf 125906229436579) (lf 7315628109) (lf 2072701) (lf 125906229436579))) (node (node (lf 1187857) (lf 11745452199) (lf 12839492372788972978204) (lf 3227973)) (node (lf 119309428007049) (lf 106115288703145) (lf 4353927054535982596134) (lf 105565196386356)) (node (lf 53330676293661) (lf 1153027620231119024) (lf 1007667) (lf 53330676293661)) (node (lf 56628540203047) (lf 5839151123) (lf 572024230805094462) (lf 56628540203047)))) (node (node (node (lf 1335443) (lf 468400752277372936) (lf 4353854988144777674774) (lf 3227907)) (node (lf 12013756563) (lf 3557187603) (lf 53332690051153) (lf 3195229)) (node (lf 33537051025429) (lf 1423172670715232284) (lf 57731139051561) (lf 139650862661696)) (node (lf 123708011454617) (lf 179227241136199) (lf 974903) (lf 123708011454617))) (node (node (lf 22541666164741) (lf 1433771) (lf 53332287234073) (lf 3326223)) (node (lf 47832447000599) (lf 29140413874196) (lf 15772459235) (lf 85772107743256)) (node (lf 6375612447) (lf 106115691372719) (lf 16846282987) (lf 138553498501216)) (node (lf 55528088969251) (lf 876621) (lf 8389615707) (lf 55528088969251))) (node (node (lf 110512261243017) (lf 129753781928076) (lf 4501428942933745877018) (lf 3195179)) (node (lf 18143619768341) (lf 7010591510958326464662) (lf 128108474179749) (lf 98967321215016)) (node (lf 8191210140627843104918) (lf 35738221944865) (lf 69826438324327) (lf 8191210140627843104918)) (node (lf 125906229469349) (lf 13758931085) (lf 68727664902204) (lf 125906229469349))) (node (node (lf 3288604689) (lf 16040583343) (lf 69825498701911) (lf 3211591)) (node (lf 972878684850667656) (lf 864792845495992488) (lf 135805726957799) (lf 1474612)) (node (lf 53330676293649) (lf 1153027619828400288) (lf 549504032302579762) (lf 53330676293649)) (node (lf 96218610196643) (lf 1794259) (lf 140204578824383) (lf 96218610196643)))) (node (node (node (lf 2483101701) (lf 101716168335497) (lf 8191327264458147414166) (lf 3326211)) (node (lf 29138736029715) (lf 1482931) (lf 436900846807679008) (lf 3293535)) (node (lf 3394345040695296950284) (lf 69823350956087) (lf 128108608430249) (lf 1638472)) (node (lf 3422855203) (lf 15436792007) (lf 7986798679) (lf 3422855203))) (node (node (lf 40133852274697) (lf 1925291) (lf 14564384969) (lf 3211543)) (node (lf 10256777044239291965458) (lf 12148162724) (lf 15772442787) (lf 105563317338136)) (node (lf 4228112407) (lf 140200686117023) (lf 1941613) (lf 139653278580836)) (node (lf 55528088969221) (lf 15705260236) (lf 16980599019) (lf 55528088969221))) (node (node (lf 9731940485) (lf 7449485359) (lf 1126021967331868826) (lf 3195197)) (node (lf 396334361072549908) (lf 9076653869361651826838) (lf 1044961022799544484) (lf 117659019165736)) (node (lf 35736342749209) (lf 35738154827808) (lf 140203773452463) (lf 35736342749209)) (node (lf 15369281669) (lf 53331750395977) (lf 17181942010) (lf 15369281669))) (node (node (lf 10805715085) (lf 1369129474381430800) (lf 12913153249393756520478) (lf 3162443)) (node (lf 1270064574955216914) (lf 864792845361676440) (lf 8781695141208057757862) (lf 117659958689846)) (node (lf 123705863954589) (lf 1459208065542299652) (lf 2023603) (lf 123705863954589)) (node (lf 127005338443943) (lf 14698569875) (lf 9445881518900173848766) (lf 127005338443943)))) (node (node (node (lf 2483200005) (lf 6789194545579406164104) (lf 9076798001593970114710) (lf 3195149)) (node (lf 29138736029701) (lf 12282388643) (lf 1153045214162190496) (lf 3211631)) (node (lf 87971467575436) (lf 69823216672799) (lf 128108407095464) (lf 125358687682646)) (node (lf 11476967587) (lf 3837319128084159971396) (lf 17114783959) (lf 11476967587))) (node (node (lf 9740205152083120300036) (lf 11476967565) (lf 15101272217) (lf 3277083)) (node (lf 100615985504407) (lf 30239992635415) (lf 59930162520101) (lf 1245208)) (node (lf 10805829787) (lf 17114325167) (lf 139104127639781) (lf 2064508)) (node (lf 11342749859) (lf 7315529805) (lf 17114816731) (lf 11342749859))) (node (node (lf 148437157003280) (lf 7449600047) (lf 68725987057741) (lf 3309887)) (node (lf 88520954929289) (lf 101717107974297) (lf 61029942616135) (lf 1376296)) (node (lf 35736342732825) (lf 141300197744801) (lf 974947) (lf 35736342732825)) (node (lf 30239724216359) (lf 123159329734856) (lf 69827243663455) (lf 30239724216359))) (node (node (lf 7674638256168252833928) (lf 12953460905) (lf 140202833862815) (lf 3293515)) (node (lf 120407060603027) (lf 137451705614490) (lf 1908841) (lf 1490998)) (node (lf 88521223381137) (lf 15369609413) (lf 1859795) (lf 88521223381137)) (node (lf 127005875298467) (lf 1720516) (lf 141304358772929) (lf 127005875298467))))) (node (node (node (node (lf 141839281831940) (lf 26940786663461) (lf 4353854988144777773126) (lf 3162371)) (node (lf 5570224147) (lf 1466419) (lf 1144037465621446814) (lf 3227987)) (node (lf 981871590655615122) (lf 68723839311925) (lf 57731273269289) (lf 126456722931776)) (node (lf 123708011454621) (lf 56630687899719) (lf 1040503) (lf 123708011454621))) (node (node (lf 13221798021) (lf 8560118009301034107016) (lf 5973401673) (lf 3244303)) (node (lf 1237015) (lf 33538661720085) (lf 7181492323) (lf 3252619)) (node (lf 1302559) (lf 12953575599) (lf 16040960235) (lf 125359358771296)) (node (lf 8338730055520019054755) (lf 8560226109437932765320) (lf 2056315) (lf 8338730055520019054755))) (node (node (lf 92919001391241) (lf 96768433094796) (lf 6376104027) (lf 3211559)) (node (lf 963857191877664914) (lf 531454995955236886) (lf 486444291670442020) (lf 105563585773596)) (node (lf 14966579355) (lf 35738356260913) (lf 16980484301) (lf 14966579355)) (node (lf 12148088997) (lf 7315496973) (lf 68727732019293) (lf 12148088997))) (node (node (lf 2214731785) (lf 12819226795) (lf 1826911) (lf 3260741)) (node (lf 828750302635278472) (lf 106115288703129) (lf 4353900032388126785574) (lf 109963242962996)) (node (lf 35736342700049) (lf 1153027620231119008) (lf 811091) (lf 35736342700049)) (node (lf 10846928735012546469922) (lf 6107586579) (lf 572024230804963390) (lf 10846928735012546469922)))) (node (node (node (lf 10872832132) (lf 468400752277356552) (lf 122610110881943) (lf 3252619)) (node (lf 14161240211) (lf 3691405347) (lf 53332690051105) (lf 3277149)) (node (lf 33537319477269) (lf 1564735) (lf 7047028777) (lf 117661166649416)) (node (lf 123708011454609) (lf 127008023060679) (lf 8523800679) (lf 123708011454609))) (node (node (lf 40133852209157) (lf 15772016811) (lf 6510288921) (lf 3178773)) (node (lf 47832446984211) (lf 32988905898004) (lf 15369789603) (lf 92369177608216)) (node (lf 2080595991) (lf 106115691372703) (lf 16040943787) (lf 139653010145376)) (node (lf 55528894275619) (lf 181426532859980) (lf 8523833451) (lf 55528894275619))) (node (node (lf 900803498022609028) (lf 129754184581260) (lf 14967070875) (lf 3178801)) (node (lf 13745439023113) (lf 9076653869361651925158) (lf 130307497435301) (lf 100066832859176)) (node (lf 1318945) (lf 35738289143856) (lf 69826438291503) (lf 1318945)) (node (lf 125905424130181) (lf 15906480269) (lf 68727664771132) (lf 125905424130181))) (node (node (lf 5436088337) (lf 1450033) (lf 53332690001951) (lf 3227975)) (node (lf 7969822190145161576584) (lf 864792845495992472) (lf 131407277777095) (lf 138550545711156)) (node (lf 87045020344130017658339344) (lf 1613893) (lf 2056439) (lf 87045020344130017658339344)) (node (lf 100616656707747) (lf 1728659) (lf 9445881521099734106302) (lf 100616656707747)))) (node (node (node (lf 4630585349) (lf 97318121808009) (lf 9076798002144061571222) (lf 3350935)) (node (lf 29139004465171) (lf 12148170915) (lf 436899747296051232) (lf 3318163)) (node (lf 3394471143134332141588) (lf 69823350956079) (lf 128108474212521) (lf 138551887888456)) (node (lf 6644080675) (lf 1646665) (lf 7986798647) (lf 6644080675))) (node (node (lf 40134926016521) (lf 11879669925) (lf 14564384921) (lf 3277079)) (node (lf 87421443301523) (lf 12349513892) (lf 1053968771944571042) (lf 109961363914776)) (node (lf 6375596055) (lf 12819292335) (lf 68726792478821) (lf 1884262)) (node (lf 55528894275589) (lf 1679437) (lf 16980599003) (lf 55528894275589))) (node (node (lf 10537279629) (lf 7449468971) (lf 68725987057755) (lf 3211583)) (node (lf 396330512580509704) (lf 9076653868811560468630) (lf 1062975421309026468) (lf 123156577386536)) (node (lf 53328528793625) (lf 106115691389089) (lf 131407344877742) (lf 53328528793625)) (node (lf 125906229436549) (lf 53331750395921) (lf 16980590828) (lf 125906229436549))) (node (node (lf 14026940553) (lf 11879702697) (lf 12913288357382577635358) (lf 3195211)) (node (lf 87421711769747) (lf 12013887643) (lf 9076843046387410583718) (lf 123157516910646)) (node (lf 106113677910169) (lf 1459221259950268420) (lf 2056419) (lf 106113677910169)) (node (lf 127005875314855) (lf 14497235140) (lf 9408965512754617893054) (lf 127005875314855)))) (node (node (node (lf 4630683653) (lf 8560118009301034123428) (lf 1777753) (lf 3260685)) (node (lf 29139004465157) (lf 12282388627) (lf 1859683) (lf 3244399)) (node (lf 10738704538) (lf 11732417495893667069982) (lf 1925227) (lf 126458199326806)) (node (lf 15235063971) (lf 3837319124235667931144) (lf 17114783927) (lf 15235063971))) (node (node (lf 84122371432581) (lf 15906201765) (lf 14564270233) (lf 3178785)) (node (lf 118209782161559) (lf 34638307581975) (lf 59930430971941) (lf 138548666662936)) (node (lf 10805829783) (lf 17114325151) (lf 15906726117) (lf 2080894)) (node (lf 125905424130211) (lf 5436448781) (lf 2089211) (lf 125905424130211))) (node (node (lf 1302673) (lf 11879702695) (lf 68725987057693) (lf 3350935)) (node (lf 119307817394327) (lf 106115288719529) (lf 61029808365639) (lf 138549740404776)) (node (lf 53328528777241) (lf 141300197695665) (lf 974899) (lf 53328528777241)) (node (lf 56628003282983) (lf 114912656949392) (lf 69827243663423) (lf 56628003282983))) (node (node (lf 1204243) (lf 11879653521) (lf 140202699612375) (lf 3342667)) (node (lf 14698127515) (lf 137451705548954) (lf 7047274597) (lf 138550679928886)) (node (lf 106113677893785) (lf 13758931077) (lf 1859763) (lf 106113677893785)) (node (lf 127005875364007) (lf 1769668) (lf 141304224555201) (lf 127005875364007))))))
set_option maxRecDepth 524288 in
private def p2450957 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1832449c5c302061fd2448c88f04960f341fe488f87960ff2446c29b0676222e2df82fa8f2b16fc3ca46ab84f20a0435547a18aea1e823e8c46b08da19fc30986270c2a12942b640b785460fbc05b810101211aae3cd806301f20be2354c5d10b9a116c23085ab0cf11a9e15083008d4315e41fd469781e2039c21b80c88d2b16041fe44f985120b1227ac4f50ae213e2346c105001d1a2e150800e837320fc30686410cf214e40dc465f8b6e222a30ac65f0c2918e632f86388c67197c31946218cbe18821d7c697075d017634b805c8d131a5c34a40078d42001a333c6a10ccd187e350861e87d31a9c1f446498d4e1922337c6a70cdd1a1e35587d08c171aac305467d8d561a32331c6ab0cc5195635586548c3b1aac30e46238d52188a335c6a90cd50fa634383e88c571a2c1f446278d120fa21d7c67d075d0176315805c8c47188c02e46118c4e0172003c611000d185630a80068f6f0b8c3db433985360ce23eec5c30fb9222e1f684548fc313fc3f047cf85361f3a444c2970f55221e25084e485ff0bfc02e47df800e1f7c31a4629851a0a2c0d8860c863f18a418f460b8c16001a442c0410439220e0f0820a9103142c398426180d6083a03cc07904c121fe25781a690fb15a4261487b81860b42303c0070372181c354864090f3130c2b482ac90ef08c417d469d8b820bea119c233034d19de1d785510cee1aac34e40c58b4a031416848758616173a439c04d01e121c614d886f8b8208d417d486d8b52172a435c1b30e61218e2e085270a5617bc2ba82fa8c7f076c0cc416f80ba05bc31186a90c7d106e2fe8862882b10542b9841a90d3093c29582468c871aac321465b864218a632d805c85ff1a8431442f985fe15ec17c47018b0e1c02433c2890ebd1bd62c5858d0de9219614482c2823b015c08e486386560da2430c30b0551217e144875a90bb12ac269485b83660ab242cc1cb0956135242bc0bf082d1ede16882cf017a1eda42ac1f3059d1cee2c3873a865b0cbc19680628f2f0a0c3cb48538b3e17cc2f8857b0a5a0b3c0fb85568beb011c03e45f38bea15bc2f948518faa0aa2427c55f055521362d485ce909706f41188246909308c40d3484781f6047a422c7d5055511a61f18469080d210e2d485e69083015c0be8124907f1aa430380068ccb1a9c332483d8616174241dc0a708151e6616f8798907309f41b2483787fa0ffc1f58442906b117c2e74833860e1c3233fc67f075d20c61f583fa905f026c155482d83b20b5a415c5350bad20a614482c687ef15cc1fb482787d610d41fc4825860e0aa2411c3d90741208614a82b4903f129c2548750903b02ac054860e903702b42cc82c49033060c3cd4817850209e4031480b885a202a40ac0ad01a91896312805c90271284271481180b6093205dc0bb0121203e0b283548e03163438046798cf20eba406c48f01a9202e0af88098072036a39dc5890e75201e06e821c900b07bc167468f86fa135a33dc68f0c270ebc309867a9007016c1274801807210c406b47ff814e03523f1c4ab0a261f8a3fec4ab0b420e3c28884f68ebf165c3af47fb8a26087a3fcc5910b521f0a3fbc1e10a0e082a3fac29b064a0bf23f9c2e70ed50c8e02e83230cb718a4350865a8fe301e4031462f800e028430386a90c5d1fbe1be83f68fdb0fb41fe47eb89560de428884d48fd3073c1c084d48fcf02f403147e587da0fda3f1c1bf09a519d603c826300c518263048675075d1f8625084c28fbf1aac30547dd85fa113c2fb47db8b5217323ecc5270ab209b413482fa8bd7148429284c08bd317ac2ad85e88faf157c2b285e68fab15942e743398f9e018c07c833905f91f3e11687ce8fa70de426847818bf61e023e8c677075d1f3e19b82fa8f9b071c3b5474f867a1d3a3e5c47b0b3a17c23e4c23106011f1e1f583f88f8b16e42df87408f370c9c3cd47c388da179a3e0c13d0f630bf418081410f611efe13b80628f7b0cec16847bb8afa0fe2112c2250336089a3dcc32505a11ede0f980628f6b0c1c35f47b3860e0d523d8c26700c51ebe1f5859d08311eb625584d08f57070415a47a983ee088a338c6a10ce11e9e1f782a301211e961c785a108311e8e2d985d48f4315bc17e479f86f213523cec4a109fe13123cdc32900c51e660f98799065a0b562ba82d484c309840a080628f330cb4166479784f6018a3cac32b05f91e4e14b82b08f230fb41fc463b8d5618ea3c7c27d0e111936355864c8f1b0de4268878b8afa0fda076c43f01d91e2617382e90da11e1e0a381068f0b01741d786250d5619da3c1c2cf05a6052406347818b66174a3bfc3eb08311df614c82b28ef70e041fe477982ca124a3bbc46d09251dd60f084e48ee710a4387477187d6104a3b7c5350b991db61f783f8839b07343b5c29505611da61f0856c8ecf00ac06c403d80ba00f431186a90c311d962cb84e50ad20b1a316c6730c2f017430b862c8ec7117c249476182f6063c031475f83c20b0a3aec3eb08391d2e2cb874a8eb706cc154475982d60d423abc16506a10fd61fa85828c1f001c02e860b0d561892306c0070c1e18323aac28905551d4e14482ac8ea3001c1d7860d0d4e19e23a7c33f00c51d360c2817500c51d2e0f084e50ad20b0a3a4c4090ad60b123a3c423085e1ae23a2c37907ed1d0e39884ff0e6d) (ReplayFast.packedGroup 6 0xb243fb820d051e06d41398271103927ee07f812293f315f426849f7806625f2450c37f114127061f589c087e712d41f9480f860a203a450c02511411d262cc8748926b166449a490d8b3224324e5c2df139521be150886e91530c24454488584fe2212022c51700890d062cf834087e70a8411940bb87e602ea3e0c05f0f8110762d2841c936f17044db49f5824a047c02c80fb001d27ce11682fa93e308d418043c7878e04621efc373036e13121e4c3c907bd271e2b884d285070a0c4e349ef864a0a6c1674885839222124f6c5a5018d247e236846b123d24b6289892c818b0cb4062806293d70a6c0f989e9866e0b3a4f3c4b303e213ca20ec3f3018610724f2c3d902da125a4f1c3d90929278607d812293bf26bc4b649dd87b20e8a1b8c37106e61d424edc2d302920b3a4ecc5a90bc527561c089d493af057c22f8496868307cc1a082ce900b0a7440249d58fd2274e2be83fc91fb0fbc1fe440b91fa102a063c089018d272e14d8325059e07cc13e89ca93a3163c18b854f0bc9011602281cf044d273e2dc82d4939b1a041ed49cb93120d8a225c44b01e9272623885e681830a7c196806301820b424e3c04b044d050e0b589b8818f050c06349c5887e0ffa4e1c09d005e036a4e0c43307f121d62d4845f10e926fe18583050e1526f62d488349377073c0df800e85ab0a5417e42cd85aa0b324dcc039085a036a4dbc5c30769099e133826b034d1e062a1878087e316f42ce83f08f2707143c949b5853226ce17382b2936306cc1468095055926be2d585370b99116622c846b092526b633c86270b5e15b247dc4a311f526ae05c80ec935302fc2d284370efd269e22f830b013621124b7c45b12dd255e18582af0552025c04f856505161f5430685cd08b611844ab49a5821e044424b47e78b461f9a4d1c2870551268641584c2933f20fc3308374933b117c428499b86161f6a428c30b10a11ea617187a89333131426183c306e9265e1298497092601c409c86108c931924308499584aa094427249938ad21d6a4c5c1af036e22544c54991812e0aaa4c7c2a90ad213124c6c1af0c19262e15580970c1526260c1817300c5261e03580670929261647e8406905f0a244174983870e101a4c0c289055125fe144881a80c30184027497d82d203624bdc1dd03b6183a4bcc56b0815239647280d892ef0c4c188820b041a06d40d68273103a189448782c692eb07844b9c3150b2621924b4c28912d20d3a4b8c45712df16b42e7496d8b9e17341e2896b88ae19e24b4c2c3040e0aa24b3c14f06c525961a7835512520c440b6878492c709cc0b6835492c3026c157495f855e0aa44aec09d1129256e31286110c16225404a82aa90fb21f41544959928e13024abc5370cf125560d984c892a706cc104495186f20ffa4a7c317129b0c643c2494b86de0ff2314c2af0c520aaa4a4c15f0ec5251e2b085ca928b0dbc2604943853a168c0fe82d692830c141a8493f870e13a249dc5af127524f61b98894927716c43c24415814e105249cc5b10bc524de1bd83fa926b02b4212881b0ad61022499c09b101524c61c384e2925f05ac1a9492d895613da495c58107f124a6189892782b20d42492c60b0cda0e22491c1b7055921de150887692430a8c07d82fc8f730a6c3dc491f8712247633786789237064c27249198116032248bc02d0132036a48ac5650bc91f9e170832d059e0b440ff87e692270f8c1f2875092230a7414f800e921f0a3c148860a921b02b4164478b86f21e2c26a490b83c20832484c3150b26179a483c59108da178a09bc129026e124a482c25b04aa0822481c1bb0415240612a867691ff128c26048fd8ace139a47dc679094a183247cc3850839239615f820c8d3709c418b834e8ca7189402e860b0ca609d447243af8a760ebc34d48f780da036a0b3c27302ce0d5247ac039073d118e33d846291e700e41d048f1819e082a477c299001d236625288d887e30fc42c1464f8c9e09d2455c2c311560b12476c1670c2123ae25784d691d300b40da820e91cf016401448e5841e064c10648e382be0352470c36f09ad056e019815b01b5237e0b5835491bb0c7418d862491b706cc43c48d9835a130a46bc13501a9235610480150419234e01c820a91a312a427348cf8526233616c82b291970ad415b829305e517e639f85f90e5523262a18730918f17fc39548c58bf61cfa461c5430bad1f7e139816706a516d63ef80b4825b04ac09685e68a7b16d429e85d69183076445fc0a705ad22f618b83190c2118261ed86090d0122ee1b784c484c7098c2ab48b987b20f5445947c38b221f0a45bc6110cde0e2a45ac59703c2140425084e6916711ac2388784916300cc0b480da915f00b410545d98a8e15041da45b78baa17642da85b70a8e0ed2456c57d082522ae0ee81db103918b6316838c9153117c0b28116914f050c04480c8914b015c12342158af20fe2075c1d9058e029c074821501d5227e19282e111460d8c13c8817017a227a451c27d05d60d8a450c381004e1524127489f85360b34168856f0b460bec101c231040521be118869d07691dce151886f07691b06360842f0e5d1ae62e184548d6f1ae43b986b68d73109c21886b8913b10bc21586b6913712b42c1468b85461a2a44cc241047e00a244bc0ff0b861fd244ac28b051a)) (q (ReplayFast.packedGroup 6 0x27404a895d131a277a05ac58b0daa0fac2c686cf0b121b6c05a858509561bca14ec709053a1b042af86750e5a1c9c183875a8ceb02d406582a505ea156c2af842f02d61c1c33a871b109e0274388803906aa09cc1388351055219f406c47118f7e1c4238dc55f0eb61cca33ac58d0b0a0c1c33a871700720a6c19d82d1014e0362383c58b0ab61c1c41387bf0e391c1e2c588270e450a762c6858b0b121b0405a8585053a1ca437b87130e350a762c6858b0b1202d42c2829d0e0e1c0c378871389560fac379c5bf13d90a76217858b0b1205ac4d0829d0e2628b438f83eb0de50a762c389a10b1a162c2c284ab0e420fac3e283eb02d610bc2c685850de60a742c183f10b7628d61fe8a2786fa0ed2379c58b0b12143c01c835504e609c41fe835101b20dbc09a862d073d0a76379829d053e1dec00747c5860e19d43e289ec9343162c2c489a114421c7a4d0c4b90a2212ac3e98a2713422872513c30714421c8a4d0c55b0a2212ac3b787d28d831b7436085890e6d1b0605a86c11342032c152855d11021cc43da8a27098927b614d8582934312ac2c585b30b0a1c841f585830196163437e829d053e003c1c088369067143c38a46c18d82162c41386d48d8302d441385b30aba16242c5871f0d821c740d9850b13411b0625c8511095627b43e940b58b0e1b842c386c101691d762c386c18b16270439240b58b0e162c392858d0b121c34065855f0b0a1cbc360816b146a28dc38c850f0072050c06c89c30136025405a883306aa0aa40b3835104e219f60d5813512b502d605385c5106e0dbc1d1839f07aa0e141c6875d0cda19cc233867d0c72124c23280b5088a049c2424a378b0e162c21a8724946b161c2c587c70e4928ce129895a9463076418782cc945f031c17e4477892e111c23b4a2187d62882516c739060e1c1a33ac6750dfd20ce419874094570dbc1ff47fb93761fea514c9af035e06e2513c36f106d20ae41584c08ca727dc06c81570ca528961b0835d05a1288621a874490b7157c42d4a1d91921cf24f6c5430e39266624983bb092925a62ae899892c30a6c169495385be27ba482c44307f5183e0c9860e91df00941fe48c3856a0ff40d4836f099102960038631014922b61858960914b16e4461410f8222043c249486f859e27b4166486b943a0aba0f5c64903d5212e30185b684030fbc0074199894a06620d0c1a104012126053840c8eaf0c143ab481980e21e123e4c5b90bad1efe0d9895c83a7074c41044cd915a13ea1d2c3fd07f2133401383a507051ee60f0814085bb0a5416e82b28f67072447747ab85ce0a5a3a6c40309cd1c1621b87708df30bf41ac877c8d4f0b842d280bf0f7114760d4882085930a540e382b485830b6c3e6424581020b1a0fdc29101520b1a0d3c8810db90506164855f058103462b4855d058501e6512873d00161f2411882450d4e05042bb86dd05421eac068851d096601e40d381a9049614d4440830f09b61bb439881fb0bb616a42c3874d10861794482884b12aa111c25183c10ced07ee376830f0e7e07ec44687090f7e1bf20fdc79b03060492068c8190a3901e628e830f028215dc12286dd144a0a843d5800b0f9208c435381d9033607ec0fe824704de1aac03c8121028a018c39e80d10f661c1437c87bf860e16344b447b38a16254a068c6eb0dc61b94285858d06a60b2410680d110821ac228ec24500161f24118887710de15e428e819b111e093228ec00b0f9208c412286a7028212cc43788770af215dc44882f901f214740924675860e1bc228ec56f0af219d4279821507fa0e9428e424580161f2402d824510dd15de0f8884884ff09fc3df41418462050443b857700161f24437868f144a0a843d587b29097092c12385350352130a3d9c05b0af2049444783fd1122053c126836f04de1aac0d487b30e661e7439c47b38f661e7439b47b38dd61ecc3824141848a28940a04819848a01e409247b58dba21ac3764141828204923a6c5cb0ac216a426187348283002c3e48231048a1a9c15087ab00f2212c12381a91032050419d873d0dda1c2437e83071301050636e81410f6a1d320a0c6dd028222940be80630f6b0cdc3da4975860e1f6a452c73d0e7e16a439586ed0e121cc44ae86bc8f6b1cfc37687090e6e25d437e46a783860d0c126468f83861514347426784ce0d4a1a1c53f1441099e0b5834f0f6a1ac2122c23100161f24150805b00ae0ed43cd874f096a1a9c2e0814506720d0c133826d048a14ca425c23100161f2415081bd1096229402d83b5096a1a9c133814500c5289600587c9144716e42ec85d6944315141da4a1f8e62143438a4823806e208a50ec09f11291f2607f85c30d161f2214bc2970565222e195888a864f0c9c17c4297856e074414b426180e2098250dc695056923be02c824e852f0a5c4774a198bce09742f146a78b821a9a50bc22d048d28562e180ff05f91a76295869c80a7060c02981249427020406c4a11810202d2507c2ff0c6e02d24afc30712bd28362b282a8941714e422e85d0941316a44d787db0b9e14e422b8784940f00e406c495d860e0abc154895d13bd28160d881ab0c19280e17082d0940307044fec1d1001d1d7e3eb875e90930a8425981bd109125de0f08597007225dc4fe49ff8512165c0f082c693fb07842cb80390ebe) (ReplayFast.packedGroup 6 0x1b0e14d86c28daf167c36b467d8b3e19f21e6c4b9143909961e68952834309940d04a43851a0aaa0b0c16106a925060ae89409483243c162485d8a2621724f0c5a3059d230646080d887eb170c007868b07e926860e8882091db278402d89a082ab05544764a3f80720832142c22d050928f60078a3b81f6278408f805b00ae1ec42e189a1934217041da4a398b52179251bc1c1001d28d601c850f041d28c629b85ca8e3b0a5417d46858c2e22cc342871c945b261c06c4a29912a0fa42b64a238a8208d41244a1f895a134a50bc5470bad256e034801512b527d62d8846b0bcd1e9e3d380e107f1262e2bc85c30b8228d2427c0430702213a307c01d09f20204307475d84e21e12380c1d7056d18f601b897a8c1f0d3c1a8860f10c918ae1aa871b0eb906f60de81f10441183e128806d0c1d186e30a862a877f1894308898b0e01045e24b807105fe188c31e861b01ea045c08c809f077e0142409c4ff10251bde23886f693c705b41a98071092d26160e4822084ef09dc50b42e985d20a5a210c4210a0e0e1c4c249cb8f0a0f8c226414585f6051418049c182ca26ee18483508d4b0a5415a81c103a221021ebc5510cee1a941eb8616936f11b42118492899b1e941c784cc828b051408349a1854603ec4f883b4882b078428284e90eca0e1420a488783c2221a12ac25104aa245416144cd814e13324c8c25b058513362d08141058a07642b287d70bca119c2a584cc92d3254c4aec7ed0769254e0128382925b0ad424f81a909891efe03687be924f22e41ce48e783a20ad245fc56d0bbe139244dc0fb124215e40484881837a0724007486b85160a34317485b87fe0fe41c08200909f0754473484980f2003a420c20107f10fce0df83f2875301341bc8517075103b6171804d017e03b239cc503070e212439c4839826a102241bc987041920ae1fc83ed14451ff64c984c48e371c4c38d47cb937e26f23e2c3c3133d1efe03884948f7b0f841fc47a386f627123aec2730c211d064db87b08e77182c32381e68e5f0b8c3974739880e158c2b385e71462139a399c387073d17762b085dd09c91cbe14982b28e5b153445c420385360bec167826504051ca61a484928e4f01e44fa411d81f60474031472582c6278a38fc15302c2184238dca050e011c4e14689908e230c64493470d88be0c24426432384e20c8a383c8750e791c0643582a88df71b3418386de8def056424946c9943219dc2f146c38b4607fc19b82d6881f06bc30543f18afe103c488429d87e21b0a05ac29d0d9210dc05a46f5871e26a2364c7c7053902d605a86bc8d4316fc49046758702075426b4585831205dc0314049809203c22aec4370f8d14b644d8a26881f144c3f443f190820ce205ac29d1382103c2c480b507e2163437d852d0b0a15744e586c88abb02d416f83310bf620e2208c5890b161c7a207c3f10b1a103c20886f6881f16341f8852d016a103c4d384110d8a157413e81c900b2091c2f6c22d131204922aec5bf065615dc490800e882302d42c28410881f16341f8852d081e1b6c37f440f8b0a02d429683f10aba1cf416f81f706620b34167857b07d617ec2f8840f07f115761f880b50b0a1bd4208c1f712a50fc638485890e6e163437e852d053a0fc439580b5060e08142ad855f08220aac04e8095055217342e7845714521cc2208c0b503ee0fac2c28513095624b428a84f30af616ec2de85ed144e0b5c20886a087e3162433a83f10e6d145628984ab13aa24442c143f18b1a1bf41f885150e7a14b42d986e10196157441b836f10561cc2370c7310a121c5228ac0b503ee161421a838f0a2a1eec27b43f1816a07dc29680cb0b0a144c25587fd0fd213cc488855307e21c6a36bc33b05360b5a33ac58b0b1214b405a80cb0b0a1bd438f872303ee16cc19d829b05fa031c16b452d816a1614380873b03ee254c2c3872f0dae161c38683070a5a1cd42ad855f0ce91b5e2c3884b0e8114b62c3873b0956161405a870103ee144c279858b0e4a0fac3f489110b0614b436b82d704da156236bc5870b161c941f585850e7612ac38080b503ee144c3f489110b0613cc29680c313761354329c5c3144d02d62c380b50ca61b842c5858d0daa1b3c19886d70bfa1c1a36bc5870ca602d436b8711134e1b0c370858d0d9e0cc42df89210fea03e403c87cf001e014c03147118ca602d42c386e10dbe1b6e2fd87a28ca702d432986db0bfa1c4419883330dea11ec3b0843309351c4605a86530db617f414e87078f9610cc10a46db8eba194e38385bf0ca51b2639c8729134e1b22329c72b0b121cdc38887130e0e163414e87270dfa10bc05a8345054a16141988a1f0e621ed438a885b0072027404a820f0416076412886db0ca51c9e1f5842f054a15742af8585072e10d41c787a50ee2220439887b5014e119c42d809d055227dc4b484c30cc614e42e486830e3b0f6c24847138b121c4c39b471b944e20da389c58d0b161614255872107d6160c14d86fc8e231c1c389871b0e66142c0d9858b0e460fac2ae87108e271c1c2c6858b0b12161438d86ff0e721c4c391471b816a17ec2ea471192961312383c5870e7d1b6e14d88be8db30df42a284d88d830dec007467d85361ef205ac0b513820a762c58720816b156c2af86c1053a1b4436f86d7060e02d436c86758556))) (q (q (ReplayFast.packedGroup 6 0xbe437685750b021e1c2fb85270f421b2c18587608f4303fc20d478791160a8c150800f06560be40a387870d2a009c011881710d109a6384832b0b7e218c134888b05f215d42c085f1089e106e44783b484d31c2419585bf15361c2419587a110c6113c1da83cb07fe1c2420d841f0e120cac3d0844f08ce1cac5288a7d04d2176411d873d06d2053c4c487630d951e8619585bf0f421e542f786ed04d216dc39e841b04760904395836912ba161436589e1934e1af220dc23b045a106a3b0c5fd0e56117c2e8441b8ec2106a468c38911a10f460f884f486ff0dfc1e846c580f21b12096c471025a124a471c4350825112e04d88e2810b021422544db8a5e0bea131c4db04c514c626d85308a5f136c297473793c21cda266c4cd0e6d217642e873694e3136c538462b8c561cda4f3c9e70e6d06f60de87368407136c10146f58dea1cda361c6c30e6d104626d841087e30fc439b45158a2a1cda42cc8590e6d1fee3fd87368aef15dc39b47ad8f5a1cda4a1c9430e6d1ea63d487368fcf1f9c39b47e38fc61cda3f5c7eb0e6d1e963d2873683ff07fc39b41f583ea1cda0f8c1f10e6d07f60fe8736871f0e3c39b45558aaa1cda2a9c5530e6d12ce259873683ef07dc39b44ef89de1cda2cdc59b0e6d16862d087368a27144c39b45a38b461cda288c5110e6d155e26d855689f713ec39b44f589ea1cda279c4f30e6d13de27b87368e87136c3a144ed89da1cda275c4eb0e6d13c62788736896f136c25b44b189621cda255c4ab0e6d0e5626d83948a33136c28c439389b60e4a28dc4db0a3529f619585bf14f91e5614a8794953b0da41b3827d05e104a60948350953717c42f9859b0a5d0e961d282b494ff0824034820a910700e444147f7807228d43fb8a7f04150966056858d10360b1c12c81e1116d28b60b48a2c95331f8401084c09247027449148bb835222ea473c30511cd2616185885e808301044c24a97813614dc29c888705560abc14581b70ea22a5622d884495171f242a38a8a952716e444f87cf0b092a4617a82f1151f0c9414d82fa951b15042eb4a8b8a821d041da483d88be20f206fc58501be1e621d4c43f0751103e3a9840f11b92a264c68678950f0db41b382810f352a1621f878a864f2624193822d0236092a514c0b5145128ce155828b055e05ac06a80db06a20d5409a8069002a28ca08bc45f0e2625bc08b4a838b5a115c2e54a5987d6120c52c4a81852a222a0a8c0ab02a2035253fc2510c5929f62ce85ee94f70db41b3832f0f2d212e24485db1095206640c89c094f3026c53bc30b0ea92576193812092b70de44e2453d8a7a0e044ae494b916e10324a0c34311d5239e0ae809b12820aac1aa8319062e0a2c157895b01b5162e4c6895e841f05a4019849700e2083a210c94b099103461f7858111cd00c6287858b03c20e1c2108a6308d213a423785690952129c06882c704ba02bc01848a18546228253ac68b001e228607d88a09227076c1054887812a290a1d0c4490ad900c641187850c4a0f54305803107410f961b6836503121e6a1f1c3e507c6244c1b888868e8303fc091874100b21a2a059c2c7058604d4059483b8f220ed2169c58107c220ec169497d806a25f2539c1a90f1e089a3b7c3790ede136251fc507147d194e2e08652946316ac5184a718b7e0bec29785ee8fcb0dbc3f24a6f88da10324f0c29b13c121be43787a089c717342e783c509c60eba34ec79b0d390c9e4c4822d064d29b64e984d694d70fb43a24a0d941a1732534c5c1028927e62048407016222da4a7c9f907f920660b5842f0612117c46f825312de17442e78949092e0ef42d581391031075e2d4830902c225bc4a785cc838b075c0e2800e94cf009c15a4a6587de239e44488e7001d298e2c583870a06139a167c29305b20b3a530c1b3041d13361f584350999295e1e084c09143296c3d842778392016413b837f14ae1a5409287c100c521a602c802910d2228252fc3ed0769287e29f8a1e945f2754007487b853e21ea33ec5bf05360cec517867c94bb19e42d6896c931b06dc4c64a5b824601d408f4a59867a0bec13485f6928f251c2614a57808207240144a558eaa1bf24bcc59912f1294e17a82d08a5f14bc134855694a3051c227848291af04ac46b4787889e1e1a0e3c297038e0ad20ebc1d7056908a629c85d0833308a40cc4a4f94022082526c25b0bc929262e08a4893e317044f847418246047c02d80570e811ece007827f0f65292e17486ec946f1df451b47fd83661ff23bbc2c3058a07940f1881c884b10943bb41c7838e0bca4e6c15d137524d62368934933326644e68494949314ac1804a478546003a4a2c4a1128929162e185828c530c1c31444e38a42129c2714979815a25e2314c95f140a0254314497992f2206a50ec3e30811253e29c894e873f0dcc1cf478b8a2e1e2a4bbc38107fd05861398160922b009c007463d806218f2443c539098118ae2d181f705ad14c629881a5096d183e2c98915103504ce094812d0aca0b12097c133025e1f5c1624597854e183a20ac597082914062cb8500822f094c08b45dd860a18aa286c50d12ed10862ca84208a2b168c28a455b8ab61772280c501110d226e151889a905302d44144937887e24da379c59f0de5216628988588d1f12bc3474953816a13e2432c0b510c9) (ReplayFast.packedGroup 6 0x4ac09945958b2a12ca283c507110504be2c9812e87670bac1d942b1887e0ac22c8c59114dd1556216897c8a930b7c53d454788760852244c4890c01110e24484428a7b1224301453b89121812242c4890909120e24484828937126c395449d893a1caa0c5c18b0e55063e0c7872a82eb05d4395417982f21caa0bdc17b0e5506360c6872a89331264395443388661caa21cc4390e551106220872a88fb11f4395447988f21caa23dc47b0e5506060c0872a830b0614395443d887a1caa298c5fd0e55061e0c3872a887710ec395452b8e5610ec10a85d489ef16841c784f68a53072c42e45278b920aa2266c50f099913e61f583fc899b10c447944b3884e260a243c99708ba25aa20dc3d508ba125a1f2c887085e02d4225809b02be0aac06d82af0eaa1594145801507ca16d423687c3130e103e50c831e87cb235c4e443dd95120eba1e7c1b3115909d618385050b1215942b487d5112a17342728699078a148429d415580da19440aa8274879706cc4ab43b38b0a07cc403879886f714d43ed435d94b61ec408f435b85360cec2cf8a70811f0a2405a89810556023c162435986f2145c4e984d4849b08d429f824c86af026c18482ab0aca2a5c2e6432985ca0aca193c1890fcd0bce2bd8a0285630de41d48831072908e63558817047203e44ae425f85e60a5a11fc4350f4908ee0fb851507de1fea0d2c32d0f6d03b607683931351040e2cd85830fba0bf417d84f10aaa040c11d80418082018a0d1c88d0a621bca0cfc79b05f905de175835b0f2e04fe05e82cc8253168c4f7408f8252165a029c3270e4d012e1b3825f027e1fc2011ca8707ca05dc40b400981ca012c384800900a6008c04788890dd9023e39e81a300471cf4011868b0e7e14d400783ef033e023c1da85c306020bf4116823f06520d5c41086ed0fb60c2c08e86ca811f0fbc4474011801a08c400840538e7a002434580530dda1c24047800f0347149c05dc30b00f21b2a047c68b00a61bb4011800d07de067c04782fd0b86106a047c3ef111e0c9437e832907de1cf41da85c30602090435c808f0d7a02ec3b6843d090d023e4ae8a790d95014e51b82b080971c240728009004616dc34585b90fb21cfc029857d1192012c1bd84b3001e067c37c404b919212e42be849f0b0e16dc01285b90d1614d4376804b001e12dc03f819f06021fd417e86fd061e023c39080bb0d7a133443287150dc213042c385d90482111432f895d08ce1b2c04d85e70ea6064c2d78370833f1a3420d404b8972067c0d181a509660bec3f0879b06b60d643da821f043a012c28c405381ca1cfc38480090d1616e43ec88c90b0e16dc01285b90d1612e402986bd085e0d74376837b006a1c8423688cd0dfa24d405683b306360c742068a2d07960e0c1cb88b6876711b42448935015a0c6c18e840d081228b445b83e1072e24121bdc68b0a6a1f840d482b106b209a21aec6bd0b0e16e43458269061e1e6c19280650dfa0a244bf89230e421ddc01a42f78b460b5a029c0250b721a2c29a89b30dda014c39082f70dfa0c9413442f78a6a023c18782698d1616e417e85d910ee1a32029c3eb00a6160a047c587084611b427c80b110ca1f0c2f481d90ac2158c2d885af04b6101c1c284e109ea0f5c33b84fd14ae1242029c4b9086e16841fb87431289008e1d985d9004500d61f585a10b05008e39e868b0e7e00d435e89b30b521a2c524852b0a520ecc01186ed0a6a03ec365830b0b9900d639e868b149214ac2948a8f0dfa0ecc01a80fb011e1b2c029814594f21bb2029c5350efa0ad417281a90a7e1cc40d38420806b1a2c011c00f002301e40a240098e12008c00883b30bb20022012c8c70b6d00262948a8f0dfa1cf44d086ed051200241c08027004a091c355827d0d961ed44304009801200d434a80530d3900d61d9869514d1004601187090e7e004401a85490d2a0bec2bc8760806b2684376879b006a014c365403584d21cfa008c0090b7216dc54786fd006a0c3c1ac879b06520d7414b86ed00221af401f869680230a2403285870022219445581d9110a1b7201ac5b905f6160417c83fd111e009c01283b50206205c12340238e7e1c2429582f70b6e231c2ff8035053623343768547076a224c1f6889707f21b2c20f83fd004a008c1bd822d04762a4c1ee844300c61af403e85a502be026c3ff8a24806b00d41d885d8806b14ac1da83ed006a1b2c47789fa806b14ac1da83ed07f2107c37e85b70bfe231c00885350a7a0ff4398836f004e00941bd822d0476208438a86e107ba1bb44aa84c10dba158425283cf0d7a026c01a43cf8b0a17d43cd88a2806b164c0af80d501b602a401a840f103a293443242f78e120bdc295854900a61a543cd8a15076a0f3c2f6454987020f2c2a445278a6a1f6c39f42f78d961cfc13486ed052a08fc15a42698e7a14d44cd40e58a6a1c242df832b04d217ec2fe873d0e56149c07282fd0f2a160437682f7107a1b2a17bc52b111e0ed412089fa81cb14ac395832b05ee03943508a1501f20ed41e58849065628542df805300c60ff42b98a5881cb14ac118877b001203923bdc00f0d1a023c20d40e58d960bdc295873d065616fc3b083ed076a041c1e587c1047e08ec1ff889906c60ad407289e10dd91d86447877b0a91149e2fd873d065616fc29a8a811116)) (q (ReplayFast.packedGroup 6 0x16401489fb049a0ed42a2837f1022200c03b82848653023c379830f04461cfa177c079143e1b6451783b505460d720cbc01d054e010425c86cb012e0bbc36e8607032e064c4b9873e85df1c6c047831106261c7c2ee41978d9601040cb88a50e79065e02084b9040a181c0e286bd0b1a01a40d48a850e2a12e429a8529072625bc28181970326298c27287210bea16742c7870480d31744354845f0c1a10f40c8885a80830a241528731008201a439e83070de60aa4047873f035206bc0db87b5061e088c36582778cc60dc2111c5bf00f21a84007805904ee27ec1da8235048e0be407c827e80d301a454586ca80d301042db85b90e620a2418281c50552023c35e81a9061e0c5418883130bf20efc407826f00d201c45118a170f9215741da82690e421fb43d1842306de0e8c38a404180821b840d387430aee088a08ec5bf12421d3c19e833f02fa0472111c3f907fe0fbc36041c5860a20ba020c3290e421b840d3874309fa0a941a282b9083e10fc21d86bd05de0714056897f02d61cfc1878829089603642df857703b21b2c015822300820724345404185fa248417d80f9001e08b413f804086531b8421a84fd0e861b841f587a5014e1eec27b81d910510c36158874282830fb41d88429015a0c5414a89790c1e05041c281d909c20e9427a42e58b9a0f0c1bb4259887a1db20e6c44110e5000e05881c5039a21d412c8003057f05fc365400380060c5438442598162073443a8003062a096439386c684b3000c05881cd10ea1a7c18785db09120da411cc2390d95073634f873c838b1af42c6842308da07144ec8003080202b41728409072e14820e2c58d08461a7c001846d08021afc056840907c2158c48382e5072e042e22183f881631bb414b846d00060c5418e869f0dda042c058825906360c3c211858d13b20b940e6859108d2029c15f864f0e120b9c35682951042226c0e286bb0d6a142c22e86f90dd507362c6846d0846276400182bb0b5202c4376810b062a0ea4037845d08ae0c34201856d039a149448e838a861b0b1c270838b0cda1954186868685cb11b40568a2d0752103212cc4230b1a1c2c14a829706520b9c36f86bf015a28b420682bb04b102c6376810b0d3e000c18d831d062a11b4211858d0162117c385829505660b9c17286bf0dbe02b42d78a2d129502c6376858d08461a7c001831508da124c0af80b113b21c2c3d586be8163000c18e842308da1634376831b00de188c340849302be1244200810b0d3e0c541d48591080e11a415f856707b60eb41de83d710da0e542d784e70e161afc17380b0875311b415d831b063a22dc23284dd09c20ea2085c29707aa1a7c001831b063a0c54211858d02161c2c17382e50d7e1b7c056815f140d042e236810b13b10f5634f846d07aa16344ec873c87ab176c34f84890e7a000c18a87090bbe0e5c187846d084610042c6813d0dba16bc15d83d508ae117436482970a4a0b9c2b6852188861ef2186c521061a17321eac00306360c7418a846d08461634436849300de1244290816f07aa02b450e8784821716a4236842308be1d8c4de872510da1244085852107aa272a13dc27b0b091bae23686230c2e1e1434086730a9a0f6c1c584950b2202b40b746b5946221b403785390d0916be001846d084616342d7469f80060c54099464f8f121ad417286ae80df01bc249464b8956134a31ec5210aa11866311864e8b63144c36e45af83c2141423283a9057715ac15d840887530ea4163446588da159c0e6840687531d3445f41cd8ac2137c48341638b7214f42ea41338b7200242eb40b18a0613fc05886dd039a1d0a058c6b10d9a1b9c1d486ea8077013421f80f0800724d423684230b1a1d243e185e90fae02c405785630b6216bc2a582c3080e076412d838509c213d41eb84fd0922058c311805d026624ec30c864b07820e8c31e803b000607a20b1c46d0b1a108c3e185b10bd216bc3a480b10fae0b0c12d8563080e13841eb8491092a07642a5838509ea13f43fc869f130e058c1d183c108c901be03784908d3f11b421187c30bd2158c2d78407071619bc34f85508df311b441b846d0f7d1bce18a808e8d7309cc48546ab941a14dc154898f127a2972094c2df03ee04a234ec1b1013a1d4a34cc0ad0156184440e866f11a1067e4878a41058602a40ed860a82030a8c0cf810100c518fe30688fb035a0a3c31f467b86162602338c1b5115d0dc618585cd0aca15842d585ad055613042e8809707820dc44cf46638a7214dc185896f0e260f721f8c5170f3d08ee2d181f704760fc44ed827e8a4716ac2e685230a42198a062c5a5065a215406240218042007c157434f9252258c308827106220d3a331c5031261197e0c280628ca31e6c17d458f88ce11ec2158778846f109c236858e827b0b941b283670f2e04f417c82370ed5181623d84128c07078428280ad0ec918062c38842831f05ec0c7806288cb19ec23245ff8b7e0ce22feca8706ca063c3cd45fb816a263425e828d0ada020c15545f5878a17d21aec5c301fe0d722fac521075d17b63388692871f16841f5838e8af70dd42b7c6650cf1114e3318374834b15bc2bd81a4857b15a415e84e688a3114422985828bcf144425587d2871f0e3c47145b587d610cc1fc45978b0e178a2c7c58f0e7104ce2cc89f88257) (ReplayFast.packedGroup 6 0xb8c3cc858501cd034e03b82e30422011c19682cc80ef01dc2a4827b076503262c4840a80f7011c069407780f601dc0f9858505c6032407780470426034e1968362819301dc0f9858505c602f4165879706c501de1718177043a011c196807680f7037c171807b0f2e05dc05e821301cd01ee06f82e306c60cb4023821d0596039a03bc3b306c501d6171836280830ffc1e4805f00ee03c4074876d0aba0b84064401b80ea1af402087150862006c39e80290b7217543e485f90bb2239c3a086ca8083006c39e80290876151c0204075805210f400d882b0e7901063e48a170a8220ea014c01b0e7a229400d873d068a0a9402086fd00521d5c18785b905360bf42ea853d0b3e175c2ec826907da11443ee83f9034613ac27881030e6e1b5c07082f48053010437e801b0e7a0d1436585b70b72175c14d85d9050a14f200dc307003600a436e80750e6201ec2b285a900820aa439f86fd03520cec11186cb08be198c2e8407b860e006c03a873100f21c5401486dd13be173c2e680410cca117437e807b01a612fc182895f0d79034e2fd898e80f700841ba40798b9e142422e85cd0a6e1aac2fd896c80eb00a436e801b060e01d403c856505160a3403d87150856173c22f82af0b9a14d40bc80d30a0603ac35e862f0aba007c009818481d701ec38a80290dba02d400d842b060e01e42b285cf0b9a14d40bc80d30a06115c146828b051215a425c875902d6270c46f82530bea1cec272407b80f2159401486dd060e145c1bc85cd0a6a253a03cc82500eb01d40d480290dba0c1c03c87150a2e1dba03cc1a9097200a436e801b060e02d421585cf08ae11742e6853510ba140c03c86bd0aba1c8429183ae80f30c1c05a85cd0036173c22e8457005228cc443809d0bea181c40f891a80eb16a439f81a900ea1b2c01486dd003601e40b586bd109e047442440798b521cfc01486dd060e0d44187822280eb00a436e801b060e20640b286bd150a1c5421583551382045c09c876280530d142e2801b0a76081407a80eb0e2a10ac02086fd00ea06a403d85a70b521cfc2cf833b0be2119c01486cb02ca1d8a014c07900521a84007407b860e01d40d4801b040a03d41a288350d96262c3938079005229d203ac01b060e010437e820501ea12e415482870aca1f542e6883508ae117429a86cb13161c9c1d780790672147c1ae88a100f601d41da837f001d03ae10280eb01eb006c18382a50e621ed41bb8a0d078614dc1548021112a2972075c37900821bf400d83071442258c1028307068a0a944e286bd05ea1d6431488bd0cfa1cfa00dc345054a03ac089815d040a0bd402086fd00361c5421d8a2106f229ac3a2897710820fdc2c083ef0f06066c4a0401b81ea057428282050226006c36580eb0d7a0c1c1cb84310072146c0c581a903860754154800f050e28ea0c5ca1f0db20ed41f6879107fa10cc1b781858e661c820aec11301ea006c07586bd060e1b740ae81850b9a1f6c2b285ad0b561cfc15485d10352118c1dd83c106b21c541c98431073a0e1c390843307d61674302418589fa140c4ea871508761d14420857d037e0fc20aec11301ea14d40ae84fd0a061c5421d878c82bb14d436e8113097203d400d80eb0d7a0c1c05a888702ba0aac154809d02f2181c0c884a903262104273843b08661c541c3872082bb14d4365828702b905e60e7838114d9057603c835d02b9044e07a801b0d9603ac35e8307016a1cc43a184a100821bf4443858b135e01e408985350a7219e422285ad0b9e1124223856d051605e40ae86dc82f302d444387fd06de00844cf84b307fe10cc39040f5868a03ac15280f505ea006c36580410e4e1bf40ba81850b460a6c03181ff13d103d600d86cb01d61af4183888701ea1cc42c589af008215dc37e81130a6a14e433c844502bb1c9c47681750f65044e4ba873f0bfe061439340f58d960c1c28989d501a614d42e68565055206a417740d38a260c1c3f1885d0f5a003c0d483ef13021bf43298514803703ac35e8307013605740bc86dd003627340e28887055e0aac18786fd032a0a1c2b2862b0b9a029c54b80d3002a181a00dc0eb0d7a0d5c39881790dba026c18382af0352006c281871508761e2a00dc30701360aac2b48565055e065444381c506ae057405a83550b9a21143038995139a25bc2fa801500361394069811303ce04d4323863b01e905e607586bd02ba026c1838205061a12e40bc82ab06aa0abc0d8820704e905e607586bd013605740208205061a0c1c15781a90fd61c54400843106aa26ec09a88e704e60c8a075c1cd04ee03ac02086fd087a25dc3b683ff0f761e440078a271222070c1198a1f0a3607f2075c277039a1c5421e80b512ee1db41ff821507f21e442ae800f144e1c84213823b0dfa0a241f981ed01d6062c0bc8062847715cc171823b03de0e1c1694277839a1cc43708277049b1b2c0c08726839b10f41838329030227144a8836f06ee0734171824c86ef1cc436e81a70ff90ca602086fd0d960ca418282770e62072c542427792ae06dc0d7827686531b2c21e8951061b1b741e58730860b13f4186804d05c61ea44d58880850b0cec50a424d8dfa0106144824d0082065c155424d85120aa40cbc305060e1b2c545873c80830a9c0d48041068a065c03c832900521a2c51e40298702)))) (q (q (q (ReplayFast.packedGroup 6 0x33e298873e80870374067404181ba1af452580dd0d7a006c38482eb00a61b2c10280e10e7e0cac02080670f1e0862020c0530d96037435e853500361c24070873f0e620ac40208715065600ec37e828905d60c2c154896f0352173c2d5804308561e3c1d789670835010e19585bf01ba1af4175804301be14c410c868b008e1e5c10d89c7040d010622f843d031a14c402040e181ba1af400d870900761bf414480530d960c2c2c485a90eaa025c04f896f109a26f4230843d07f2207c3b440dd8b12014c36581170e7a037439882c90dda026c18580e1033a1f6c4ab828d0a7214dc54a83dc81c30b24376801b0e12014c36581170e7a0c2c4d3873f0a620d6c02986cb0136295206ec2c9022e1bb400d878f03961bb400d87090e7a014c365830b0136269c0048249045a295416f83250536038406e4117822e02cc097c73f0db61c2208bc5db022e16e42e28133068a006c37682db052a1bf42db853d0bae1f641e688c90bb21d0c25081410e4210cc10e41178266006c3e686ec8087010c06f410390361c82070c53105be0cc41a080e110a5033e17486bc819b12d41194053819a0d14004878f00a5033638480b380360b2437640af8dda028600d8708805300a4376406d84b60974432406b8c660282033c45f0616255c51888450ba225bc0d781b702ed00b605d800e802705bc033806d04190006000802d025e004a018c8c70ba5004e3908505005a16340f0893f0a021cc400081990e290006000841f03c214142c681030a0213a43b28561070a029c009841508ce178c01887af0e6900c608185610b1a000420f8013082a119c2f181e10a0a1d9421584e9014e0e143bf859d14421c62009c00108461c82000c1e10a0a16343b2810309d21d2c09a84a900260c440008031015e101403582730696188c4cc406b91aa083430689870c210006282874b0026040c254856903c21d9409a858d09d2140401680cb00020c4418a813503c214142c680cd00d60bfc30b86930c6e19cc03880b3071202041cc8755068e0832066c58d03160d2446a834f0556045c306400186220c540f080010696056410488d50c8606ea000c1e100d60bfc02e86170d2618dc322867300e202cc1c480010732240a035c6b900d600dc03885ed071101c623b8494802714143a581e10eca04d400981a900e1004e00982250206127c01682050e121fcc37680cd0e7a02ec18586cb02fe211c0048675001d03362a184d309ae0de428d4071841229fc12986188027089408184a7095215842b481e10a0a163401680cb00e21d54154811700262814305896d0b1a1d5408b86350166000c39f873d0f021c22038c22500e2074c3724071844a00b437682e7136a1e4c380800e805b1af43018245085e08940f085050b1a07ec3b2810309d21d2c055849f0952033c129823b071200e428381a9005a0f3403888e113b901c612980ab019a050c30c402d83c214143b286bd0b1a180c122842f09d207ec08184a90e96158411284b90a0a07840678253015601c41c4866d0ce6182c30b802d002623da038c25301560784282850700e2033430c834b101101c601c806d00e220241d180130c2a20fc334864103760a9c17242458b6a1c8211dc66d0ce6182c30b8013116108962808730819f28fc46a8924819b033c066801311ca094c40e42239112003a025c04b05a1058e2ed834502c508762eb8a170a6a15041da87e5098104ee2c48812825f10e43e3412b88e20c7409b812f025604ea0ffc1ff00c508660c6853106d5085e237883884272864037862481c311f4070421180a2188433f42078e9e17c42f781470a5e0c0a0fbc06f14321a120f6c26d04d613ca0c8c67f032218520f3c0a71459077e1a28132837f10cc3b8407580ea26a436a416d88d624e20acc15902da18920bac1750cbd03ae0df80ea81631b8c05886e8839f147407a4189854e02544a384c308ba23ea0abc157063a06220e6c90d05760b1a0cfc50b0b1a078428088b503f60e24336819f0c16243c12e81ad058e29fc34c41c5889e051c24141b187fe13e422141a58ace0f8a0d1c8c70a5506762d487db0a6e14e4154884d0bf612f41d08678833710ec4a84199887a25420cac3111321064e144882910ca04d431286110c9a182c4c6819883170d341a5808e831302ac09784710275005e1ba801f002e036a0c2ca310b9614e433f415d87fa223c0ae4041808212720bcc43d0f2105de04b81b882bb299c1c1413f87fa160c1b7892c823b119c2ca401380260074105411785220912089c1a901e9040e2c685050ee903d628788d28097012c1b240e18f2e0382078c1a90c950086154898f10fa0a2c14680210f8903be1e284c081db153c0ef831713a2156c2f440eb895e0fc2043c087015a0fa2070c53101c1039e1d58435072903860c7836a81bb0d8c1b28489031d034e14d886f13dd02e6258853280f710f412c891507fd01de49b800e80eb1c8417185a5017e258407681f6807701dc01d821705c6034c06e807a807700ec05c8077039201d205cc07705c6066c1128797065e04fa03ac0b9001d00ee03b82e3043203843d1843f135600ec0738325031201d2073c32d07ee2014007403b85c626ac03b89151222067401d8189034a0cb417d403b85c600ea070c12900ee072c28c40df831a10f407840b98172) (ReplayFast.packedGroup 6 0x1c7205ec33f102e0b4c05e82f306450eae0c7836887430a142ab439f819e0aec54e405580aa003a047c197011d0b6e0fb83a0843b087416d405f8616017a09fc023027e03720dbc30900bf08a44ab81af036e25bc4d7875100be290a09fc709073e1cc4057825f04f60cbc285825901a204fa1d4c8bb07f908a62308228874f0f2c37143a582a60c4c4dd43a3855621da1d0c2cd00c50e7e21e83998d4a02ba150c259054109d60fb82cd04e90cee16f803b064a0e6419d818e873b033c16f824784fa17f2013c18302e6018c12c8877045a0b3417c82a30236003c34a8027048d0e6613e82df06c50e2e21e8231925608541188357823e049407d8356863f015c0c1812485430a84118424181fe0c7c090879b04820be21bfc21d06450dde4bd820d04ab095430c415d852a05721b8c5a908ae11ac037436b84b20b6417d82db0a5e0a621aec29505990d6e0c3831d8d4a0c74034435981f6293a02dc05b02490d5e02c800e86a3060c031434f86ca0d9c13c818e83730c244b7816508be24a44e085d10b9e0c3c18885ab05aa1e1407981b8859703ec3d341f784b20b2c0fb42cd84b20b344f9430585a202e213ac30500c507de07c82fc80df04b40fb405d825a0fac3bf841708ce178c50c806f00ba1a143518397072618f2105c33d001d02ae01c80a9015602b41058275073e25ea1a6c23305b50cbe14a832e869703fc1da431d88760c721a0c29905a20a1403384fa867f0ac4067836a867b0164092404b84f60ac4025433b853607cc43789ea867310dc3914335824a0d8c02b879a86670db41b281830f350cc62198187063a0ffa0f1c345061e0c540f186e281c30384197c345015d0cae1dc857a82c70acc1fe80e3063903be2f586170cfe22e449384970c5a137c07740e18e7a26842dc8a1701c20e0c03440e181c2058c39e43298dfe0c9e001855d0e4506fe119827f037d0b2636f80010dfd0b1e16482c700c50c8e13d82b105b5052e21a814a830306042f2431f80ae048218ec26502490c361558870860f1574381430580ae0492180c2ab09b60b8a118c231002203fc18042e384b20aac171414b82ee0e3c0a5879105d10c0e20c814b05d10bfe07d89f085eb03fc08f410984b20b6a083c109020d048609086ca8247048c365417182e21b2a0b9c1730d95015e02b86ca80b30164365418383061b2a0bec17d0d9503e607c86ca81ef03dc365411b82361b2a07ec0fd0d9503ee07d86ca85df176c24442e98bb61212172c5db0ab10b8e2fb873e85b717c439f42d98be61cfa169c47d0e7d0b462a9873e859f120439f42cd867a1cfa165c33f0e7d0b2619a873e858f0ccc39f42bd88fe1cfa15dc32b0e7d0ac6198873e85570cec39f42998b361cfa145c5bd0e7d0a162dd873e84ff167439f427b8b3e1cfa13bc5b30e7d08ee216823a8257164c095419d8b0e067213ac50f0fed09b62508a98839b16640e641a1853e068212ac31b04a909ae00d83e4833f070c0cf40d3864a034a134c55f0579096e21888088173170405c41bb838606ea008c2a10021086e256821a849f169443d41a78046069a0e6c429015a073201bc0370d7105d60ba86ca839326bc49481c8843b11e439f417f861205fc36541c9941625c410e405f813e025c3a8404b85b20a4c02582ce80ab017c13f80550392093a12cc5bf0e7d08464548119003225bc4d78a0b0421094e157886b055108fe2dc8a8c817308d405c423b807226e406c8081141d078e14d81e2846711ec39f422b852626ca112c97b0411049609286ca843b1d744b2411f823e1b2a073c0e7074d086e29f86748343030c1f584510121019e0d08532809b0134033405b80b61b2a10cc3ed05362912109c5a9120d03fe07f86ca818b0b7c0624207885e032c2da86b683f308b40c78a9c83c7168c3158a5283b7279c1e885a1072105fe15182a102fe003a0c0c0b50b261b8a0bfc059024a05fc0c08709052a00a20a4c8a706020be40a48918835706ac0ed875311e220a20e0c8c50b6d06ee0fc822b10fd06e623083c6830f061c365419f91d608c415086530ca20a04124419981da22ca0c9c5fb0041062e33a820082ef0fac11f416f83560a2c154416d87b203d451a82510c31056605a842f025a05644fa846b02da0974109806f00ba182c18f86a30326078c2a841598cf2225405a842f025a1a1c3e88212828b28ac2604141913e0a6c193411793ea11ac207406780ce0fea078c1c312810396285819f03c219c2070c43b0d49037e14486fc8107020c31340dd80461b72059c16911b901a634a8a6507f9019e0e881c10401014e14c89fc809b070448a4043831a227a020c7ab0d79008e02086bd004602cc38481290dfa010c39e80530d960b240a24043816604ca020ca4b0036010439e804301ca014c365830b0e1200ec37e828900460aa40d4885d00a61b2c020873d0616006c384803b0dfa25bc14482a914ee027c38982050e6201340d789af03720dc2021c73f00361c2401d86fd0512010a026c4fd00361c2417586e1009a29ca021c0530d9616a418580b5004608142e6819d0a6a1cc42d880f10551008e06e86bd1496008c39e8041803604ca011c0dd0d7a010c376801b0e1200ec37e82eb00a61b2c18580410046019c3aa8097013e01a2033c0430dda006c38480530d960814398806701c2)) (q (ReplayFast.packedGroup 6 0xd5a06fc73101ba02ac1e580df030e0c9443880f580b60d2c08f40df8e6203740558205079608e40c382a505e2037c1b1830f0d7a0cc408140ab8156068c39e40ab8d7a037438a80f50136061c055873c81eb1cc40d982ad0e62142c0d98569146a03d412d83df04a222540aa40e38d8a003a055c23f024a016c4b440a3845a1b0c19b80c705f102162a681a480ff006439882891246161c25084ff033a01fc22b845d0b921f840c484c1035e15ec4cf854d015220344ec407f851200642d487310b0e12842b6886d146214e41b8806f0cf2247c043813b0bc20b1203ec30308250196031822d05f1012e2c988dd10850106390814b0e2900f613586bc805707ec05481e90aaa1922013c31b00790066398804b00320574013804101ba038c21789d707a6057c3b18467122e00ac0934051885e142c4eb815f0ec6117c48b880b1162035409b80a30a720f6c341861d0c7601440428114805710bc285825905760bcc1ae829505aa03444d0887706d604fc11a800f0d1a0a5c410807f02020ed41af8361035208f403283b700fa02ac262802b1226267a093c8cf0df9038e00c802704b20aec1ac82d48083009c0208018804f009c376405f8f0a189422988fe804f017c013815d134e012a013c05f0e62006407181a701ba26c40d9802704de205c097820914c223a409386fd006625ea071c05f01c6006208dc11b05f1027604e802881c7032c06e820501c60bc2024c25905360124186805b076904be140829b05b501ae09782810262205a02fc15d0032012c39880dd00be1bb40d9899d0d7a0afc15d823906c5017e06e873102ba081400c806b0d620bc402f80e385360592035c0dd0e62012c0ae806b08be1bb40d98850804f0aec1b182bb004d01ae00c82bf00d6038c0924165863e0b6a0aec15d0e79058e14c84b105a213ca0aec1c1003104f60b9835082630b1c0b98366825f0d941b68183058d048632d8a410c49046625087e1098206a41b78a1a8033008c00c410585460bfa079c3b501fe01ac09180e380b21a2a044c17d02e2018a03cc5c90b8e01e2014c87d031221e200cc0890196006413b804b0e120cbc01481c7142e268418683a30556003c1da8105139d022600c80890d7a09dc2eb80d10d4a10fc0ae4089811200a4025404985560122044c12f003101ae09e82748033037403580190e16006c377832f0196071c00d86ef065e022205ac039118203d2044c27b009609644d080d105560c342c182fd10ee003c25b808910420b5c0d481d909e203d4171871702ee0712035c0190e1201ac40c804a80d70064384804b065e032c014806b038d02ae285803901560362051ca83092e28c41958958811f10bc54189470992130c22e84a30ade005a01fc42f02d6142c00d80391372036405480ab036a029200cc04b0e12006436f86af007e01dc16e86cf052a0ad412c835d140202dc0318065037101de14b80d10596293a01fc7090096006436f87310d5e1bec36681b7007e096414e404981fe0bf201fc6cd0d9e0bb402486d30a1201e4215808f007e16b42d585c706220c4c29c89e50f090126150843f009216041518076809304f402482da807f023c2e885cd06220c4c22e84570ac216ac260878506de019434a82da80331c2400c803f0e62142c12c829501a2208409f83a8807f1afc02587310dde02d40cb81b30a16264c010842b07be1d6c4c782530ad60dbc0b2880f0eae09c42ee821706720ffa00cc70900961cc401f801905260484035c889056a07440078259055603ec16a4019807e097c01f80190e11014e44480d10d4a0ff421f826500d6049402980e3056d01ae352843f01a2058a00cc29504b20a9402589a101a20acc44482cd149e01fc16580b708be0594184806300ca270418782d501e61a3445481190ee600641db80a300a2187c318403f8e12012c398803f00d6007c358406b80961cc4035812188be059418489c112de28c41aa8963141609c43c28131042101ae14d82ab04b204f418682fd00b60d2a00fc50b032e06cc50685370a721d6c157898f12e20a343ea801f0cfe117c035403f85da00fc00d86b0807f04840c7813d007d063e22f8309074e2704518822912c625bc1d283110f090486143817f12c61d6c0e486e2807f0a840fb82db00ae048407d8697007e003a0bdc05f0dc904fe24f84a10532160a09ec17d05b5012e0258277027e033c2ea4109819e091a083c27f0699012e025813f073a0eb4025813f019e091c067813d02120bac12c80cf03f22a7417d817b0aea08740834109819e09f41d94107819e09640fc82fb05f20a8c083404b827e033c02583b9027e033c02582b105a6205c1d5404b8762012c09f80cf031e0aec16c854b059204220c7c6ff0196119c1698233102e1c8c21480ad0e920c3c0c7410382061bf2025c0dd076204fc067836900960ee612c8322809704fc06783b106d2012c3768731027e0ec41b480cf05620b4c40b83cf07650da609f80cf075a0da416c854b0dfa0004084c29902110da637e80cf05a6205c1b4849907721a94376418f819e0da40c7825906ba17f40fc8a90877329e41d943ab84b21f3c1d540bd84f60ac4170818d01790ece0c38368876304fc06786bd031a0aec21e8369102e0b4c24d43af930a1bb21d6c2bb027d0cfe15d8369102e0b4c08442f384b2) (ReplayFast.packedGroup 6 0x1af400f82dd02fe017421186e90b4a02fc4d48037070a0c3c41684e680bb008400c873109fe007c2e480ed0a7214dc2d4805d13ca0664394860080bb008400c86f70e62161c342806f123e278c2f0813a80a700fc00a802b0e6214e429b80190b52001415c80210b0e168c06e80290d7a0b7400f85c9006e0d2402986e9086e1bd405f86e708560172029c021136e006201bc0190b5200843e186010dd2119c1f5843710ad00a600c8021085e05ac00f85c9084a124c2358029062e09c4497401f80321cc4010869b12c61c4450440078e5e1bb2002c01500420064425802100320054398802b003e13fc03c80050e1221b403b897508ba1af402986e30a02153401b400580f21cc400f84ff0942005401580210032001c00289750d7a1bc4001807f0e05001e00386bd149600ba03fc4370289001e00f807900fe005401580190b0e032c197886d038e1b8c18a80070a9a28e203fc73109fe005408c86e480f31cc400f84ff002a00ac29b853901ba1c2400d80770d7a00dc02986e2806f006407680210e620c5445a875f116600dc48f4077802a1cc400c80210036032c19781c70dc6000c28680e4807f0054384401f8032005401585a90042161c39880dd0a161c2400f886d11b225d4541803f0d7a014c3718315000628e430086e908ce11c4245848f086e00741a983ff04e209cc1b780ee807f1cc400a80190042032c19781c70dc60c5400189090fbe119c01f801c803f008400a80dd0e1200ac39880770d7a007c03c86e301a20a5c4d082cb01c501e639885390a6e00642c380210a160c5451c89f5120219dc33c819503ba095c14888d50c7d01de00a802b0e6214e429b80190b0e008438485a90196006c19781c70dc60c54133818113ea2402025c6f100060c1a017c0770d9900ae00c80e10e15001600d80050de100561a28133002a1cf2014c7310032161c01085a90b9614e4217812d146206143c2863913ee28444584015803216a407a8021085e161c398802905720d1406e850b020206cc4d880150b9628c4096820f005614e408b878511d2094433840158e62142c01081b308ae005404e88da804f0064010842f08ce11b42478027003a19b401c825b1426182a013c0190042119c236848d071a133400ec6e9071e1b9a00ac02108ba115c00c85a90e6214dc03c85c9032619e2003c02108ba115c39884a10032000c2d4842f0b0e184c33c86870cca19bc00e80270ada0a3c148860d002a0dcc01780070f39005639884ff00320084001842f0712005c134879d002a0362014c12701b9009e043808301a90076010801902d2123c0254007803a036a002c019004216a421785870e62000c0ab82891246001425084ff00fe15b40ce800708ae117403c87e1031206bc30d80a903f603542aa81e5091e1e142a68596800f0a2400c85a90e62161c01084a10ada10bc03f892302ae21b4518802b0a7202a40fd83e70aaa07943c24005851200843988005000e115c22e8027097e149a013c7310a12006401082891246055c00185a9085e161c3ed8029035e0a9c25d856d004e186a014c7310032008414489230006161c3a9809511f628a426389ad0cce0dd2003c73100320a24491886d005612fc04a8752800b1cc400c80210512248c0ab80030b0e067405980050056115c22e85c9005223ec0d7898d000d00ae3988019004216a44368a310a720562002c02100320014054802b0636254a059c28900321cc40ce80211246055c059845708ba17240c480d7005102ce398801900420a2449185a9085e161c4368a310a7205641b8809501521a1c06a80b312a5035e0d780d6824f03d4065820502370d1411c811b0012040a08dc125023e0cd402c80fb04460bc2003c0071359035e010842f0032046c013c0a901aa254c06b8169004d046e39888fb133e1302081c1730306205c3cd8063045a046c12540f582060c9443880f502e6060c40b80630f9e08b42bc85c311220ed208ac55d0dd1040e35e8103057e08c421b8720821f10fc21b870e8207008400c80030d660afc08f833d01f6038a07cc2bf113d028e12a822480d31a9c37440438042006408789a508d6098430440218086093407c81150866040c010832f01ba1cc41028043038e232c034831d03520dbc0ba879d01450456010839881f3008405740438086037407c843d0d7a040c00c8731061227340b3869b045226bc4b7894c8207008438440f98086037401080190e6203e4352817b0fb608a429b869b02c225bc39880190f0a075c0a989ba81f31cc418486a502f5010e010801901c21c22010c043004201360c6838a808701340218020809b009406e8731004210f402683af074d013617389b5009a0ada04cc187024a047c02b80f905e21e6c40b836280430084081809908760452086c2150f9d040e1ad86ec8133008404c8101919e1bb204cc6bd0dfa0454219810101ba009408180d100d20dbc04c8093040e1cc428580190b522684410838303520edc21084c50f3a14dc2b384a50c2a1d44339845b12de043422684730e1e0e3447a4103840e03741a2815b02a2040c38a41158d4a0402008c5c10021040e398850b0032161c12a88e90072200405483768203008437640df85ee03dc0ff40ab919e1ac2012c0250e79008606e87310a1606cc05583cb030e037c1cb80210176))) (q (q (ReplayFast.packedGroup 6 0x24203bc0d5001d01ce0d0800e80cf02ac14d8035013a014a002c0d30009017e17882bb069d0016002873c8017143c47a40058016001202bc0df0156025402c8085050a0b440338162804308041458791001e110c07e82bd08a9004612c85828017007c01180610235000e00180058142007a001c00b00061bfc193818d087a02ac00880d501c2003c10082a3016e00141fd8179042a00d440b83b500be1dcc11a879b0292092c03980e880230c9c055817900220ed404280ec802302ac016807901d6014c008800f00f20a8c01040038dfa002c00f800300ae035403d4057887a02ac026830b00ae01743aa809f012e05e4426896f07f2021423082010a3e064203ac83301b9000e00f800b000606a433d82bf01aa038402d800d076a013e082800e8007007c43a82bf000602ac02d800d005a1c841f584370b4201f41fd84ef076a01d405c402d80ee021c042400d857e0bd2005c73d003e0184005800d01aa0384100805f07f9003600f800b01be0a9406c80988017007c030804f0016039403a87ed0129002e00f8061009e16a405f85350016003401685cc80c31bf453c86bc80af0dec029404f803e0a94077804f05e20184068805d00ea003c06c8187023e049407e80f700ae021440b8063045e092206cc2a505e20bbc0818a8681a303bc47e81b1030e082a030c0ab010e02fc03b808500ba003c07e811f02461e440c381730306090c22182ef00c616840f68364809f02ac059807f01b209f4043853500c2003c4cd804e80c302cc0ed81bd00c20b92027c0d10166021c042827d015601fc07e811f02e6060c027806303ea0882077c0a501aa038407740f185de0cca077c20100820ff2076c06f00a500163f7800481d7086c00240e5833e0012071c1bb000903860ea800481bf072c00240db94d6001206cc5290009035e33a800481ab070c00240d3914a0012068c8590009031e0758004818b179c0024007800e17d205fc64b000902ce2898004815712ac00240a98a220012052c7eb0009028e0788004813b194c002409586860012049c00709c5023e2968004811323ac0024087943e0012042ca270009020e347800481031e7c0024045808a001203fc7e9000901e629f800480ef1354002407589960012037c545000901a61be800480bf133c002405d8702001202cc4d100090156269800480a7135c002405189b20012025c4af0009010e256800480830de4002403f8a2e001200bc017000900f60a382e88073033417284fa802f168c2558016806f033c145837e802f001414d825904320e8c00b8582805f16d40c3811f024a031c02c8057065a250c007829f01bd00ae00284ab09ae0d045134029850a0ed2013c95b0009008600284ab0cea067c05c8653040213b42c1401f8dda00760e980048033066c00240178686062a003c4b9000b001c0108019000a1c340704007803e001c00e82dd0dca005c00c800500421f2c015401f803a001c0138a93003e1a9c1ca82e1004200640028029046e21d438b843f113e04342c24029800a1cc403a83cb0e45009e00381410039007e0138a93003d009e115873105c2008400c8587000a16a422f8141004e1ba4211846d046e21b429b853900dd009e115840100d1007637e8005003a037400c80210e6206cc00380030ea6217c04f8097004e1c8400c80210006043c3e34027800a044400c858700421cc4285842b134a04ac1ec80a2803b001c01080190096001c3d580190042005637180030229001e00380050042006400a803d109626fa00ac1df000a00643838020800f005400e86e5000e005c38540078d7a001c16086d0803b077c00a80ab002a007c003801c803f233c37740078e620064010842f000a117c4eb886d14620ef4003401d80320084002815f119e1bbc366845f05be21b421280d30a6a1ba414d832503de03141278054802f00644258020802b1af406e86ed002a1bf40f081cf00420064398800301c9005600a80d10dfa00642c380210e62055c001842f000a057c01c80d9014e202c04989170a161c841bb85a10e4a208c23388f8802b1bf40108019000600840208018800f1cc40108019000a161c4de850b08be16a40af842f00a2245c24b8459025a024c3a881ad02da010a002c015004200644258015003200ac00f800512ea00fa002c01f002a00ac002802100321cc400e84ff002e001c01787e1036a06b416e8027087e10dc37386e908da084c0428594802f1cc400e84ff094200fc00f80150056008400c86bd085e05ac3f0886d08ae117413684c1002e037401c8143035a036404080a4802f1cc400c8021085e15ec00b854d0cc204ec109866b071100760108019002a00ac00e8005007e001c017801f0e62142c2c388d90b4616a415c87db05ba21b422b845d006e0c6418b8349068e009c20f843f086e1b9c374846d0d92125447f83d9073607ac1064027842a08c43e78088803b001401f801f002a00ac15c8731065e0374285801d01a2230a00ec0190d7a00840b5842f0b52007401c80d9014e078c3e182670fbe180413884710475007600c86bd0e62008428588d902d610bc436845d08ae023c00e81b506320c5c0f1802703ce017a00ec0190b5200843e1860108ce007200fc01f002a028200fc0150056001415c80210032161c398803f00a6128427f80dd0052) (ReplayFast.packedGroup 5 0x3c0348911007a030c20e801f089e0242006c0d3004e003400a88750651003601382bf001a025402d80e5076a03ac02740278046009c002889d005621d438b86bf12661b7a015c0030dde1b3437186e70d6200044eb89490a9e1cb2013c2f101e209e409e82ef150d001606980048033033c12c82bb020e1c8c35f833b073e1bfc0a78814800b00640138004802f000c158827b04b2080a002c73d0006005c41384110d7a233c002815f0e8e117c1a289490e421094237800302be1bf406e8001015a245c3dc89f704ba048200bc73d104e001400b83450e8e00ac35e8003134e2524374846708da0a6c12c827b060100ae4f08747016200aa00bc03f000a209c00b87470082117c01986b30d620a2418582a90ba206a429a80508067000c020815f134e275c37486e307a602b43b380e6805f033c15883b304f2205c169832307420b62016c0030b12141434e81ab03c2000443389ff03f601b409a881d0c16183401981690cae0834243854d064100ae00186e30d621b3437481e1000202b40e689f70f7211bc12e865a800b010401580d501460014044402b8082004200fc043076900461fe857d07da0044100401785be031c01f827d01be011410f80810506003c0f985710181001607f8241030605cc3cd80648007034c0028003002d004607580d700de0ed2002c73d003e000c0508299000a00440c6801b819e0cfa008c011061600b40024011803600140558259057621dc008802f0722035c52380348023004414c80050156096415d8877005e035c01582010352268c2c1402f8a6a01bc03c85d108be03ca015c2990156035c1fa802a805b0afc02d80f300f20c1200dc005087e02a405280db00ad004614c800501560bac059807f01be09f40168227043e0fb4145804703ea07c42c182c700c61614007808d01160b3c0a640038022001400182dd015d00460018141000b001400d801100de01e400d825914be00142d180ab13d9004605580d70b460a6c00883ed0402020c0fe80d5019a0ed200dc0d30d7a007c01c80050b4602ac039807700361c2c09486df0b4602ac0628717005e026c40080a705360864192887105ae02140ec811300a501ce00f801b0072001438480730a6a1f6c185802e80e7168c05580d7005e0c2c04d82af0352014c0348219064a03943b9800e80731af401c873c807b0a7c1f580730186107401e8090807300142d180ab007201de037807904320ed2033c05d036100e607780050b4602ac06b829b00ce110c1c8803907de160c04e83fa80730a6c03b85a30156003c07181fd0071019e0558005003e035c14d89a707d6019c03b80c301f6)) (q (ReplayFast.packedGroup 4 0x1c5435e80118136096c0a7801a801f000c003800d000a002406e82050e2a1af428d80030562033c1d9826f102e28d416981a905b2021c131400d8012001c06e820505e21bb4067806100d5002e0018393037e1ada003c009004a002c06e8009000616a42828589000a0134376830b0fb625bc42687150e36001c04986911472178c1c3813908e9002e00580090049002e00186ed000a003c20086b701ba081438a86bd0a360e1c00f800d0015003e0048244801b0dbc0084009801200340e04009801a0024007803b05c2005a007c009001a003c3768003068a1cf406e86fd061629dc00089ff10ce05bc389809f026a097430686590641003e3768003019600141a286fd01ba1c5403a89ff00020784215886704ba04d400983210cb6197441183d90d120e1c038400980121bb44f0873c8013000c006800f000a0d1406e82050e2a1af428d800904f6001444e801500460174034891104020084014808e804709ec158805100b206a42bf8049029e02d2007c005113a0d1437e86ed0e7a037401686bc801b034c006800f0006001417083931352008c07c88750e2e08dc391402380061b9c11b86e8801f000c011800d0dda001439e851b001e007e05d837b0029003e033800f0402042a00ac04b01aa0152007c0030b4a0fac1c980670362) (ReplayFast.packedGroup 3 0x74057801d0012001c0058001019e02f2000c0090016001c00786fd00060004187886701b9000600280cf01ba1bf400181e10002152c16c82330e2a0034390400f8006033c00286e70dc6003c36681e100020aec12c854b020e0034374400f85d60422006c0030a0616241c38427019209a41618a63061e159c08e82d88017001c004800d0d7a002c007839d04f600140e080130e2e004436f400f801200dc37785b90bb200c2005c00f0012003435e8005000e002c06781c10dde026c00c805e802700bc001400f8012061c003839e801b0014004800701ba003413d86ed001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2450957 : (runProg 6 (evenMask 217) (s2450957,get4 s2450957 0) p2450957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h28 h56 h58 h60 h64 h74 h93 h94 h106 h110 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u86 := (R (R (R Z4013 u22 22) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2450957 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z964 u67 67),Z2170,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u1 Z389 1),(R u86 Z1222 86),Z2424,Z3689⟩,⟨(R u93 Z637 93),(R (R u93 Z1498 93) u94 94),Z2651,Z4049⟩,⟨Z797,(R u106 Z1758 106),(R u121 Z2944 121),Z797⟩⟩,⟨⟨(R u1 Z45 1),Z1019,Z2228,Z3380⟩,⟨(R Z462 u42 42),(R u121 (R u93 Z1279 93) 121),(R u57 Z2490 57),Z3823⟩,⟨(R (R Z702 u94 94) u110 110),(R Z1577 u29 29),(R u37 Z2703 37),(R (R Z4143 u56 56) u120 120)⟩,⟨(R u65 Z849 65),(R Z1843 u164 164),(R u121 Z3039 121),(R u65 Z849 65)⟩⟩,⟨⟨Z179,(R u86 Z1112 86),Z2267,Z3488⟩,⟨Z531,(R (R Z1362 u28 28) u155 155),(R (R Z2562 u58 58) u178 178),Z3959⟩,⟨(R u71 Z739 71),Z1597,(R u86 Z2788 86),Z4167⟩,⟨(R u86 Z895 86),(R u37 Z1910 37),(R u121 (R u93 Z3149 93) 121),(R u86 Z895 86)⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1163 71),Z2349,Z3632⟩,⟨Z582,Z1426,Z2613,Z3998⟩,⟨Z772,Z1651,(R u57 Z2923 57),Z772⟩,⟨Z926,Z2064,Z3231,Z926⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z992 u28 28) u148 148),(R Z2193 u171 171),Z3318⟩,⟨(R u65 Z424 65),(R u57 Z1239 57),Z2435,Z3703⟩,⟨Z652,Z1516,(R u60 Z2661 60),(R (R Z4075 u56 56) u120 120)⟩,⟨Z801,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u60 (R u57 Z3001 57) 60),Z801⟩⟩,⟨⟨(R Z87 u74 74),(R (R (R Z1047 u5 5) u22 22) u29 29),(R u60 Z2233 60),Z3386⟩,⟨Z496,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2503 57),Z3866⟩,⟨(R u7 Z710 7),(R u93 Z1582 93),(R u101 Z2734 101),Z4148⟩,⟨Z864,Z1868,(R u57 Z3106 57),Z864⟩⟩,⟨⟨Z185,(R (R u86 Z1124 86) u94 94),(R u37 Z2281 37),Z3501⟩,⟨(R Z545 u67 67),(R (R Z1366 u28 28) u155 155),(R (R Z2567 u58 58) u178 178),Z3975⟩,⟨(R u71 Z748 71),Z1609,(R Z2800 u120 120),(R u71 Z748 71)⟩,⟨(R u86 Z902 86),(R u101 Z1932 101),Z3178,(R u86 Z902 86)⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z1171 71),Z2383,Z3641⟩,⟨(R Z594 u74 74),Z1434,(R Z2619 u179 179),Z4026⟩,⟨Z776,(R Z1656 u94 94),(R u57 Z2927 57),Z776⟩,⟨(R Z940 u3 3),(R (R Z2086 u33 33) u42 42),(R (R Z3235 u64 64) u191 191),(R Z940 u3 3)⟩⟩⟩,⟨⟨⟨Z35,Z999,Z2205,Z3323⟩,⟨(R Z436 u74 74),(R u57 Z1251 57),(R (R Z2456 u64 64) u176 176),Z3753⟩,⟨Z671,Z1558,Z2676,Z4108⟩,⟨Z811,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z3011 57),Z811⟩⟩,⟨⟨Z157,(R u93 (R u86 Z1054 86) 93),(R u60 Z2243 60),Z3417⟩,⟨Z512,(R (R Z1336 u94 94) u122 122),(R u121 Z2525 121),Z3942⟩,⟨(R u7 Z719 7),Z1586,(R u101 Z2745 101),(R (R Z4154 u56 56) u120 120)⟩,⟨Z878,(R u101 Z1891 101),(R u57 Z3117 57),Z878⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R u7 Z1135 7),(R u101 Z2320 101),Z3547⟩,⟨Z551,Z1390,(R Z2588 u122 122),Z3984⟩,⟨Z759,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2829 u39 39) u56 56),Z759⟩,⟨(R u86 Z907 86),(R Z1957 u110 110),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u86 Z907 86)⟩⟩,⟨⟨(R u7 Z344 7),Z1187,Z2392,Z3647⟩,⟨(R Z598 u74 74),(R Z1444 u124 124),Z2633,Z4035⟩,⟨Z785,Z1724,(R u121 Z2936 121),Z785⟩,⟨Z947,(R u121 Z2102 121),Z3260,Z947⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1009,Z2220,Z3351⟩,⟨Z451,(R u121 Z1271 121),Z2468,Z3813⟩,⟨(R Z676 u142 142),Z1563,(R (R Z2694 u120 120) u124 124),Z4113⟩,⟨(R Z833 u145 145),Z1825,(R u57 Z3015 57),(R Z833 u145 145)⟩⟩,⟨⟨Z161,(R u86 Z1105 86),Z2256,Z3430⟩,⟨Z522,Z1341,Z2541,Z3952⟩,⟨(R u7 Z725 7),(R u93 Z1591 93),Z2770,Z4160⟩,⟨(R Z887 u22 22),(R u37 Z1906 37),(R u121 (R u93 Z3138 93) 121),(R Z887 u22 22)⟩⟩,⟨⟨(R u86 Z290 86),(R u7 Z1146 7),Z2333,Z3609⟩,⟨(R (R Z571 u28 28) u140 140),Z1421,(R Z2593 u122 122),Z3993⟩,⟨Z768,Z1639,(R (R Z2856 u103 103) u120 120),Z768⟩,⟨Z917,Z2029,(R (R (R Z3210 u94 94) u110 110) u122 122),Z917⟩⟩,⟨⟨(R u71 Z368 71),(R u86 Z1210 86),Z2411,Z3665⟩,⟨(R u93 Z628 93),(R (R u93 Z1494 93) u94 94),Z2645,Z4044⟩,⟨Z791,(R u106 Z1752 106),(R u121 Z2940 121),Z791⟩,⟨Z954,(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),Z3293,Z954⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z966 u67 67),Z2185,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u1 Z396 1),Z1225,(R Z2430 u103 103),Z3690⟩,⟨(R u93 Z641 93),(R u93 Z1499 93),(R u60 Z2655 60),Z4071⟩,⟨Z798,(R Z1761 u97 97),(R (R u121 Z2945 121) u122 122),Z798⟩⟩,⟨⟨(R u65 Z65 65),Z1020,(R u60 Z2229 60),Z3382⟩,⟨(R Z464 u42 42),(R u121 (R u93 Z1280 93) 121),(R u57 Z2493 57),Z3824⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z1579 u29 29),(R u37 Z2706 37),Z4145⟩,⟨(R u65 Z853 65),(R Z1844 u164 164),(R u121 Z3040 121),(R u65 Z853 65)⟩⟩,⟨⟨Z181,(R u86 Z1118 86),(R Z2274 u124 124),Z3489⟩,⟨Z535,(R (R Z1363 u28 28) u155 155),(R (R Z2563 u58 58) u178 178),Z3960⟩,⟨(R u71 Z742 71),Z1604,(R u86 Z2797 86),(R u71 Z742 71)⟩,⟨(R u86 Z897 86),(R u37 Z1911 37),(R u121 (R u93 Z3150 93) 121),(R u86 Z897 86)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u71 Z1165 71),(R Z2351 u42 42),Z3633⟩,⟨Z591,Z1428,(R Z2615 u179 179),Z4017⟩,⟨Z773,(R Z1653 u94 94),(R u57 Z2924 57),Z773⟩,⟨Z932,(R u57 Z2076 57),(R (R Z3232 u64 64) u191 191),Z932⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z994 u28 28) u148 148),(R Z2194 u171 171),Z3319⟩,⟨(R u65 Z427 65),(R u57 Z1244 57),Z2436,Z3706⟩,⟨Z655,Z1519,(R u60 Z2662 60),Z4077⟩,⟨Z802,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u60 (R u57 Z3002 57) 60),Z802⟩⟩,⟨⟨Z141,(R u86 Z1050 86),(R u60 Z2240 60),Z3388⟩,⟨Z499,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2516 121),Z3868⟩,⟨(R u7 Z713 7),(R u93 Z1583 93),(R u101 Z2736 101),(R (R Z4149 u56 56) u120 120)⟩,⟨Z866,Z1870,(R u57 Z3110 57),Z866⟩⟩,⟨⟨Z186,(R (R u86 Z1126 86) u94 94),(R u37 Z2291 37),Z3505⟩,⟨Z546,Z1384,Z2579,(R (R Z3976 u56 56) u120 120)⟩,⟨(R u71 Z749 71),Z1614,Z2806,(R u71 Z749 71)⟩,⟨(R u86 Z903 86),(R u101 Z1937 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u86 Z903 86)⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1172 71),Z2385,Z3642⟩,⟨(R Z595 u74 74),Z1437,Z2621,Z4028⟩,⟨Z777,Z1657,(R u57 Z2928 57),Z777⟩,⟨(R Z943 u3 3),(R u121 (R u106 Z2093 106) 121),(R (R Z3236 u64 64) u191 191),(R Z943 u3 3)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1002,Z2217,Z3324⟩,⟨Z441,(R u121 Z1265 121),(R (R Z2458 u64 64) u176 176),Z3754⟩,⟨(R Z673 u142 142),Z1559,Z2677,Z4109⟩,⟨(R u1 Z814 1),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z3012 57),(R u1 Z814 1)⟩⟩,⟨⟨Z158,(R u86 Z1056 86),(R u106 Z2250 106),Z3420⟩,⟨(R Z515 u3 3),(R (R (R Z1337 u74 74) u94 94) u122 122),(R u121 Z2529 121),Z3943⟩,⟨(R u7 Z720 7),Z1588,Z2748,Z4156⟩,⟨Z879,(R u101 Z1901 101),(R u121 Z3132 121),Z879⟩⟩,⟨⟨Z284,(R u7 Z1137 7),(R u101 Z2322 101),Z3550⟩,⟨(R (R Z567 u28 28) u140 140),Z1391,(R Z2589 u122 122),Z3987⟩,⟨Z761,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2843,Z761⟩,⟨(R u86 Z908 86),Z2011,(R (R Z3206 u94 94) u122 122),(R u86 Z908 86)⟩⟩,⟨⟨(R u71 Z361 71),Z1199,Z2394,Z3651⟩,⟨Z599,(R Z1445 u124 124),Z2642,Z4038⟩,⟨Z787,Z1728,(R u121 Z2937 121),Z787⟩,⟨Z948,(R u121 Z2106 121),Z3261,Z948⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1015,Z2221,Z3372⟩,⟨Z452,(R u121 (R u93 Z1274 93) 121),(R Z2484 u110 110),Z3816⟩,⟨Z680,Z1571,(R (R Z2698 u120 120) u124 124),Z4140⟩,⟨(R u65 Z840 65),Z1831,(R u121 Z3036 121),(R u65 Z840 65)⟩⟩,⟨⟨(R Z162 u3 3),(R u86 Z1106 86),(R u106 Z2260 106),Z3443⟩,⟨Z523,Z1353,Z2545,Z3954⟩,⟨(R Z728 u143 143),(R u93 Z1592 93),(R (R Z2776 u22 22) u56 56),Z4161⟩,⟨(R Z889 u22 22),(R u37 Z1907 37),(R u121 Z3142 121),(R Z889 u22 22)⟩⟩,⟨⟨(R u86 Z293 86),(R u7 Z1148 7),Z2339,Z3610⟩,⟨(R (R Z572 u28 28) u140 140),Z1422,Z2594,Z3994⟩,⟨Z769,Z1641,(R u57 Z2919 57),Z769⟩,⟨Z919,(R (R Z2034 u39 39) u56 56),Z3211,Z919⟩⟩,⟨⟨(R u71 Z369 71),Z1213,Z2414,Z3666⟩,⟨(R u93 Z631 93),(R (R u93 Z1495 93) u94 94),Z2646,Z4045⟩,⟨Z794,(R u106 Z1753 106),(R u121 Z2941 121),Z794⟩,⟨Z956,(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3294,Z956⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z970,Z2188,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u1 Z398 1),(R Z1233 u120 120),(R Z2432 u103 103),Z3696⟩,⟨(R u93 Z644 93),Z1512,(R u60 Z2656 60),Z4073⟩,⟨Z799,Z1765,Z2999,Z799⟩⟩,⟨⟨(R u65 Z68 65),Z1021,Z2230,Z3384⟩,⟨(R Z465 u42 42),Z1288,(R u57 Z2497 57),Z3825⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R u93 Z1580 93),(R u37 Z2712 37),Z4146⟩,⟨(R u65 Z856 65),Z1858,(R u121 Z3041 121),(R u65 Z856 65)⟩⟩,⟨⟨Z183,(R u86 Z1121 86),Z2276,Z3495⟩,⟨Z538,(R (R Z1364 u28 28) u155 155),(R (R Z2565 u58 58) u178 178),Z3963⟩,⟨(R u71 Z745 71),Z1606,(R u86 Z2798 86),(R u71 Z745 71)⟩,⟨Z899,(R u37 Z1913 37),Z3158,Z899⟩⟩,⟨⟨Z334,(R u71 Z1167 71),(R Z2354 u42 42),Z3635⟩,⟨Z592,Z1431,(R Z2616 u179 179),Z4019⟩,⟨Z774,(R Z1654 u94 94),(R u57 Z2925 57),Z774⟩,⟨Z935,(R u57 Z2080 57),(R (R Z3233 u64 64) u191 191),Z935⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z995 u28 28) u148 148),(R Z2195 u171 171),Z3321⟩,⟨(R u65 Z430 65),(R u57 Z1245 57),Z2437,Z3743⟩,⟨Z658,(R (R Z1521 u22 22) u29 29),Z2663,Z4078⟩,⟨Z803,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u60 (R u57 Z3003 57) 60),Z803⟩⟩,⟨⟨Z155,(R u93 (R u86 Z1051 86) 93),Z2241,Z3390⟩,⟨Z503,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2519 121),Z3939⟩,⟨(R u7 Z714 7),Z1584,(R u101 Z2740 101),Z4151⟩,⟨Z868,(R u37 Z1876 37),(R u57 Z3111 57),Z868⟩⟩,⟨⟨Z187,(R (R u86 Z1127 86) u94 94),(R Z2299 u173 173),Z3519⟩,⟨Z547,Z1388,Z2583,Z3981⟩,⟨Z754,Z1620,Z2817,Z754⟩,⟨Z905,(R u101 Z1938 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z905⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z1175 71),Z2388,Z3644⟩,⟨(R Z596 u74 74),(R Z1442 u124 124),Z2625,(R (R Z4030 u56 56) u120 120)⟩,⟨Z778,(R Z1658 u94 94),(R (R (R u57 Z2929 57) u58 58) u185 185),Z778⟩,⟨Z944,(R u121 (R u106 Z2096 106) 121),Z3252,Z944⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1004,Z2218,Z3327⟩,⟨Z443,(R u121 (R u93 Z1268 93) 121),(R (R Z2460 u64 64) u176 176),Z3755⟩,⟨(R Z674 u142 142),Z1560,Z2683,(R (R Z4110 u56 56) u120 120)⟩,⟨(R u1 Z819 1),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z3013 57),(R u1 Z819 1)⟩⟩,⟨⟨Z159,(R u93 (R u86 Z1058 86) 93),(R u106 Z2251 106),Z3424⟩,⟨(R Z519 u3 3),(R (R (R Z1339 u74 74) u94 94) u122 122),(R u121 Z2532 121),Z3945⟩,⟨(R u7 Z722 7),Z1589,Z2753,Z4157⟩,⟨Z880,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3136 121),Z880⟩⟩,⟨⟨(R u86 Z285 86),(R u7 Z1139 7),(R Z2325 u110 110),Z3599⟩,⟨(R (R Z569 u28 28) u140 140),Z1392,(R Z2591 u122 122),Z3991⟩,⟨Z764,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2850,Z764⟩,⟨(R u86 Z909 86),Z2022,(R (R (R Z3207 u94 94) u110 110) u122 122),(R u86 Z909 86)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1206 u22 22) u56 56),(R Z2404 u39 39),Z3661⟩,⟨(R (R Z625 u5 5) u29 29),(R Z1446 u124 124),Z2643,Z4042⟩,⟨Z788,(R (R Z1734 u33 33) u42 42),(R u121 Z2938 121),Z788⟩,⟨Z950,(R u121 Z2109 121),Z3262,Z950⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1017,Z2222,Z3373⟩,⟨Z454,(R u121 Z1276 121),(R Z2487 u110 110),Z3820⟩,⟨(R (R Z699 u74 74) u94 94),Z1572,(R (R Z2699 u120 120) u124 124),Z4141⟩,⟨(R u65 Z843 65),(R Z1839 u164 164),(R u121 Z3037 121),(R u65 Z843 65)⟩⟩,⟨⟨(R Z164 u3 3),(R u86 Z1108 86),(R u106 Z2262 106),Z3446⟩,⟨Z525,Z1355,Z2548,(R (R Z3956 u56 56) u120 120)⟩,⟨(R u71 Z733 71),(R u93 Z1594 93),Z2784,(R (R Z4163 u56 56) u120 120)⟩,⟨(R u86 Z891 86),(R u37 Z1908 37),(R u121 Z3143 121),(R u86 Z891 86)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u7 Z1149 7),Z2343,Z3611⟩,⟨Z577,Z1423,Z2600,(R (R Z3995 u56 56) u120 120)⟩,⟨Z770,Z1642,(R u57 Z2920 57),Z770⟩,⟨Z922,(R (R Z2058 u103 103) u120 120),Z3225,Z922⟩⟩,⟨⟨Z386,(R u86 Z1219 86),Z2418,Z3668⟩,⟨Z632,(R (R u93 Z1496 93) u94 94),Z2647,(R (R Z4046 u56 56) u120 120)⟩,⟨Z795,(R u106 Z1755 106),(R u121 Z2942 121),Z795⟩,⟨Z958,(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),Z3300,Z958⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z971,(R Z2191 u171 171),Z3317⟩,⟨(R u1 Z402 1),Z1235,(R Z2433 u103 103),Z3701⟩,⟨(R Z647 u69 69),Z1513,Z2657,Z4074⟩,⟨Z800,Z1773,(R u60 (R u57 Z3000 57) 60),Z800⟩⟩,⟨⟨(R u65 Z71 65),Z1022,(R u60 Z2231 60),Z3385⟩,⟨Z493,Z1305,(R u57 Z2499 57),Z3854⟩,⟨Z705,(R u93 Z1581 93),(R u101 Z2729 101),Z4147⟩,⟨Z859,Z1867,Z3105,Z859⟩⟩,⟨⟨Z184,(R (R u86 Z1123 86) u94 94),(R u37 Z2278 37),Z3500⟩,⟨(R Z541 u67 67),(R (R Z1365 u28 28) u155 155),(R (R Z2566 u58 58) u178 178),Z3965⟩,⟨(R u71 Z746 71),Z1608,(R u86 Z2799 86),(R u71 Z746 71)⟩,⟨(R u86 Z901 86),(R u37 Z1915 37),Z3166,(R u86 Z901 86)⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1169 71),Z2382,Z3637⟩,⟨(R Z593 u74 74),Z1432,(R Z2618 u179 179),Z4022⟩,⟨Z775,(R Z1655 u94 94),(R u57 Z2926 57),Z775⟩,⟨(R Z938 u3 3),(R u57 Z2083 57),(R (R Z3234 u64 64) u191 191),(R Z938 u3 3)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z996 u28 28) u148 148),Z2203,Z3322⟩,⟨(R u65 Z431 65),(R u57 Z1250 57),Z2439,Z3746⟩,⟨Z664,Z1553,(R u60 Z2667 60),Z4106⟩,⟨Z804,Z1799,(R u57 Z3010 57),Z804⟩⟩,⟨⟨Z156,(R u86 Z1053 86),(R u60 Z2242 60),Z3412⟩,⟨Z509,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2523 121),Z3940⟩,⟨(R u7 Z716 7),Z1585,(R u101 Z2742 101),Z4152⟩,⟨Z873,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3116 57),Z873⟩⟩,⟨⟨(R Z189 u67 67),(R (R u86 Z1128 86) u94 94),(R u101 Z2317 101),Z3545⟩,⟨Z548,Z1389,Z2586,Z3982⟩,⟨Z758,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2824,Z758⟩,⟨Z906,(R u101 Z1941 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z906⟩⟩,⟨⟨(R u7 Z343 7),Z1182,Z2389,Z3645⟩,⟨Z597,(R Z1443 u124 124),Z2626,Z4032⟩,⟨Z779,Z1712,(R u121 Z2935 121),Z779⟩,⟨Z945,(R u121 (R u106 Z2100 106) 121),Z3259,Z945⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1008,Z2219,Z3328⟩,⟨Z446,(R u121 Z1270 121),(R (R Z2461 u64 64) u176 176),Z3756⟩,⟨(R Z675 u142 142),Z1562,Z2689,Z4112⟩,⟨(R u1 Z821 1),Z1818,(R u57 Z3014 57),(R u1 Z821 1)⟩⟩,⟨⟨Z160,(R u86 Z1103 86),(R u106 Z2253 106),Z3427⟩,⟨Z520,(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z2537 u97 97),Z3948⟩,⟨(R u7 Z723 7),(R u93 Z1590 93),Z2758,(R (R Z4158 u56 56) u120 120)⟩,⟨Z884,Z1905,(R u121 Z3137 121),Z884⟩⟩,⟨⟨(R u86 Z287 86),(R u7 Z1145 7),Z2332,Z3608⟩,⟨(R (R Z570 u28 28) u140 140),Z1393,(R Z2592 u122 122),Z3992⟩,⟨Z765,Z1638,(R (R Z2855 u103 103) u120 120),Z765⟩,⟨Z910,Z2026,(R (R (R Z3209 u94 94) u110 110) u122 122),Z910⟩⟩,⟨⟨(R u71 Z367 71),(R u86 Z1209 86),(R Z2408 u39 39),Z3663⟩,⟨Z626,(R u93 Z1490 93),Z2644,Z4043⟩,⟨Z790,(R (R Z1737 u33 33) u42 42),(R u121 Z2939 121),Z790⟩,⟨Z952,(R (R (R u106 Z2164 106) u110 110) u122 122),Z3263,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1018,Z2223,Z3376⟩,⟨Z457,(R u121 Z1277 121),Z2488,Z3821⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z1574 u29 29),Z2700,Z4142⟩,⟨(R u65 Z847 65),(R Z1842 u164 164),(R u121 Z3038 121),(R u65 Z847 65)⟩⟩,⟨⟨Z178,(R u86 Z1109 86),(R u106 Z2264 106),Z3469⟩,⟨Z529,Z1358,Z2554,Z3958⟩,⟨(R u71 Z736 71),(R u93 Z1595 93),(R u86 Z2786 86),(R (R Z4164 u56 56) u120 120)⟩,⟨Z894,(R u37 Z1909 37),(R u121 (R u93 Z3144 93) 121),Z894⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1161 71),Z2345,Z3613⟩,⟨Z579,Z1425,Z2606,Z3997⟩,⟨Z771,Z1650,(R u57 Z2922 57),Z771⟩,⟨Z924,(R (R Z2060 u103 103) u120 120),Z3226,Z924⟩⟩,⟨⟨Z387,(R u86 Z1220 86),Z2420,Z3670⟩,⟨(R u93 Z635 93),(R (R u93 Z1497 93) u94 94),(R u60 Z2649 60),Z4048⟩,⟨Z796,(R u106 Z1756 106),(R u121 Z2943 121),Z796⟩,⟨Z961,(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),Z3306,Z961⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2450957 ok2450957)
