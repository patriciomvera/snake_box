import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2292856 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16107536496) (lf 286725) (lf 286725)) (lf 468396903785332744) (lf 15906513101) (lf 132507192090855)) (node (node (lf 1216014783430770704) (lf 16107044943) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 11215908654132681310224) (lf 4353854988144777773078) (lf 8523849851)) (node (lf 118209782210711) (lf 549473243359428634) (lf 140202699612319) (lf 3260675)) (node (lf 6509830169) (lf 55530505183301) (lf 57731273498665) (lf 3285391))) (node (node (node (lf 2483200005) (lf 105565599039546) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123400) (lf 1712209) (lf 62129722499121)) (node (node (lf 5436219409) (lf 139653010145376) (lf 5436219409) (lf 5436219409)) (lf 132503030800529) (lf 6510288921) (lf 16846250171)) (node (lf 88520954912905) (lf 69823350956091) (lf 141302345490593) (lf 3326223)) (node (lf 1335331) (lf 8486430125394151096454) (lf 128108608430249) (lf 15033491552))) (node (node (node (lf 1368199) (lf 117660629778496) (lf 1368199) (lf 1368199)) (lf 11879686285) (lf 132505178579089) (lf 974947)) (node (lf 10134659219) (lf 3422855189) (lf 1810525) (lf 572024230804963390)) (node (lf 2214813717) (lf 106115691405471) (lf 15504007331) (lf 3178801)) (node (lf 2751766533) (lf 128106595131529) (lf 15772442795) (lf 123155503644696))) (node (node (node (lf 110512261111941) (lf 13422420040) (lf 110512261111941) (lf 110512261111941)) (lf 16040468655) (lf 14430134419) (lf 1859795)) (node (lf 47830433718291) (lf 7010591510958326464662) (lf 1826911) (lf 141304358904033)) (node (lf 10805829783) (lf 9371806279240076607646) (lf 4353927054535982596166) (lf 3244363)) (node (lf 10847144907794660253730) (lf 1794255) (lf 139104396091565) (lf 11275108392)))) (node (node (node (node (lf 1335429) (lf 105565330604086) (lf 1335429) (lf 1335429)) (lf 128104447402149) (lf 15906611405) (lf 140203907735727)) (node (node (lf 1302663) (lf 17046683727) (lf 1302663) (lf 1302663)) (lf 132503030849709) (lf 122609976533143) (lf 8523833451)) (node (lf 1253401) (lf 12953542829) (lf 9371950412022486253726) (lf 3178761)) (node (lf 35736342700049) (lf 13758963909) (lf 7047274537) (lf 3219847))) (node (node (node (lf 10000343173) (lf 13893058618) (lf 10000343173) (lf 10000343173)) (lf 102816082665643) (lf 53331750395921) (lf 508966138500743216)) (node (node (lf 11879456905) (lf 17046683748) (lf 11879456905) (lf 11879456905)) (lf 450611) (lf 6241869907) (lf 8389607532)) (node (lf 828750302635278484) (lf 69823350956079) (lf 1013431976714698912) (lf 3326231)) (node (lf 2886000675) (lf 40136939708425) (lf 131957033337000) (lf 16912539772))) (node (node (node (lf 40134925950981) (lf 131954281152576) (lf 40134925950981) (lf 40134925950981)) (lf 8707655931444491223180) (lf 132506252353681) (lf 1007667)) (node (lf 7748434236364146507923) (lf 3355738132) (lf 68725987057741) (lf 141304358756543)) (node (lf 17593931038732) (lf 140200686117047) (lf 57731139264549) (lf 3326257)) (node (lf 95119098552483) (lf 1044945627757707400) (lf 68727060930667) (lf 138548666662936))) (node (node (node (lf 110512261243017) (lf 126457259802696) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 14832672917) (lf 2072821)) (node (lf 47832446984211) (lf 855785096552431766) (lf 53332690001951) (lf 141304224686273)) (node (lf 12819095707) (lf 4362584096) (lf 4353927053985891008550) (lf 3211601)) (node (lf 127005338443943) (lf 1925339) (lf 1135037413930401964) (lf 139649252048936)))) (node (node (node (node (lf 1335443) (lf 13893025846) (lf 1335443) (lf 1335443)) (lf 97318121808009) (lf 663631) (lf 140203773452463)) (node (node (lf 927837191354318982) (lf 126458199326806) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751766697) (lf 122060220711062) (lf 8255135803)) (node (lf 144128933447761928) (lf 12886425772) (lf 436900847076180000) (lf 3178765)) (node (lf 123705863954585) (lf 918844288368394372) (lf 62129454227497) (lf 12214919222))) (node (node (node (lf 11074117765) (lf 126456320278586) (lf 11074117765) (lf 11074117765)) (lf 129205167055019) (lf 62128917192721) (lf 132507057856721)) (node (node (lf 14027202705) (lf 138554572243056) (lf 14027202705) (lf 14027202705)) (lf 3959873587) (lf 6376087579) (lf 17249050861)) (node (lf 1269787) (lf 69823216705591) (lf 1153045214430625952) (lf 3178789)) (node (lf 11476983971) (lf 3837283095438648967176) (lf 7449960547) (lf 100065759117336))) (node (node (node (lf 9740061028098951421956) (lf 1597519) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 4228259887) (lf 1728595) (lf 549504032302579762)) (node (lf 204821) (lf 531458844581576742) (lf 15101305051) (lf 1153061709118554334)) (node (lf 1302559) (lf 105015911309471) (lf 59930430971941) (lf 3178821)) (node (lf 94569275629700) (lf 745551) (lf 68727060930637) (lf 102265856147496))) (node (node (node (lf 95117487743109) (lf 14362001487) (lf 95117487743109) (lf 95117487743109)) (lf 1450033) (lf 134154513055892) (lf 974903)) (node (lf 10256777044239291965458) (lf 101717107875993) (lf 105784551419033653416149022) (lf 1157564759124213952)) (node (lf 14966841503) (lf 141300197744817) (lf 1071984270166999206) (lf 3211615)) (node (lf 127005875364007) (lf 6241787981) (lf 69826572574823) (lf 1597612)))) (node (node (node (node (lf 1089541) (lf 126456051843126) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 1712335) (lf 9372026984762097385646)) (node (node (lf 3288473609) (lf 15033204832) (lf 3288473609) (lf 3288473609)) (lf 132504104607917) (lf 53332287348761) (lf 16980598971)) (node (lf 88520954929301) (lf 1564735) (lf 123710025212113) (lf 3211535)) (node (lf 123708011454617) (lf 1468229558850879559) (lf 7584161833) (lf 13422878792))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (lf 1053944579064422562) (lf 101553901350691461298454544) (lf 9445818464107209818288)) (node (lf 1812111379) (lf 12282388643) (lf 14967070931) (lf 2089087)) (node (lf 102815008776339) (lf 96111964126363120197550110) (lf 6778806307) (lf 3326247)) (node (lf 8338730055520019054755) (lf 114912455614661) (lf 16040960235) (lf 109961363914776))) (node (node (node (lf 92918464454789) (lf 15436636262) (lf 92918464454789) (lf 92918464454789)) (lf 4228243495) (lf 1761491) (lf 2007219)) (node (lf 10268876933) (lf 105015642841255) (lf 16980386013) (lf 1148555359906676926)) (node (lf 6375612447) (lf 140200551833775) (lf 468429893160960036) (lf 3227975)) (node (lf 56628540153895) (lf 1695949) (lf 139104396091627) (lf 11274936360))) (node (node (node (lf 253969) (lf 819279) (lf 253969) (lf 253969)) (lf 35737416572945) (lf 52232641470487) (lf 7986798679)) (node (lf 100615985504407) (lf 1531963) (lf 140202833862871) (lf 3187075)) (node (lf 35736342749209) (lf 1630403) (lf 1908841) (lf 3244397)) (node (lf 1384489) (lf 7315497029) (lf 69826438291503) (lf 14362706006))))) (node (node (node (node (node (lf 141839281831940) (lf 16912842876) (lf 141839281831940) (lf 141839281831940)) (lf 468400752277372936) (lf 14832738501) (lf 140203907735787)) (node (node (lf 1187975) (lf 16107823216) (lf 1187975) (lf 1187975)) (lf 11216124826914795094032) (lf 4353827965996922093590) (lf 8389615723)) (node (lf 6715326495144419672198) (lf 549471593488007194) (lf 140202699579551) (lf 3293443)) (node (lf 4362346513) (lf 55530236715013) (lf 7584161895) (lf 3342703))) (node (node (node (lf 4630683653) (lf 13087752250) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034107016) (lf 53331750395977) (lf 508967238281003088)) (node (node (lf 9731940489) (lf 15435874404) (lf 9731940489) (lf 9731940489)) (lf 132504104607889) (lf 5973286937) (lf 16846119099)) (node (lf 101715631349909) (lf 35738356211759) (lf 141302345474257) (lf 3211543)) (node (lf 2617548835) (lf 8486466157489704943750) (lf 132506789159081) (lf 1106020))) (node (node (node (lf 1630343) (lf 123158187999296) (lf 1630343) (lf 1630343)) (lf 15906250925) (lf 132506252353737) (lf 974899)) (node (lf 10403094675) (lf 409636) (lf 68725987057755) (lf 572024230268092478)) (node (lf 6241394715) (lf 140200686117051) (lf 15772442787) (lf 3211569)) (node (lf 6778331173) (lf 1044949476249747652) (lf 9224444023324234498218) (lf 10201366552))) (node (node (node (lf 92919001391241) (lf 117661166649416) (lf 92919001391241) (lf 92919001391241)) (lf 11745452199) (lf 14698569875) (lf 1859763)) (node (lf 30238650343447) (lf 855785096552530086) (lf 53332690034775) (lf 141304358904001)) (node (lf 12819112095) (lf 1581121) (lf 4353927054535982596134) (lf 3293515)) (node (lf 100616656707747) (lf 1925327) (lf 132507057627309) (lf 126455112319016)))) (node (node (node (node (lf 1597573) (lf 13087719478) (lf 1597573) (lf 1597573)) (lf 97318121824393) (lf 14832738445) (lf 140203773485287)) (node (node (lf 1433735) (lf 17047347326) (lf 1433735) (lf 1433735)) (lf 106114751783081) (lf 122060220809414) (lf 8523833435)) (node (lf 13745439023113) (lf 16980123835) (lf 1843297) (lf 3211529)) (node (lf 53330676293657) (lf 112713432342661) (lf 57731273269289) (lf 10201653272))) (node (node (node (lf 11074084997) (lf 117660227125306) (lf 11074084997) (lf 11074084997)) (lf 102815948431523) (lf 62128917192777) (lf 132507192107241)) (node (node (lf 14026940553) (lf 131956831289446) (lf 14026940553) (lf 14026940553)) (lf 483379) (lf 6241869851) (lf 8389607516)) (node (lf 828746454143238280) (lf 69823350956063) (lf 1153045214564941984) (lf 3195163)) (node (lf 11208532131) (lf 44535120453641) (lf 1925227) (lf 17046757502))) (node (node (node (lf 40133852274697) (lf 138551351017536) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 8855446076609906966728) (lf 811091)) (node (lf 1220629) (lf 294932) (lf 6510321741) (lf 140204578824415)) (node (lf 50579682574356) (lf 140200686117039) (lf 59930162520133) (lf 3244351)) (node (lf 95119098552453) (lf 1044949476249747592) (lf 68726792478821) (lf 139648178307096))) (node (node (node (lf 7379382255801213173892) (lf 131954818023496) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452263) (lf 134155184259268) (lf 1040503)) (node (lf 47832447049751) (lf 855784546461073558) (lf 69825498701855) (lf 141304224555201)) (node (lf 14966579355) (lf 35738289045536) (lf 131407277777095) (lf 3244369)) (node (lf 127005875314855) (lf 1053962173398220994) (lf 1957999) (lf 12215222326)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (lf 128104984289445) (lf 647239) (lf 9372026984762366017742)) (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 97318390276241) (lf 999917328870719638) (lf 17114833147)) (node (lf 396334361072549908) (lf 16913006778) (lf 436900847076114464) (lf 3195149)) (node (lf 123708011454623) (lf 1630279) (lf 7047258185) (lf 12483354682))) (node (node (node (lf 13221601413) (lf 131953878499386) (lf 13221601413) (lf 13221601413)) (lf 837765199746654370) (lf 101553310987325458780586000) (lf 9445818464107210014928)) (node (node (lf 7674638256168252833928) (lf 139654083887216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405347) (lf 14967087323) (lf 17249050845)) (node (lf 3959644179) (lf 69823216705583) (lf 1859683) (lf 3211559)) (node (lf 15235080355) (lf 3837319124235667931144) (lf 8255299691) (lf 102264782405656))) (node (node (node (lf 9740205143287027277828) (lf 14362894422) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 7449485359) (lf 6107619411) (lf 2056437)) (node (lf 1677893637) (lf 531458844581576726) (lf 139103322218715) (lf 1153061709118554302)) (node (lf 2214846491) (lf 140200551866551) (lf 59930162274341) (lf 3227973)) (node (lf 1368103) (lf 876623) (lf 68726792429645) (lf 105564391079976))) (node (node (node (lf 112711552868493) (lf 14362992726) (lf 112711552868493) (lf 112711552868493)) (lf 35737416622121) (lf 1098999269451923604) (lf 8523800679)) (node (lf 87421443301523) (lf 106115288604825) (lf 105785658228184424664121374) (lf 1157564758318907584)) (node (lf 1318945) (lf 12953526433) (lf 1044962122311188646) (lf 3244383)) (node (lf 6715398561535624495238) (lf 7315529805) (lf 62129856897071) (lf 13423181896)))) (node (node (node (node (lf 1409359877) (lf 131953610063926) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123428) (lf 1695943) (lf 1974385)) (node (node (lf 5435957257) (lf 126458870415456) (lf 5435957257) (lf 5435957257)) (lf 132503030833297) (lf 5973401673) (lf 17114816747)) (node (lf 84122774184073) (lf 35738356244535) (lf 123710025212065) (lf 3244303)) (node (lf 123708011454609) (lf 1468229559387799623) (lf 7047028777) (lf 1105999))) (node (node (node (lf 7231862348606289805445) (lf 109964048269376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686315) (lf 123709085556937) (lf 9445818464106941382832)) (node (lf 5570207763) (lf 12282388627) (lf 16846151899) (lf 69826438225983)) (node (lf 102265185853586) (lf 96114251522628260181950494) (lf 7181492323) (lf 3195179)) (node (lf 1351717) (lf 128106595147973) (lf 15906726059) (lf 10201194520))) (node (node (node (lf 110510650499205) (lf 16107724912) (lf 110510650499205) (lf 110510650499205)) (lf 7449468967) (lf 1794259) (lf 2056419)) (node (lf 83572884127876) (lf 105015642841239) (lf 139103322218701) (lf 141304359002353)) (node (lf 4228112407) (lf 140200551833759) (lf 486445941139210276) (lf 3342663)) (node (lf 56628540137507) (lf 1679555) (lf 132507057873069) (lf 13892911144))) (node (node (node (lf 647185) (lf 1695844) (lf 647185) (lf 647185)) (lf 62126769446953) (lf 47834326425623) (lf 7986798647)) (node (lf 118208171548823) (lf 279255615845777434) (lf 123710025162911) (lf 3195139)) (node (lf 53328528793625) (lf 1728707) (lf 62129454243941) (lf 3309933)) (node (lf 26940786663461) (lf 7315628109) (lf 110620845065368920025317422) (lf 15033794656))))) (node (node (node (node (node (lf 1106053) (lf 17047060606) (lf 1106053) (lf 1106053)) (lf 468400752277356552) (lf 15906480325) (lf 140203907735783)) (node (node (lf 1302673) (lf 16912449615) (lf 1302673) (lf 1302673)) (lf 97318524526761) (lf 4353854988144777674774) (lf 8389615707)) (node (lf 7895918115861830975622) (lf 12819325099) (lf 8265145767599913156766) (lf 3326211)) (node (lf 6509830161) (lf 1459208065542299652) (lf 62129454243913) (lf 3252619))) (node (node (node (lf 4630814725) (lf 109963645616186) (lf 4630814725) (lf 4630814725)) (lf 1400875) (lf 62127843418185) (lf 508967238281003056)) (node (node (lf 10805715085) (lf 16107044964) (lf 10805715085) (lf 10805715085)) (lf 8855234388183685070992) (lf 1794139) (lf 2072701)) (node (lf 6789122479188201341064) (lf 35738356211743) (lf 123709890896033) (lf 3227927)) (node (lf 2885984291) (lf 1646665) (lf 131957033582792) (lf 15436144742))) (node (node (node (lf 1122313) (lf 12885721152) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 123709085524113) (lf 1007715)) (node (lf 12013707411) (lf 409620) (lf 6510321755) (lf 572022031244836926)) (node (lf 6241345557) (lf 106115691372719) (lf 1053968771877191842) (lf 3244337)) (node (lf 6778298373) (lf 936859236700815496) (lf 1941613) (lf 126454038577176))) (node (node (node (lf 110511187435657) (lf 123158724870216) (lf 110511187435657) (lf 110511187435657)) (lf 12819226795) (lf 14832787605) (lf 1728691)) (node (lf 47830836387863) (lf 855785096552530070) (lf 69825498701915) (lf 141304358772929)) (node (lf 14966595743) (lf 35738356162593) (lf 4353900032388126785574) (lf 3342667)) (node (lf 127004935774371) (lf 1794243) (lf 139104127393965) (lf 131952670539816)))) (node (node (node (node (lf 1204359) (lf 109963377180726) (lf 1204359) (lf 1204359)) (lf 101716168335497) (lf 8707854109071898083468) (lf 131407411994799)) (node (node (lf 1433759) (lf 123159664394326) (lf 1433759) (lf 1433759)) (lf 132503030849705) (lf 122060220809366) (lf 8523833403)) (node (lf 48930482233367) (lf 16980074669) (lf 53332690051105) (lf 3227913)) (node (lf 53330676293649) (lf 13490495621) (lf 7584161893) (lf 11275395112))) (node (node (node (lf 13221568645) (lf 123157785346106) (lf 13221568645) (lf 13221568645)) (lf 129204227498147) (lf 53331750363153) (lf 141303419363565)) (node (node (lf 11879587985) (lf 138553901154406) (lf 11879587985) (lf 11879587985)) (lf 417827) (lf 6376087635) (lf 8389492828)) (node (lf 828750302635278472) (lf 34638576148527) (lf 9445746397716005126304) (lf 3244315)) (node (lf 11476967587) (lf 48933703852101) (lf 7449976939) (lf 92369177608216))) (node (node (node (lf 40134926016521) (lf 139650862661696) (lf 40134926016521) (lf 40134926016521)) (lf 3288719403) (lf 8265082710607389065360) (lf 811059)) (node (lf 1677893651) (lf 1499191) (lf 8389402717) (lf 140204578693311)) (node (lf 50579682574348) (lf 140200686117023) (lf 59930162520101) (lf 3277119)) (node (lf 94569275629730) (lf 1044949476249731208) (lf 68727060930661) (lf 11544100904))) (node (node (node (lf 7379454313395251101828) (lf 138551887888456) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040583343) (lf 120960373522580) (lf 974951)) (node (lf 10256632915856673923090) (lf 106115288719529) (lf 69825364451415) (lf 141303419248833)) (node (lf 12819095703) (lf 4362469408) (lf 127008828350631) (lf 3342673)) (node (lf 127005338427555) (lf 1679437) (lf 62129856929895) (lf 12483657786)))) (node (node (node (node (lf 1597603) (lf 123157516910646) (lf 1597603) (lf 1597603)) (lf 128104447385737) (lf 778319) (lf 8855513644349823500462)) (node (node (lf 3288473613) (lf 138552827412566) (lf 3288473613) (lf 3288473613)) (lf 132503030833321) (lf 53332287348809) (lf 16980599019)) (node (lf 396334361072549896) (lf 16912957612) (lf 436900846807679008) (lf 3244301)) (node (lf 106113677861009) (lf 56630687899719) (lf 7047258153) (lf 12886007872))) (node (node (node (lf 11074183301) (lf 138550948364346) (lf 11074183301) (lf 11074183301)) (lf 1053937981860438178) (lf 101553901283135817486237712) (lf 9445818464107210014896)) (node (node (lf 1204243) (lf 139654889193596) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 14832853203) (lf 16980484317)) (node (lf 6107389979) (lf 69823216705567) (lf 6913040483) (lf 3227943)) (node (lf 12013887651) (lf 3837319128084159971336) (lf 7449960491) (lf 105563317338136))) (node (node (node (lf 9740205152083120300036) (lf 15033983072) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 3154468903) (lf 5839151123) (lf 2007267)) (node (lf 172037) (lf 531454995955236886) (lf 16980353243) (lf 1153061709118423230)) (node (lf 2214846487) (lf 140200551866543) (lf 486445941139456068) (lf 3342661)) (node (lf 30239321546787) (lf 876635) (lf 13429734148749317144652) (lf 13087604776))) (node (node (node (lf 112159850864772) (lf 15033172047) (lf 112159850864772) (lf 112159850864772)) (lf 62125695688745) (lf 134155184144532) (lf 8523800663)) (node (lf 100615582834835) (lf 105565532897448) (lf 123710025195735) (lf 1157563658807279808)) (node (lf 4362346527) (lf 9445602264933327044768) (lf 1071984270166769830) (lf 3277151)) (node (lf 8486285992611741450374) (lf 5436448781) (lf 69826572574767) (lf 1409103)))) (node (node (node (node (lf 2483101701) (lf 138550679928886) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 1827023) (lf 62129856946225)) (node (node (lf 3288604689) (lf 131956428636256) (lf 3288604689) (lf 3288604689)) (lf 106114751733905) (lf 5973401625) (lf 17114816731)) (node (lf 101715094462613) (lf 35738356244527) (lf 141302345490641) (lf 3260687)) (node (lf 864779649745617040) (lf 127008023060679) (lf 132506789404873) (lf 1695879))) (node (node (node (lf 1122439) (lf 12885549120) (lf 1122439) (lf 1122439)) (lf 11611234469) (lf 132505178579145) (lf 9445818463007429755056)) (node (lf 3422740499) (lf 12550824099) (lf 14967070875) (lf 572024230805094494)) (node (lf 119857371898002) (lf 106115691405495) (lf 6913024035) (lf 3244331)) (node (lf 2751766563) (lf 110514274869385) (lf 16846282987) (lf 13892780056))) (node (node (node (lf 92919001325701) (lf 16913031292) (lf 92919001325701) (lf 92919001325701)) (lf 7449600047) (lf 1728659) (lf 2056403)) (node (lf 1237015) (lf 100617327796375) (lf 16980353229) (lf 141304359002337)) (node (lf 6375596055) (lf 7084410014100092207262) (lf 1892455) (lf 3162443)) (node (lf 56628540203047) (lf 1794253) (lf 139104127639725) (lf 117659019165736))) (node (node (node (lf 647199) (lf 15435874383) (lf 647199) (lf 647199)) (lf 62125695639569) (lf 52232641372183) (lf 7986667575)) (node (lf 118209782161559) (lf 549473243359494186) (lf 140202833862815) (lf 3227907)) (node (lf 53330676293663) (lf 1859779) (lf 7047274597) (lf 3211631)) (node (lf 26940786647049) (lf 14027432133) (lf 110621361578709332567638062) (lf 1409124))))) (node (node (node (node (node (lf 1204357) (lf 102266795671606) (lf 1204357) (lf 1204357)) (lf 92919941079177) (lf 13758931085) (lf 132507192058031)) (node (node (lf 1433745) (lf 16913129596) (lf 1433745) (lf 1433745)) (lf 106114751783085) (lf 122609976631495) (lf 8389615675)) (node (lf 7896026205551422750854) (lf 9224227823600260169882) (lf 9371954918371161129118) (lf 3350935)) (node (lf 6510092321) (lf 1459221259950268420) (lf 7047274569) (lf 3187075))) (node (node (node (lf 9463472261) (lf 12482895930) (lf 9463472261) (lf 9463472261)) (lf 1342130966160039970) (lf 62128917192781) (lf 508967238012370992)) (node (node (lf 10805715081) (lf 16912449636) (lf 10805715081) (lf 10805715081)) (lf 1466419) (lf 6376104027) (lf 68727664902236)) (node (lf 720660063086346376) (lf 69823350956087) (lf 1153045214564942032) (lf 3277079)) (node (lf 6644080675) (lf 44535120453701) (lf 128108541313192) (lf 16107233392))) (node (node (node (lf 40133852209157) (lf 126456722931776) (lf 40133852209157) (lf 40133852209157)) (lf 15906218125) (lf 132505178546321) (lf 1007699)) (node (lf 10403111059) (lf 3355738132) (lf 8389369947) (lf 141304358887615)) (node (lf 6241394709) (lf 106115691372703) (lf 59930430972003) (lf 3309873)) (node (lf 10773348921001831055364) (lf 8560226109437932765320) (lf 62129722712165) (lf 131951596797976))) (node (node (node (lf 110512261177481) (lf 13422592072) (lf 110512261177481) (lf 110512261177481)) (lf 16040452267) (lf 14161584277) (lf 1126034062429536434)) (node (lf 47832447000599) (lf 828762948696850582) (lf 69825498701911) (lf 141304224686305)) (node (lf 10671579287) (lf 4362584112) (lf 4353927054535982366758) (lf 3178833)) (node (lf 100617059377319) (lf 1925315) (lf 1080994218401956012) (lf 138549740404776)))) (node (node (node (node (lf 1335431) (lf 12214460470) (lf 1335431) (lf 1335431)) (lf 128105521160359) (lf 1695823) (lf 140203773485231)) (node (node (lf 1695919) (lf 14362116182) (lf 1695919) (lf 1695919)) (lf 132504104607919) (lf 118211594469526) (lf 8255266875)) (node (lf 48930482233365) (lf 16980123821) (lf 436900847076180048) (lf 3326217)) (node (lf 106113677910169) (lf 13758931077) (lf 62129454227529) (lf 1409159))) (node (node (node (lf 10000375941) (lf 12483067962) (lf 10000375941) (lf 10000375941)) (lf 129205167038635) (lf 62127843385361) (lf 141303419347177)) (node (node (lf 14027071633) (lf 139653412798566) (lf 14027071633) (lf 14027071633)) (lf 417811) (lf 8255168603) (lf 17249050875)) (node (lf 828750302635262088) (lf 34638576148511) (lf 1153045214564843680) (lf 3277083)) (node (lf 15235063971) (lf 3837319128084159971396) (lf 7315742819) (lf 11543969816))) (node (node (node (lf 40134926082057) (lf 13423370312) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 8855446076609906966672) (lf 679987)) (node (lf 172051) (lf 34638307581975) (lf 8389369933) (lf 140203773386943)) (node (lf 50579682525196) (lf 105015911309487) (lf 55531981545509) (lf 3350935)) (node (lf 94569074278532) (lf 647245) (lf 62129722662989) (lf 100066832859176))) (node (node (node (lf 1207006482650996740) (lf 139651399532616) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 8781505959783715651750) (lf 134155184259220) (lf 974935)) (node (lf 10256777031044749778962) (lf 106115288719513) (lf 69825364418591) (lf 1157564759124345056)) (node (lf 14966579351) (lf 12953575601) (lf 1071984270166999238) (lf 3342675)) (node (lf 127005875298467) (lf 5436448837) (lf 69826572574827) (lf 12886310976)))) (node (node (node (node (lf 873787397950718084) (lf 12214632502) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521160329) (lf 909391) (lf 9372026984762365821102)) (node (node (lf 2214731785) (lf 139652339056726) (lf 2214731785) (lf 2214731785)) (lf 106114751766673) (lf 6510288983) (lf 16980599003)) (node (lf 396334361072533512) (lf 16913006764) (lf 436899747296051232) (lf 3162383)) (node (lf 123705863905425) (lf 1468220762757857351) (lf 7584161865) (lf 1597575))) (node (node (node (lf 13221666949) (lf 139650460008506) (lf 13221666949) (lf 13221666949)) (lf 1053944578930204834) (lf 101553901350691461298487312) (lf 8892402629997261095088)) (node (lf 1543675923) (lf 12550856883) (lf 14832853147) (lf 9445872513900345131228)) (node (lf 10404369013426501148690) (lf 69823216672815) (lf 7181475939) (lf 3309863)) (node (lf 15235113123) (lf 3837319128084159954952) (lf 4501501009324950700074) (lf 13087473688))) (node (node (node (lf 84122371432581) (lf 1597540) (lf 84122371432581) (lf 84122371432581)) (lf 7449468971) (lf 1522266157846519826) (lf 2007251)) (node (lf 10268876947) (lf 105015777091763) (lf 15101305037) (lf 1153061708313116862)) (node (lf 4228128799) (lf 140200551866527) (lf 486445941139456036) (lf 3211591)) (node (lf 30239724216359) (lf 1486246157188972620) (lf 13429788193594314408012) (lf 109962437656616))) (node (node (node (lf 112161729912964) (lf 15034081376) (lf 112161729912964) (lf 112161729912964)) (lf 62126769446959) (lf 1761367) (lf 8523800631)) (node (lf 118207768879251) (lf 105565532897432) (lf 140202833862875) (lf 3162371)) (node (lf 6509830175) (lf 1614019) (lf 1071983720075411622) (lf 3318163)) (node (lf 8486322024707295297670) (lf 6241755205) (lf 69826438324327) (lf 1695916)))) (node (node (node (node (lf 1409392645) (lf 139650191573046) (lf 1409392645) (lf 1409392645)) (lf 8560118005452542083208) (lf 1958095) (lf 62129856716849)) (node (node (lf 5436088337) (lf 138553498501216) (lf 5436088337) (lf 5436088337)) (lf 132504104607913) (lf 6510288969) (lf 17114816699)) (node (lf 88520954929289) (lf 35738356244511) (lf 123710025113761) (lf 3293455)) (node (lf 1008911880453079184) (lf 7896134315035445444742) (lf 132506789404841) (lf 14362402902))) (node (node (node (lf 1237127) (lf 13893107776) (lf 1237127) (lf 1237127)) (lf 15906218155) (lf 132506252353741) (lf 1007735)) (node (lf 5570224147) (lf 12550824083) (lf 9224371956933029675162) (lf 572024230805094462)) (node (lf 119859250970779) (lf 106115691405487) (lf 15772475619) (lf 3309867)) (node (lf 6778298403) (lf 128107132035269) (lf 16040943787) (lf 117657945423896))) (node (node (node (lf 110511187370117) (lf 17047249022) (lf 110511187370117) (lf 110511187370117)) (lf 12819243183) (lf 14698602707) (lf 2056371)) (node (lf 30238247673875) (lf 105015642742935) (lf 1135030266232520908) (lf 141304359002305)) (node (lf 6375858207) (lf 9371810785588751483038) (lf 61029808136231) (lf 3195211)) (node (lf 10846928735012546469922) (lf 1925325) (lf 139104396091597) (lf 123156577386536))) (node (node (node (lf 647215) (lf 15436734566) (lf 647215) (lf 647215)) (lf 62126769446929) (lf 4353854988144777773126) (lf 2056315)) (node (lf 118209782145171) (lf 549473243359494170) (lf 140202699612375) (lf 3252619)) (node (lf 4362346521) (lf 1613893) (lf 57731273498697) (lf 3244399)) (node (lf 468400752277372964) (lf 14832771277) (lf 110621361574202983892762670) (lf 15436447846))))))
set_option maxRecDepth 524288 in
private def p2292856 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2942530c59d0c0a18ea52fc6030bb618e252ec2a911e1296e0dd8a5985520b0a470c31911c1295e0e182c694ab130451d496985ca0b8c07c896894a7079c1714a518c7618f420485b907d512d625a84b30915273e33589ce949f100c1ff83c2949b19942464a4b868e0d140484a498cba1b42481c9030b36161c3f14a4786ee0de41e1490392061f5a49ac29d126916f636b86d5083e197c2de82e303d61852522c35906b60242521c0fd0259290603180b2947f107c20c863a947b190c1624a3b8d021aaa465c7930121208e34f8823119528e606e8a3789c2123211ac5bf046928d611581b89467261c16249a38caa268a518c45309c611fa517c6810d8128b63c386f700051d4e3c28752945707ac034822094530374241470d8f0a1c32513c6050add28962a0866692830bb44a04a23891e124422f850694430c6c50fc837061a201250ec6871437133435547658eca0f5a50cc2a913f5285e2dc863a942b070c2c8820494270aa416a4a1188b211ba507c4d5097d283621683b492730b9c17282691271282e18d836888eb0c64175446d88da195c23a4a0980d20f22503c53b0a7a2362502c0e301be1bfa501c42b076d2806073867d05a527ce1ca8564850f0a5c1438090919f0a0446780808d5f1abc47149eb855627da38cc7190101238e34988e314021f2a4e5c8ef106d238e34988e3139527161ca89758a6a1582471c69311521a4c47187e90d3227d441b48e38d261a5434c883710be222c4ba89f311c60aac4fb87ab10be197c32e865308e60e3c1b483190636207c17882e305ca27ac4e249f38d261a5442f888b12ea238c0b989f113e62282500c69913ff20dc4fec2ab13f7034416249f988e627de06582c493eb070c47349f3830e272a4f8c65d0ca614c41fe846a93df10d404087670f0e1c5a4f6c0f7019127ae0e981e503c622bc40f867b13d30ac418d82d093cf074c16849e583d60b8a4f1c18706d92786215851693bf03fc17349dd8ce2207a3b0c76107ad276e0bf836893b303f424749d7808a08124eac0fd05c9274e18c82e293a3013c08b49cf8cda22ba4e6c0fd05e20b924e5c84d13930c3c402411f823e08624e3c5a30c79271607a80169387078c17149c183a615924dfc263036208e2482c191120926f607e82e691eb19ec47a49b783b2162c10041d189aa26da0e6c1cd0012074225bc4b7027926ee0ca829d05e60dd219dc08106761d3638e87810e9926e62e686a8936f116c23949b581f612324d9c5d90c0218ca4d8c4f5135f117c24549ad81f202424d5c6ed033214c24d4c17306d1269e1938366934b1304355428d851a02424d1c1eb0ae5268606c847080bf017c1c683c8933f18140f5857092ab196c36942a38d262552147c2a3051e02424cec44701211d76224852e8df31be43ae83d6933703f44a849998a6a155a4cbc7890df526561d185a1073d264e34086a88d8b16b42d88554897b05ac25e850680d70ecc04d83ae804f086c10e82f1004e028c03546c38d8a18fc36149918d1a0bf24c7c6430c921b024c6c609051a18ea4c5c67706620b4a4c4c5f70d79261e32486aa930b1d7c1eb498386aa0d5c048498189f21b52383c72907ae1c1c3b2494385560b2219fc33f128525fe27386c092fb0d4c172497b83ce0d3c17049798cc211ba4bbc43b0a6125d634a869707d525ce221853092e30d2c1a6809092df08840d5822292db0cf4172496b83c60b9a4b4c1e70121259e04c836c92cb19b433787e3073a1f724b1c29512c3178431e495f8a4e14c40b2819c92bb0d6c172495b880a100c35b495983d6087a4abc6930d6d255630286d292a71a7c1834951873a123a4a7c6870d5525360f182b905cd252e0f1821892930d2436949478a6a15f42ac4945802e0ddc1bc83c892870d04048494183ce24fe1a282e8927b078c15c82e09277097c49cc163012124de14581e7044124d614580909267116c23749318332049a395c1370e461e24395492f925e0a4414a8848925f1fbc14f8800925b035c095473b8f121cea495c443079524a622e80c8924f208c3c98016924b21140cc8898924706640964921853e18ea48fc3310d8124762f985ed123702041eb87190f121d7a48cc37f08e1245e26c846e922b1164247491382fe0db2488c4590919243e0ec8562921b1274431490b88b2122a484c0d708ba11ba0a1c2ff0d56050c1b449078376088a482c1970121240e2c488689203020402a87170f0e1c2247fc67b0ac6193416a48fd8b8a1304356472181021c1c39048fb899a14420fbc1b103ed23e6260846e91ef064c0cd809091eb076416848f383760b0a463c67b118d23c60e182c291df0aac16248ed83160da2475c31b11d3061c1b446ff8006020437d87890e311bf600186ff0df9239e15582c291cb0aa416248e389aa13741f548e181ba0b4a46fc2a9058d23761a483530621236e042808706b9236600183d70dfa1e143b048d789b21ada46ac449054218ea469c6870d5123460408283119f1c5c3c38740919b133428748cb8d361a741f548c98b3e07ac11043e787ce005a463c1d90ac6193416848c583ba17cc2b148c381d613a419288c18902193c16948bf884e132c28b48bd898a138c28848bb9176125c24f88629177223424d88649173125c25087be916f22dc4518583114922de2c6857d1155) (q (ReplayFast.packedGroup 6 0x17842f28b37910600540058013002d2cd63fe85e111492cce0c5836c966309ec3f74b2f90420c3c3f64b2d82f62cae0ad81129653070c1654b278f6a2c9618787ae9647061428b4b2184f60d9a58fc27b13c52c760ff801d04052c6e58c88b30dce228258cc6dd0db6227258bc411082e189a58ac18b16212c4e1bd837d0ccd2c4620884150a292c3e44486df10792c3613d836c961721d43738880961309cc18e8366960f2c1c42686db10912c1e36f86e911652c163b884f09607265c07843358d1a057419a4b01882e105435e4aff8d1a13ac19a4afd8d1a0ccc2fa86be95ef1f6c57b4afb8b9e1d8257cc3210d812bde005801500261dba57ac32115c110d621a851495e717c433986bc866b0cd43604af18642276a56bc83f15ad2bbe194832b0e052bb629a85810aad1be621a86f90ecd2bae346832112fd2ba62dc861495cf03040824ae59022005400580130f312b8e13481f495c31a3454c426184c2185256fc32106cd25fe33a897e953319cc54c43998e061c7c1cc4add8cf607642c08adb8a6a1592566c00b15992b663fb88010bbe2b3e0058ace95af0054009800b0f112b5634782fc95a7109c48d4ad18b6a1cfe001873f044d2b3e00980150ec52b3600a8013124d2b2e27086d4959319dc1684ac78c1615ba562c8990b2a1f7a561c167018e041a560c6530cba11ba55fc899037e2af643a86fe957711243708530957309dc2e4891a841b074c16a80dd024e08340944ab78c1614fc2e149798caa25e2539c2a9109e0b1406e8a72941f116c27b8a0e85c30a4c14282e0956b0adc0e481e305ce0b8c07c834f0122018c149821882d7035c07a80f3024a25ec0318090820304f4080816b09192a8e3db849d0f0d291e3f884a10f6d22e645c888d093a1f02507c6a3097d27b64508497112d278640684a30f6126563e584a310dd24364ca890d0f71265624d84a30f7d26164c287c1094621924c2c4a1093e1ee24a9c2b706a6254a42fc0d713d921761c4843b09ae103242dc2ad055e1bf242cc66b139e07bc3bb485780b202ca079c2bf08ba03cc09c80c890ab1ab435484c7099e1a0c3b048538ca6197423848518cb21994239484f85520b4a41cc37708e500ce0198074901728b437e87310ec2174c0e347a7893e278200bc7a7002d1fc63d0880a8fab1ea43f847b78f161eda3ccc7910fa91e263ca87888f0f1e7c3c347858f4a1e123c0c7a30f011dde3d587768edf1e343b747638f1e1d8a3acc7990eb11e7634b8a0e8f2f106c4ca43eb8f3a0faa3a7c79b0e9d0de6021837883ef01040fb43a388360e8a1cfc41b073d0e8620d83a08737104c1cd439988260e621cbc413072d0fae3cb83ea802b00541f5400b80160faa009c01307d5005e42d80169017215400b47f190ba005a3dbc7b7002d1f5640580168f1320e400b478790a6005a3c2c859002d1e0642b80168eef217c00b476f8faa005a3b1c7f1002d1d6642780168e9f214400b43e587ca005a1bcc379002d0dee1bd801687b70f6c00b437786ee005a1bec37d002d1c163a787048e931d3c3a447398e9e1ce2394c74f0e511c3e3a7870e87af1ddc1eb40818eee0202001c77700051c063c087008e6b1e1439a47258f0a1c9238fc7850eb11c6e3c489848df71e2437d47138f121c4a38bc7870e2d115e3b7845687af1d8c1eb40818e3e020238bc71701011c0e38d808080071c0c00147018e02000a382c70500050e9e24a83a692d30bc44b44a3f947e291a461c67d11851d7e20b875e93e3135c4f848c58cf62312507c45b141d26662be8998932b0de44ca497b856e25ea4c5c2b1131524de17689368bfb105c2fe4435882210d22fdc4170bf517fe20b85fe89e3105427844f3882a13ca219c411086510de20884368873104421c444f86a62a8a0e8c66903a101b601e806c889b1064226444b8832113a131c4190895041601f8104820f00fc0834103807e040a0fbc26303ed07d602081f48c2b107c30a41f3808207ca283c41d0a0d0e461bb83908c27107c3094617883e185a30cc41f0c3115161be85448a1310742844505883a14121d1c37907450e7e1bc839e87430de41d0423584ce08d225ec41d09792a6e20e841915352ace1a486e306e92ac62f88aaf8a6a158a556c63f0d552aae3728aa989f214aa553c39d0add28261ce8a088e3b1c740404aa581de265e00189970e452a8e34f86d895430abc15681c10df91d363a683388df71bec0014a9f89c228ba54ec05904312a6e2948876953317c435f4a978b2a1664452493b89c21b62056c0ad12752a5632d8570952719342ab46f78006071c37b87870e612a4632682c6951f23bc4104a8d89f2110c2934a8b85360a24048477d845a06e23afc3d70bf61d7c3c4877c8817018c520812f081600bc03b4a8989c2122a543c10105c92a1632f86d4950700fc02082ea8b7b16f436a81e71503197c1714a7f80321bf253ec0fd09210b864658091056e00fc02082e0919720a44654a7b8f5a070c3e14a7987fe102431c4a7786861b5a53ac94f10490e9e28783a708fd29ce065812694e3182c3694a6f9476222a536c41d083214ba491c03f007a248a3a6c74d01011c763c0871c92ab18144aa8a2693bb19ac4ee4a6b83a606ec10e4a6983861ff2533c2a911e9299633786711025298e15482d094a3178c31c4a47948e) (ReplayFast.packedGroup 6 0x9044d98acc84830eb441a86e706c6177c31e831104822172189c3ad106a1b9c34b84d30fda178433486b6803f193400f85490585007e21083ad106a14d441885370c9a14cc4138743058a0b0c3b580cb01a206ec0e1801f0f661f443f68669062620942d08069079a0f2c1c4838d073a20ac21b846f09b220b40c38427092e2e1221bc5a110521e4c332845d08b6251456681e50ef90c4e1d688350c9a0b1433487430ed6007c161854d01961dfc29b8535104e10ac217882d09b211bc23684591056126c18983670c4a2bbc12e85fe875b191435485470a9610da00fc8330a6a20c400f88250b3a14e43268363075a061c162836d019e035405086fd06d20b0c3a2825118350eb6210883310521e4c41684390dce1364049853112be06441888a8b12c1007e210864d0b26007c24d849f075a20ac4168459086e20d433484d913ee11ba21bc64d058615345f1401f8a6a20c4322864d0586070c2a7854d0fa21fb400f859f105a258c3548834862710841bf801f105a164c1b180a10e8209dc13988330fa21fb43b4843707e6155429a88310626167c4b1c6e712c51da63b587690e8615641eac1bf038a216c1ea4c1d819e0b123a1c64d0a720b1406780d50df91d061bf801f105a164c413874102ea1d0c60e862106d215545f1831902b6057c19586410c9620d4240883710561b743498980983b028421b876d0e92306c5ebc2c30ecf19342ac4743904e0dfc00f874102ea02842c983a507da10941f983f507e20e4400c814f0aaa156c5eb80cf034e1bec3a1474181420dfc2c987170e321d043b38c1d086e0fcc5eb4c1f837e1bf25ebcbd70505307631085550ab619340d381c507ab0b1406786fa803f164c413818713c60da41288c1d0f4e145c2888423085a057c38c8c1f07aa007a60ec59313c6061c1b4825106c6209c26084cd098a132c41a8669183a10ac2168833183e0cac41b86930db61adc2f08310983b094428a83b702be026448d871716d214dc3a085c71839307e48d87170a6e1d0460ec5591837070c1414c198c0214fc5534c178c0214fc2b8499d94c2303c4ce4c158132026c3144be397c61aa2609c39d0881304627c86e10da1303e30286d102e21b4a606c09b012e1452605cb6708fd30261ca847e980f0a5431a4c0583460b0a55cc323064a1c5c3a08ab9098613245e9828295731c5c3a086ab0d5a1a1455c828298071d840d186fc98030aa45004bff84fe2ae62e88ab883af0e5424241d583ae075437f4bfd858a23e43554bfb85aa159406e8393091d2fe62e6855497ef07645fac3270cee298a5f5c2a917d60d9a5f9c6770ae6074c5314bf189862fbe34286aa97db1aac35483fb09861d825f5c2d103f707ec161482396f2208a5f4c279031a0db25f3c17302492f9627484e312352f8e322855497c3034416548f9819623e25efc2cb0586034c42d4bdd8e321c0c37d885b019a0b12549ca9305852a160b0816515092f6e2e5876097b302bc1e24bd78386156a0ffc591038607fa5eac0cb059517d62e485f497a709dc55c891b0beb1a0c35445ef8bea17bc48d4aa185962a841624bd1805200d410f4bcf830223ea5e6c6c704da0d7a5e5c1d30acd2f262c285f30c4d2f1e05b80ec978b16141ca83b4892303f44ec84910cca1b241724bc3891a0b9c134817106bd2f062bd86730be225d2558c57b1561271633a85f113892efe32286a6977b139c274833a97770dfc2aa4a85950a0b925dcc2b903de0baa5dbc42b0a29040e247848b02de03040814bb5953219142b04bb389c21452511c491091e288c3328171150d2ec61ca856697571a245d54baf83a607ac4038677064e263c1684afb8b8e2bea5d6c45908d52eae345891a975301141da4ba78c9615825d2c53f0ccd2e8e06c8471005a04aa5d0c4d508dd2e7e34586bc93430e344d04ad388622b4a5cec0e709322804327848095db070c5764b9b830e144a5ccc3950ac11d563828754972f09b430a4b9582ca14225c9c0d901ae249a502c39510551c4e4628a0489631994237401f8e261c6c258814d0296007c0374b91827a0c1a5c7c325171b05f41b44b8b85aa0b44380815b0e4e03ba5c4c0cb02e604ba163c1c5058d2e1e33b8b86851b0a841464b8785520c9c169496d856e25b25c2c8bd0ec12e0e2358b8188de2dfe01b839096fb135c21f853096f7134427b852a96f3214c2018ac096ef192435f49ad85de292c17182e503e226b2528c45308aa2362220c0fd1229039615c82bb06ed038607280e10dfd0ace15982b50df50a6e14d844114a12dd627c890a96e7183c3694b718cea139c35e4b6f81fe11844a845b18b62194248ec6290c4a10c4213891c91eb0ac419888f4865f0cbc196870296db0c6436b415d82aa05742884153863e0da40a982fe96d7094c3af4b698a6e15525b3c64b0ac92d96301869b0da12d8e3b085390df92d86139832906cd1cee39d871896bf16745aec54103de15c23bdc1bd0df5175619886be87af17541eb877a96b709e40c4c18906d92d6645288990dc222a25abc34905c92d5602783b496a7104420a850e96a3104420b8622969f1fd448d4b4d90f2246a5a5c31906d12d261908368968f09fc1b64b4583121c0a5a1c17906d12d060c08112967f221c00a800b00261f5259ec6950d2e2b5a59dcad70bbe212256ccad91673))) (q (q (ReplayFast.packedGroup 6 0x259e26284e50a21258e0e9821892c310ac287495f8a6e2d8a4acc2f3053a0a2c5258091120b03e417448d781ea24b2411ca330f2706fc0e280cf10151cb626680d11465007e413801f106a1d040df81c50e5a0b1406786fd10aa174c2e587610ea3131c5f7472d8c92261c42d872c8e830b2c16180cf01aa192415689870dfa1cb635484c7099e2f6a271c4c509ca143a1d3c4e3074d1c2e30189488a8f11ac237837f01962a442ac4475945a1d441c243ad8b9a264a106c4370aad0156308834b0da5007e59783ad0a8e06ec0e181bf038a1f4400f88310b4201543d9806911ae01e440382a9058a032c06786fd08ea20b40c38079100e20a44138b8f06d20db418c8327064609c441b8703043a024c13f81e9041a232c41981650c0a208c36c44758a8e06fc0e281bb03861f4400f8831075a168402a87b300d201e440387ed11ae1e4c4d48a7280f30bc44ac405581a20b142a381c30fa2007c418817f06d20db4138831901a20eb42d081bb054e0aa440381eb05d6087406e80450221007e2a387ed03861f440e281bf03760eb41d2801f104e19b42be8741105a11d43c987b301a205fc162836d055e216c1d886fb0e5a1c2c03c805517ba056c088447588ea0d9a3c9c06910521e4c18c895f100e0bc44b08219050a0b84482895492c30bc4414879303ce078c4828b93025d257e03488290f26209c1548325064e0c8c16288370196033c37e870303060db4138827f1066110c2d186e1043a2634482820c8e8315f433685470fda070c3e881c5037e06ec1d6801f104e061c1b4836d06320944138895f0f6601a43a084971056258440382a9171e0b1406786fd0e021c0c393827f01de20cc16a85a303a608724b0c06905e203f4095892d127a0364493474180d2061c1b6827106d20944336882712c2258c3a0880705e208640e985630b4620cc2f8861f0676057c28a4741830e0db41b482510e81258e413822305e2201c3a0cb8f05521d04381496180d209c40c3866d04fe028441985170b461334111821d106a0bc40e985e1100e158c19385eb106e1b6c31a495f84a2061c06884a1165a045c04c8bdc92ab0bc407c812c91af19bc338882b1826201a42ec2f11191152e09781610255151e1d683a5003e20a43c982c305960a9c15482ad055e034406a8807145a1ecc3a885470af216542be858d0fa220c441982f103d601a4173822101f20a322a3c5590aae0fe41c243ad803e20942c983ad0a8e127c2a5474397aa11ba2a3c743075a20942c9801f05860b2c2ac82ad055e032c06a837f0dfa209c2a3882d030e0da43a38769898211b23a3c2510a2e1444050815f0e051d0e1d688250b26007c4f1854b905a0b0c165855901960dfc2a3c46d098213644c38834875b20942c9801f0f26070c0df81c5075a15741d085470cda209c1b6836702ea05fc0c187b30a96201c220882b072a15842b2825d03be1cd4381454b8552152c3a0c2c50e2b033c37e454b86da0d9c0ba81830a930c8c3814547838a06fc2c9801f0a8e209c24d849f094620ac41687b308822dd44038837064e11d22a3c66d038a06fc2c9801f104e151c06580cf00061bf437d87470e6e15240508099076e0ed41bf8553072a20ac22c84710cd2215441a4549803e164c33683b1038a06fc0e188270e32306c0ba84750656057c1928837176e077c416856516ea28122a3c3b1038a06fc0e182c505520abc42d80030df61c5439687450e6e077c2b18547070201e438c8c1b00de05d42f68149029e12ac3b0407980f2060c04a8149029e12ac09b45478aaa187460d80a101320eda29cc66911ad11d6336836902ea060c1d887030dfa10e642d8c1c8763094c1278562875b070c3e881c5037e06ec412882710620ec413883ad019e034416080030e021bf437d87b30e6e1c9c21c836902ea061c0c1882d0e320c4c13b824f1066298c2cf880703d60bc410d443990621f4412881e104a20c643d988250b2609c40dd8793104e10e44038671064e0c9416a88370e0603bc13f80a1013211dc24d8833076e0e7c2cf855312aa215436d8834887307ac17882e905c6086407a82b900ba249a1d6c2c5054e0aa442d880703d60eb43d9817f0946044c1b480dd08e90eb6154880703d60a9c41383ad05e20c64173821906d203e403181750306232c12587028763070c3e883b1106a10e41b3836d058a0c640bf83ad0f6510e60e181c5037e209c06786fd06da21540a385cb17de202a1d8c59313c620b40e187d1038a06fc00f882706da05fc0c187b306ce0c6433484d9075a0b1406580cf158211b437e837f15de155441b85c50dba1ada1d6c2a70552201c0f582f105c50c4e33786710cd620ac403883703d60bc407e84f904832934173401f8c9a14d429c801f048220942c98437058a0b0c06780d101aa153c37d87570e160c4c028818312cd0c4e1db83b109360e6a120c535106209042d084370fa109061d688350a6a20c43268313106609044168187086e1f441b4836d058a0b0c18c827101a206ec3d9806904460bc44038327106e0a8e36d82a2886f19344784241862620cc22182408627007c29a88310a6e193429988270b1a1d0c16282c30efe03440dd81c30a9a1ecc3e886230c5201a42f5825304e209fc55387030bfe087441584ef175d09061d688350a6a20c441486e70626) (ReplayFast.packedGroup 6 0x326c52c88e507b200842078369109e298c05b81550dff068c37f4c9b883e10742278671102132661b3836d06460c944728183011e17d420787210ea2051c3b285d10d591fde18487f6992f26e443d4c858ba2320626786ac95bf221c18787f694df061428a488399020b2a38ac30d0fed18be20e841f0d261b6220cc64715e5101e06e848487b310741ec841f19390f8e07a82e687c319142b1408f8c5e1c544438a6f0832023c20f88830dce18e413883e107c60f6464d888b15be101c34c853894df1c543178a6f0fed313619388e894df220c4438c4d10ee0f841f183d91936222c537830d080d308e050891a94df103c1558aff11ce23bc190868d05fe00841b3836901720d9238ac62f0e2a29bc6118c8501aa0b2a642c1c510f5308e611888b13260fec64b82c510b61d442078c84992f308c44589930ea20fec2078c970586216c642cc850ec1325e1fd840f190a0f5c0678aad837e2362537c62f192e1c565568a6f10ee107420f8a330d5a1aac51d89870cfe1a143418ca711160b0c408871506321b6238ac021081e298c4278715034602dc4054a6f984629ba642c5cb10f5308e04788830832107420f86e10c721b5c43fc27119091c565c7840f06d20d9c0c682731236174c43d462f907e023c4418419083e1c54376862e8e2b023c4418419083e18bc43b86e30dd2222c53988868c5f1c5431c408f8fee220c047862f0b8a0f845678ca518d1106e20d841d083e19ac33686710cde222c43f881110e61b5c61189b30cb60b7c2bb4c4d8cd6326c4454a6d883a107c651471585321fda047c71510f607e42e2888308360f8404787f7159e31a4536888b15da21fc5138c4d0a8232a40f94a6d91060f843fb8acf18d217144c947db833229b238ac8830fee21ec1f08acf18d21f6c2e28c9f193221fc65588110afa14d420789990d5206fc0e286850d0623942aa86ad07ee1c543b04cab8b8a32a63548ca787c20f8c20e83d9083e1a1c3408407089e222a64fc8830fee0f845678c690b8a327c652c6a90cfe1a04611888a99470d2436b4c9f8fb6328c3368671193d328e0e988830fee21ec1f08acf18d2171465189931115328e20783e107c610741ec841f0dc221dc35486ad131a1924343868509920b0c16284070eca06fc0e2844f0e0a2044650c0b705a9327e43f81eb1021327618c831b18be1b6264dc6930db6308a64cc59f189929de20e841f14ed325e266887695930ac45644c9598820d3c0484c93952e1f92648c1c31145323e1388366991b07bc5dc811d05c5322e326864105a12a265e08af307262a2251cca390d8132265168708932f265c5e34c878ce22faa51ac1e51469321618c8366941b01345064ac986622b22641c36d06d20b2c161827915de320606a885a98ff026408b4c7d8cbe3062200c63b080218d263dc6c104ba1af263cc5d915c931de0e1880a98eb19241614c738ba613243564c7198820b8c0dc826506bd31be0e081bd0df931b6387875a98d70bbc1724a35857a15040e48a3493af160429a81c315da15642e2837f0c7a0f3413889d698d3178c2ed8b3e98cf08bc2ed86010b8531962c6862698c7238c630c66909aa1ada0b5c00d02d5309632a8c24956b003c55a491788b2245a62fc69f0d361a742034c5d8082010c2ba4c4d8836107c2ba4bd384fe2f4a2dbc4110b6d247658b891c874f114c1d3474796221d1a621c67518852ef620a8bbc8bdf105c2f74ad388222b4a5f2c41517c9230633e88c0973b19f45ce4b2d89422cb20b5c2f102d52e9e33c8ba6984b19846264ab585e22ad249ccc35127127162bd89c4950b0d6c5424a9d85262a7248bc669122d30663718c24941f1344507485f88c2217a42cc85913b92ce62ce8c18959f177459c4ab78d362ada563c53f158d2b363fb8ace880f20a456640f381ae03ca019c40700651e5e02187968747010c1d143a180860e8262dc36706da0c740c6870283eb06c40fa4c598d2219425a0c54b020d126607384991681315e2158585075d1dee16282c301aa1dea62ac4d109ae00521c1c383038a15622dbc6210b6d059e18381671721314e2c28395174f2e9c2414c51867a313e15b82e2953b072c54e439f80860e7a543ca4b150e02421a7c2b703ce0d3c1714c4d88d611bc01b80c106f92b6e2a081e50ae115fe2bf8ada989710b40c68516989310b428a49f38afe14d44f94c47931a2fb2622c38107062362621c4e712fe191c23f4c4185ce05b41714c3f8d021af261ec69f06a61b4a61dc02d04312b9e0b78ae698731b4c36881710a0930de238846f08060e4261ac03f00820b9a619c21b0056088202cc29300b22ebe0e5822293870ae44e14b6796ce120a063c0c7175d30c633983290bf21afa617c681153130862f88675184130b615c82bb0f1130ae3a4876498530e741e44c278e42172c2e98764984b0d2c30486d289d713ac3604ab18ce62ac2611c41f083a1b42610c5350af6158a5f7c06904452f6e03382228b6f2b4c30f85b686cb06341b282fd034a093437f4baf82ce0412023c0d3008e045a5c9c4f70d3a1b525c2c2b903de0b9a5b1c06d025900a6094802902592cbe15c83789523086c054821e94e71a0450d49df8576277a524c4590cd213645c14a058b420e742ba49b38836107420f8a490925118e23180c3097d263634185cb0d51)) (q (ReplayFast.packedGroup 6 0x19bc28d85030dca2e4c1c582ef18ae06641ba895d0c7e225442cc8931372223a1c5c6e519660d243df8ac509f2260436b865f0c222a0c1c589f08a3719c432188590a3620fc091834905de315c59280fd18d607c453d4b258cde140c44a863f1436223253dc0fd088200a4597450394f62c94281883f0ce22a2a281c123107e1b7c34980550c860d2407e82ef18ae340c28189f702492c9641f8cb116492b16005801519f929ee41f866f061e1fe251ec41f123520fe41f851b0ce2190c42c8123192a277627c80fd122120fe41f8c55108924fe3498459088219a423880d901ae0de45978a24907f20fc3218ca30c7e286c64f483f992a146c3388643107e21664788816907f048c34981f901fa20fc562889903861164220866919d612343a1837f09fe13742388cc301b214fc66a483f81fa190c6098187107e127c16280cb08b219a424684e108de1304288483f8c8623c4433451b83f232c453d8cb6824719bc3358cb113ba1f2c3d5889701fa20fc09187e905e207ac50a89df05ce02b415c877700ba08640e58804824719ac4ee8cb10f961eac337889701fa20fc09181f185de340c0f8893e824720fc3358cb10f9621644548595038633ac1bf866b0cde225c4ee80fd08b2123428d812308d92166335884d107e05cc6868b0d1165048e09180d910b120fe4ee866b19621f2c3378897107e03f41778a3d02512166335866f112e277407e844101ae2cbc42c82e6907f19ac337889719621f2c4ee883f11662f4468887e897a303f43d582f103d6167c5e88d0e9a1b19ac65887cb0cde225c4ee80fd0f5634443f482f103d6167c5e88d0c9a2319ac62a88a8907f19ac4268cb10f9619bc44b89dd01fa20fc3f482f103d600a4687c9df05ce0ae43bb483f8cd622a413d883e9a1b288c59782e6942b0bc40f582e8907f19ac65887cb0cde225c4ee80fd107e032c09380451429342e2238a6092bb32e4147865f01f22572684c1eb12b129c634d8a708a070dd436a80a90a060242683c1eb12b20882682c69d09fe1b62681c195031e0242603c59f180d340634e84ff0da133fe0f4809099fb004c3db4cfb864609dc1b34cf98016004c00a878099ef08bc55b46cd8cbe197417286cd091933d614688c899e707ac1788cef0122198c319c61119c502c631980b10c6933c60f7857299df30d44e6896899db021c0cf4ceb8c82156202bc057025d0d960be836499d301940484bd180ba0bc40f582e905ce30cc5e880ad0249339e02e8029025602b401a821896d716b45b54ce58d261b743684a958c0a167c54a4ce38aee1e5c2b84a5789a2295a670c9b9112630462cf86050ae92a5654a8c1099bf17943fc4cdd8c1614fc2bb4cdb91e6086266cc30f0ffd335e336866f112130ce33181eb0ae630cc59746cb83d611644d18b6f073a16845028c67091615cc56384ff0d96198c2a08b1300c2002a4cec59f0c0a31743378a65112a07ac34986db054615d46078359073e0a344ce4cd5965e199a669c4dd1985333666688a50b2621aa668c4c10f4d333e1a982b705d533362cb858d10cd332e0f38090965f0aec5974cc994ae1a6c30586d094af135c52b800b00260de44854cb38d3632ca663c4d712ed28f60658a3c998b002c00980150f0d27264e488b49987004c00580150fe1330662a88a2997f166c2ca8866992b19bc3218c94997b0fac65dc013002a0dda65cc6e30c0a252265bc643058532d6009801500161e1264bc181192d32ce30589489963190c4fd4caf8e5a22d2656c38d06ed32ae3028c1092fb0adc4be4ca98cd213e422c84d9122e12344458ca78182036a652c6050b3a18ca651c8f11131327e32188f1114d32761c6846c99331a7c64c4c9b802a1d6264cc2b70ccd2cee42485d91675325e0688112992b23c44474c67807e010c2474c57807e01041744c558c8623c2614c5dd10092dfe1288bdc9647037456fc1d3156b0c641744a9b8b8a255a545c30f0fd52a1e26e8ad694ef13644434a6994d21f32536c63f1435023e0478c94926b023c49a4a57811e31524acc08f12b1292e0478a86933b023c4ce4a23811e288a4d6c08f13590a36047828c8017023c0054013811e004a0b5c08f02d50a1e047828685c3023c1704a45811e2ad200ac08f002928060478a4a815b023c05649cd811e29124c1c08f130525c6047897092d3023c4b44939811e2a2a47bc08f12710a3e047828e8717023c47b433f811e0cfa048c08f01210186030838b185126ce25e848c934716841ce89a2911711ac01b846e910f11ac237895b16fd21ee47787d090ef12ec33348738a7e1a84633483f8c86295a414c0dd12d916462c88556902318fc4dc47db8a220fc428a471581ba107615b82e687b30c6c1b3408f87b220a40478715110d0f663ed831907b220fc0478887064210723fbc39518ad1f6e1ec883f011e221c1b48173030e21dc26c8a9a831309fc0c447bd856e2732317c71f072d026e04d8626883f06345a3441d8c5e222a20dc1a505f5103e2188b2287b32b7c047c3d910ee023c41f8a1d0fee20a21ecc40f1116023c41f86e507b21f6c3de43d9881e222c047883f14ee20a453688110562107420f86d70632106c50082d310e603744d9408f811e0f644148687192d0f661ec888b081f023c1d6887a87b3023c20f841d089e204464c827704fe) (ReplayFast.packedGroup 6 0x77a286c1d313e50a0e23f86470c961b0456f856483af1a0451d8c3f132603b463d850c817b07e4166810903ae2c9405e8a73115902f6178897b059a042457c80ed15c602f4392828301960b14324864f16e22c0423f85f7072a2fb443641d783ae27c416b80ed132628ec3408c3f017a0fec2618b010bee1c1a5aec30d0ff129fe1c581bb0432074c0f185630f0e14f453f4b25964a21f4434818706da03b41b4877b176e0ca44684b2595c61204242864708a6104c36086bd1862061c19585f706da14543ed8c2295c7218c0c3877b15c5075e4f88b250d820c8441281d710552c96323868d090220aa4c4c32901422eac4c4891a86cb0aac16282c300420aac190868d05fe2d241b2836695f300340b580f302e602440498ae386d20cac1948aab8fb62c445d5872112ce1af42fb876485070adc178828315170c64172436b817a1202141c2f103f21b0436186890d16105c2f885f9151604940b9836b0a2a1f6c050828295170bc44bd803d00ba018c0488351127a1d643c38395188520e61bd88389507032c5f34a77948a1fe251ecc5719960ba2141cc2b050528164d4812493e320c44eec68d15f126d6539889493670adc20e8ae305c926be2748484933b1f6c3b2499b807a33a24b5c26d19c52596539884a92bb1f7457587d0927f23a4450491981fa140e28182e491f328ec40147159082139c0f588110c8e1a3424087151041220e41d8593108920fe155868d06422d24477814105fd1cee00f882e8a6f194417f83030a6e0c7439d82269023139c0f5897f0d7a0c642f582e30cc6338a3c2c6410c861c3463d87028ef70614624470d8c82192432382c50ef612043918bc68d9b21d43ef86cb96c2190432186c906da0da413c8aee8d9305d40c187028c8731bc1c54641855e307231fc82d061a1fea286c4c3099216b451e875e81db0cac5c640bd978e03b405e82c48733104c1cc447394e61f9a1c5c88305850c4e1908b490a1a28ba16bc89515d620d2150c8ef124d090663d875f0d7908e634682ab06420bfa064c2bb08c203fc4d980c882471a545d240558a8233c2013c66d004e335c65887c50ce2206402a80a985e203f422083a100d224b409580d9165e25ac3c24055804e19b466087e2804f19c465881230716009c11c8a650f621f3c3c880a900aa206a054c4f90c0a167c3708cab152a235436b865d04d226d40484055847219c440b812314ca32c43d8838b0f9e02a4013845900aa1a4c36e866914ed08e60138123047207ac15084f905ae03f4178824085af048c0138239054207ac54a8cb10f8e32c43e182d710221f2216bc027054232a409142a58e1a0142150c239004e048c3378cb10f7e0a941508892854b0bc40f586050b3e1b8467188d50cc633ba150c66f111e0a8440888948543048c01386dd0d2619bc11c81eb19621efc152835306261b341cf8cdd0cd2136429c888708b6337c6624239804e0e2c091866f19621eb44ee87dc80ab204440e40278ce2009c02a881514da2072013c47303d60b5c01380fd05e21b22013c47303d60b5c02a8123196218fc32187c90f8626e43e386050b3e305c502857518ba2d742b8865b0cc619044e687af06a60d6415082c30d5208e40dd85c5004e0922320c6d909120baa239c2d700aa0e2c0918cb10f5a1f9c3ef80fd08e61f4c1a482ef18d62ee432c86650576146a239c4730a070c64474447387161f6465887ad0c8218fc321883f0fae127c3f0859308820e4c16183830d52311c2a9870d00d70ecc035805085af19bc1c587dd03d6015444a8cb10f7e048c31f82a506a620ac366839f19c2223a152ccb10cde1b2c3df40558ce201541528a8b10110a9602a8671024629941c587cf05ae206c65887b101522034152881485af1e4434986050b3e1b6c607828d0802340463c8634854b299432184590cd2061c16288f90f4d02a61ce80690b42282456383cb07fa2b9427f89ae80ab048c349838b0cde11cc16b86df069232e4177805518ae0c3c68183751a120a940548a430fb90b5e239850301fa0b5c17881eb0d93277c17386590cca0ae428dc0fd08822e8c1bc42d78246146c281847307161f4c3ef86c90fca181436d8d0101fa1a4c22c8669127e266c4ad839115ee2e8c29f82d70ccd1b261c5812301fa1a4c22c8669133612343eb86c9030e3344443451b88e6140c07e838b024619bc3368cb10c82285415187d30fca1f7c3f0858d107e1f5c24f842b0706107c28d837f127d20fe07e8a1507162594220450388e61a941c581230cde190431f8643108221c444687dd133a224c365831906a620ac447858d0d9a140c43146cd80d2168403c81bb11cd1b2e337838b0fba07ac1788123142a315c4e180f501f21e1c6798a9d0ff111ce6588b271962048c23983530f660c641c587ad0f8219bc3df87bb0c8218fc32186cb0f721f0c2c98503858a0bfc1b3836905860e0c1b2c0b906c911ce658812307161eb415187c703d61f0433787bf0cda190432184590cd21b2c4c287b9199a1f0c162842b0196107c1c185030a360dfc23981d109ba2b1228dc3af076e0e6c63680508a07116466e839312320eba1c5c38b107e048c28d86e50ce232c453287b109f206645558b7b19910e2e41f81230a361b943378cb106922e4c1c582ef0a0603f436689808a0720fc09183491962)))) (q (q (ReplayFast.packedGroup 6 0x23a4194832b05e207e438a80dd01f22c942408485074a193c3238413058a2dc4065812f02e6067c1b685150fb6024c30f89ee8e2b0bc409580cb058a23a41538a8a8367032417880fd077606cc4a683a100d21bc649680d906f103b606482f101da1e5437886cd1082125c38a46f18192211c37883a310820bc42738497080e20ec3ca887b01ba03d407c84810992191c579884890f701a4178894d025624b43b7c0d90f111bc642382f103660e8417880fd00d204b40b181d303660e4c5e8884481db03b406482f10c87190c36686f10edd20462a0896a8de3125c378476f83d60bc40c3887106ca20ac1b4874b856e274a378c4e701920bc432186cd03d620443248647058a120406580dd02c604a2366c1eb05e203f40d989df142a2534673837881db19a4076462f87262702264c0690b460a3402f876e88e7035c3c34421807a04aa076c0c905e21bc423986cd0c8603b2141c5a3099103b61d1806905e203b443e889106ca139c24b8187003e0adc1b48515063210844e182e5078a03d465640ed874a0bc429a857d01da125c4388365030e007c1b482b706320b8c4b481d3012615943178aee81db15f429a82f101da139c3a582828edf25bc4a240ed85e221c40768365030e278c415836907620adc18c82e312d2074c04985630d762aaa3a5c41313111b3606482f101fa11cc034874a82c710740b182e888e71bc406482f10c860e840d986cd08e623a4190801e8de30324378876f114621e44c4888e8edf01a417880fd0e97253407e8459125a146a378c0c905e2190c1d081b30d9a11cc575882e88e70bc40fc82b709ce22ec23946cd85e2218c44888711176161c4f181870c8209c41b2882b06d22b8c15b83190d7625a4172809300c603d453f8aee88e711cc5924643807e0104044808b18ae10741af44078b0e0e54141c407050515b6228847e8993111c1e541b381fa288a064c0c9036510e626a8a86819303243e984390991140e11281b88993208415582c30386211221cc96506d70c343f741d782b61202064c43901921f8c0eb80d901ae1dbc0c382b906d511ce06e850286d72d2c64641d788721f6406484730fba139c1b581d70fcd0dae21c84730fba125c27387d9059a042433481870a2a1444076836906da028426083290e3a11bc393845106d511ce21c80c90fc61f641b287d108e6061c1b48319098510e621c818711d20db40768b61064209e4413811d0e0510e606481870872132424b8b110d9513260c3836906320ce426188710d95130e15b80fd05d6245422c856d18b90ce643e86ca85af10dc2ac40c9819206ce3668842823b190432140c981921f4c19c80cb023a210416b8a8e823b0ce4064811d0366032c54741b381fa15744d980110012032c0d98c6d10950ce606487d3023a157419c83bb1082139c410868d107a1bc4155884b129e30fc4c982c315e6132426185f703860f5a19cc0c90fa6047415b83bd10820b5e17c883d059a042419c40c98192047416b80cb01b21d2c621895c8f0b23bc415474b81fa11645f38bc305c90b5e064811d0aba1d2c16b83bb877619641de474b8192157433483bb178d032608e80c90e960adc48c40c98192035c06c811d03662d7460e87d9131106ce34c8669056e03f422c841d186a2c4c0d98c5c8e9710e43ee87e70fb23152386c9a902590ef607e812b0252029c47b411d823a1f4c1de80cb165221121dec11d0fa60ef441086f1143a212a378c82115fe0aac346883d0aba0b34084866907762104273849716e217dc477864105861e1406a81bd030a1c144b3899c877b04744b282f9023a1f4c41e855d059a042433483bb10820ce624b84e70c82190c3a583bd18f625fc5b883390bee05dc4b38c2a877b125c27386470d121a2c38684810ec2132c0ae43bb81fa0ef2189c3f908e9047608e8313019621ec0658c428627047463c86f106261f643e887e718aa0c843ee80fd08b22a7c246431385ae03f41dd42d785ae1a0451d8b010626315441543bb8b12157448a8393074229346418a3b09820c4c236882f10660eec1dc89d6990720d44fa88a698f3047463c80fd178d31e608e855d0cd20ef45e3c1871692209c4c4882a877b245422c83a1091a11bc23884b3077a141c0b28126823b0adc60e87d90192032c08e80d901ae1dbc0c389890fba11645e38c5d0fce31b62668a3298bb1a643348666978f06cc5e340c9983a1f642ae89890fba03f423982b70d3219a40644989830e139c24b836d01da0da428a87db117a2622064c0c9122a116402183a108de1234333847107120e34259837d0a862bda62ac68109ce125c51d84c9098630c461f80ed0bee246c0c6836d1893028428a4c43830e0da416582c50c920abc58089e304f231bc5774c2b8fb61d8260ecc1d0873061c1b4836d04f229cc4428c8315de070421c8642983b0c343fa818714d2320a5f6c2790e052f9e3328b2f965e27625e8c5350afa15925e3cb4b05d529362f885610ace19140e98a990d7a0c642708a4d05d5265e1ca858705e20b3408481870c820da418c82e903a61594326864b0a7a0b1423f848301aa13a44cb4bb988aa02dc2414ba58392086414282930121058e0b18ced06bd2e8e0f3821895f329143fd4adf86321aec5e582e893e3190416582c301aa192432682ad18621594383c6fb0e66) (q (ReplayFast.packedGroup 6 0x2822037c25100dd10660d984188a1b009c2864429882e10a24c4c2b918e11c4617887108b1719e42c5497585da341a443c669110d03b633980ec82bb19cc0ae496b800a339a28dc4590a35023e61a808e8b0319e462943b38b020eca4b3c00f174925961788cee80c316840304961804e284a141c0670505257633c89f2929700fc612484f804e213a49fc02714c507d626c81f4925b1784634492b85e215e445b8a2b199924660318218920f0abc16245998b32080a45dc6250c4e0fcc219487b84fe060e0c1836c8f272e1c1b488e50f262962408c28501210e2e1b3836904fe09dc1c547358e6a077a3edc0130016326a0bcc179168906a617e81a903c11e4e0aa81d48ed7168c146876b03ce086a3b5c5a3051a2f6c048475f89b61ada3a5c063025d1cbe04c83b48e2b168c49540c381860c1a388cc5712d2018c0cb812e8e1b118407f848c8dff172c35345f784b2158a256c5e515ad115e2f5863687eb1c3c3b643858ea60e1205fc099003a2f7205ec0bf017a207c4508457116a133444488a914ba28cc52c86ad131a1d443c941d58042213c05b83f4809b01340ea4457817e213405e881f144224fa1fac36706d2298c04e824f0dfd0f561b6811d17d90e2e0ba813682bb17c45da414b8392079410e40bf817e02f440a884305520c9c52c884f17ea0d9c1b482c5016e068c1278175013a035455e40bf829625940a580bd101217dc05f41518cd2116c5d040bf829602fc4208497017a2024273815114c625fc36181d30c8e17ac23f83930abe211c2ba85a11076052c05e8809017e210424b82a9107a0b1416185f70042139c531884f0d86068c07480eb04b61bec3bd8718817f02f40a58809055227dc05e814b10121164334815108de135426e8ad702ba21142fb847714b207140df87ef061a2084346838b017e211c1ce853f17e502fe15485350ca2213c36080bf095a1c1422b438b8b42168c4238ae11091057605e814b0cd2116423784c1101211dc15481091076127c162864101aa0b0c2fb8a63109e068c0ae8aa4829702f40a58c4d086905365c08bac8297313438641378e321c0c1ea838a80df145c050871d0e2e1cbc38881370296053406a83f500dd1c3605e880f06ca1b36403830d0fd5190e02e812a8c7f15f44ba41b3882e10543614151836602f440a87df02a2210a30fc0d70edd162e24a858b072a302a2a1c4e7092a2582286ca39109d130e2a184c2836706cc28687d28bef0cc41b588208a1b02f428688088ab3032c472450d94ba2112264c54109870af462e442995a617ec3af878308521c8225ec4970a2110d6539881c836702f40d98c4d0f9d03b62f880ec883317bc5d586be87771b0c360868b0bdd0ece0ec8aae8453093c1298b7705a1014e58e805283eb135466941b3817a313440786ca82a30c9c5f540c9813a312205ec0bd02a20bc442688a1030e03240f5836d04e20da418c8a1513860b8c07a8777054e017466d40c9817a21340a888a1030e0bc40d9806903ea0e8c1b682710192032c06b80d905961ddc0dd894a819301a417887ab025604bc2a580f5033e02bc1e2838d100a03243bb41f580d20bc407e84410776253437841b3915e061c178886f0742127c2208897072a0da418c81f503661964171850d115107d617880cb01ae036416287770c9e28a449e41b3830e161c24f8369072a19044f1899701ba120c228864f0c9611bc16282c30aca130406a81a30dfa1d1a0a8c0bd0fd221340a888a11112061c0d989ed06da2fa4139880506d204743a38703099a0c7c45a830d106d06ce0c3888901fa304c22c886f091a127c4f184e117d209cc1b4811d11f60c6438188b5063e130c41b4163838610dc16182cb0ab2155c15682af00460c4a0a8c0bd109a1fa40a889ed112e02f442688a11112058c1d2818706da0da4586811d17d209cc3a3876b0e06132c274843482a31fa44508889100a03f422c848d097a061c1b68369023a09e413983190e06054418f8507106e1a8c15b830705d608a40fa4163817a213445088af0b12222443783a1093e110444b8395141a061c1b68369023a09cc38184e902b61212076c5630c8a2bca064c1e3174902f606480bd01da1e8436683b303d6210c178816301ea03e420c8173025e03640d987f088332d241b4874b1059058e0b1812c876707ac3d082f100ba018c1d980f501f21fc4048881113850ece5c282e705761fc2076c0bd10ea03241788419113e1a0407683b3117601a444c86a90b9a1fec44e87410b460a5448343b385e203f41dd894d01ae03643f840ed90861e8406482f103f2264c1d980ed01fa03d407c83a3099222742e688988767226c43a886507420ecc220888c883302f444d88430f42032417885f70cd2187c1d18419117517de44d88430f4221d406482f103f219a430f888d07460ecc432841981da03d407c84c9113a2bd431f43ef88321202076c06905e204ac49680cb01b203b43f843b38c820b342c38395080e27c42768643008a0ecc1da83ef004a281c2b085650bee300a321c407072a161c32180dd09062e9c32786bb058a2e241b4464395be1c3230fc2f101fa0eec22c894d01ae146a0d9cba50ff503b64778af9105902f6076896501920bc432180ed019206cc05e8497136902f60fc89b509ce187c03480bd01ba2c9230fc9b509ce) (ReplayFast.packedGroup 6 0xe0c2adc45508a6294462289b281df0b54168815b01dd095e12b802113220bfc35f85b5034a02e439f445d84ae0084198898b1592264435f80b703462b42135ccfb190a08b41928aca845b17d43a88c8512362f4c0c141cd871a0e2465d41b98d362dca090c6af0ebe04840e684d912f219a4237845d08da0e341c486650cea1b7429c85b9045a16ec26c846d02a22b7c1c6837f0cd211bc22e866512f206e2116c579152e22dc563857106f207943f0858d192506e62e287fd0ab615540dd8a690a6a1d8c0dc87fe839b1abc26c812108da0e24334846f0cca19d41c6837f08ba25e43af88b311521ddc0e6858d05ae2f5c3f481bb100a08b43be85c304d6079430c41cd8cd2048426c846f0cca11b43578389185219d20d5c1cd0356338a090c6af0ebe272c09080cb15c515ae26c866912b625dc21d846b175a2c12090c0cb09b219a436e853915be2374491831116c22d744ad897708762eb40cb8121078a0f3402183a30ad6260c3694b618dba2dac0cb8b6096d714c42228b6196c21e3c4c14b618b721b4a491c4d90cd21b7429c8adf0332331c5ae85b912460bcc53482ca9247066426c86dd0a62111449189710da5237636e853911ba0c2c56f8ae78f5e2aae4fe87ec91bb2aac36e853915be0bdc46e8ae6955732a436e853915be032c55582c505521faa56fc6dd09b219a456f85dd16b912b625687ee95cf1b7429c84d90cd21b5436984fd0b722d744ad89770876067404380a715d20f342b583c495570c4446e897d15ce1b524e5c0cb13961b7457149cb89b2116c334888b07d20f74065875f0d5e14e42f3830d139613dc5bd879d08c6036c0c8813a8ebf136435786690dce14e43af85d915562d761f580150016004c1bb837b08d52aae35784d90dce110c29c85e10a4e13dc40246758cd2054455543ef8cea0fba4c4c2b9131127b619889ec8bab1a342ea4b4f8c0a30f2256c5dd09592d0e4738820968309f413a891a8dff1a0c37f4b338d42199a58ecb1d0f652886340866b145e1afc1b389930c3a2882551c46f08da116422e838d15452c16293816516092bfe3e087bb06ca2bfa58ec30d0f5d2bfe3d98a730f5e0c343e44793864e1e4a509c6a90d560fec50983d68a070ac416882fd03a6140a182c305172e2e4a504c5ed14112b2e3a8836706d205d45e94aa981aa033c2e686a918ea06fc37e8854860b13dc6724233860a099411943338b9a2a5212bc33305fa095c35f4a9598ea1aa22f4c3dd07d217a2547c4d908d50e66240847f01d60e62546c6bd0d8609445d54a3783c6259a4cfc59f133d26060c584a1099a2ccc12887510d5a1aac5e7851716220fcc341815f184523b62cf8a2690732d040954421807e10823bac03d00ba20e2319c1e90c65148636c85210da5151625087c489e7251c417442f8a0a12ec1f48544849b1a1c17e815306ce09344684425832e340c05e44198cde0e542c38564840b070c1024115884a10bc20c40e78fd6260408a86710ff2127407387f50d722a3c532850b0dc220040c48cfb0bea1c743ba84f30d521aac2e88a8d169d045622c898106c61fd454a86f50ff6186c0c584a106da23b408a8ab901ba28dc0644a958dc220045328cfb0bea06243fa817f0ea20db457f8b4e9303200c4c087ea951f2a3c3fa87fb163a23b2547c10911721fd43fc87fb01ce062c08a4a65864a2d0a086c369021a213a4c0c98114ca12843fd4a658ff61fd44768b3306320c6c55c87ed01921a7c565498190062604532850b0d722a3c3f588010ff2039c24e818902fe33ec3fa836d06d20c9438e877509e61aa43a88bfe951f186c3fa87eb0ff2039c24e817f022b04541b6836901320c8c19288d0951b114c253848089e7191c34284f3090126063f589db06320c6c4c0869f0fd9295e27c8459091a319c5ba8b6514ae2aa4546852702c20e842248cff1529254e34f8a8f12a52d260f589e50cc615ca5a2c4e101912bfe5ff8c8081870afc0614aa595fe0b12548c1cb15492046548881104352cae06e84e109092ca60f58c10964b068c37b4b1d9666107c55c4ad9838a307a0dcc1e503710a361468295001a00140078762959f2b3c56c85d910012c4e22f84ff091916463228590960b12e42844aff8c9226e24e3c447138d1d7e2ef875e878f0aa4155880680cf019c1e34af98a021b52546c6e115192bae1a982e295c70b14570c2ab143d2b7e26d85e512ad2b4e2c185628a8b1514333461586362072133c5bf04ce1852555c3eb002626a2552c07104912a860ab8b2a953f21c448d4a8f846a1b4a545c5d30d592a1e63f836c94ff26343fe4a6396021a044424a4d900228e6186883293cf279c10e445788ae1af2515c00d000a1eda120cb010e362c1412042d783860b5a514c4e71739288e445846b071232f2510c99314760fec2538b6a942716b4504c53b0ac127ce5ef8c6f019a2a824f8c1d3156127be06488d093db1a3451c898a931306e4115898893bf09dc0bc49d781b2327213cc2790305274e01c83769383032c0a8404d809201324dac0d9002d015e06c80568ecf0b0c1bf87668e7301a402e8c3683530ac456489910d7e096c2da81a90bf61ce43c149b38ba615522e0c1eb05d506de2e081b70a8926a60058015162526764cd83c483530ac434681a91591023e15b808e876719ec1d949978b42))) (q (q (ReplayFast.packedGroup 6 0xc841748319035202a2190c06f064227d43d14321801e01bc3c8878d05e227f45154317807a00fc16280cb024a25fc0cc87a0860b0bbc4fd8a2a83ef0c644ed41a9807a00fc1b48a8311dd022e021803f122901be3c8808b0112020c465803f0082333c3d5800f001a001415b82eb067a1e2420e879b03520bc403741a9807e0104007800d000a0adc175833d0f120c6400780a993b628aa037c6cb0f1900ce037884719b200cc44d832100de211c0cc87a513be22ac37681a9135625cc22480a903ee032c06c88e510320bbc2dd41f781521f8c4ef88ab064200cc44d806f108e066437681a912e6240c236837f05ae228a054c9df11560c84019889b00de211c0cc86ed035226ac22488ad0f4a0bcc14f8375152e0cfc0548830835301bc42384c10ef502a6019889b064201bc4238199004e1e940fc82f306ea0c645008971103206a4457406f914601bc456897703ee21a403788ad060a20c434382ab0642009c43e81430b26206435480a90b96224447381bf0a9a15c20fbc3210066226c03788ad060a20c434381f700d2050c40c86f107461c544dc88aa83ef07dc3f1430580de22b42a48319060a20641a9875c860b15241b1806f062e1e944c885ef115627bc3ff833902e222bc4c1803311360c840cb87a5127211241828abb14be1b3c27b8a7919691526388881910fa27bc52c864118de321c13c83250a9127be451806f115a21f439fc98d0ea2239452c80d5019e1cfc0df84cf11b11c4603788ad10fa0adc0fb87e30c821c443a884cf11461d044c68ad083ef01bc0fb49df915a21f44518aa915491c4603788ad064200cc44d8a3301961c422f7c06f0bde22b24c8c31900de22b4019889b10fa26443708353115609ac40c499180de1d7445647ff8066226c190830500de22b43d2831913061d7651088ae860b065c3ae406f80de20c441f88af0066226c36e87ff1322277c2ee85e5060a32d24efc83f115e1a4c019889b0dba14e24c8c83f115e1a4c019889b0dba1ffc2f0853884af1a34155802711de095c473497792ee1f8a3e2c5f50ea232144c8432191461f1419088f38c9227ea190c321115a1f1443e88f3136703442e585d310460b1416582ad038a23642638a3291e70c8435488ac887b0aac477824511cd0c863ff843d13fa1f12122c32104891dee456894f136620c22a1c06901fa290c4a08d02897b1a4c1a486df0da91176346845c887b0c3441842458d1a095a019c8a3087a211c0c38033115609143e28543098221f41c5841f13c609444ef8137112213a425e446988d204ba2f7c87d04d50916122884701a2128416282ab13dd091639688ad01a20b1415582448a8723cc4518b13115a19a45088b2d1121138e21584e30a86139c26585150ef605dc2f78a8d0c4d2d8624b818713c6107c5db827709d204da596c033115622dc24b88f311462c4c456887d08da0dfc66c8847030e19045eb88bf117a2b640e2895f15f61552589c03311562c162e68ae3899a1ab256fc06905e6088a568cad90ec123ce47989eb106123ce3ff80cb18da23ca4f7c181006622ac43e836d13b602fc162818904ee2cb4154833a848b0c2c4184031848a00c40e749cf85da0a7c3718ab31376340c63e89648a8b0aac18140338066211c21ec7ff061e22b450e8309106100ce019850b06c61ae42a28027017a1f1443e80be806721f4457843d00661f14217c0d10c5900ce21e861b10fa278c0c388e9063209440198831143a0c7c45683d50d261b6c36a84e113dd00ce4f188e904a2061c21e8033085e1f8c08e87470ffe1334479c30d115910be34f8819056e0be418c850b004e259405482f101260214448897d13862ef406e88fb090222b422886690db610bc36a462d858a0ab4165818b0226045c1b4836d02b6026400e8b7e887b125c4488033103212843e280a90fc61ffc43e89e3030e23a413983d5063e20c418681f792ee22b2019c033004e21f43c94033915e00cc474831b106201be18687fe80672e3c4f188e910fa22b40a1818700de125c4488323063226043e288310d3e0aa4166861b0ffe18b44e789f711e61ffc24f8869115a26043e282710c36142c43e89770fc623442d18069012608740fb824900660f34236843d09bd01be26686410ea201ba563c6db12ad247e346891e952f1a1c3408831068622ba4c0c98111d1283617882b903c624644b249df908e09ec3f1827f04ee21f40548819171e04dc45149cf8d3e0c6445584ff0daa1b6c45688ab0632341430484a510fa1e9458980fd01f6206404883250646024c26688a3184e1ab2316c5db0bc632d427f8d050c5a1b520a1c68706360ac40a149cb86620bfa4d9c3090ffd15164e7889b017a15124c8c11d0ec125de451887d19221d0205fc17f01a2276c162836d06560ca415682cb017e045a491cad917bd19d6577836913be0d9a2c7c5cd0b1e15522c5c59b0cde07641ca858b083228c42b384e90c9a14f429d8c8b05aa0974074867491bb06f415682c290470334483477d80d2168410f475f8952194239fc6ad0d561a0c3a888228de301a417880fd08822534378812a88bf009c22f848b136213fc05e471d8b3e30cc4f2446184ea09f438e40f788c203dc2474675941a246c38c84230df601241da45bb80da28042dd812c8c3300a45b145bb81f20a3c1ba45718ca2) (ReplayFast.packedGroup 6 0x1aa24b8c48b0dae003c03745578bd606a21c2c58d0d5219142aa8557190a215401283848e9706543a549698aaa14cc29a879e92b3018c1114951860a16fe03485be928b197c635493984ba17f2201c40307fe0f3249ac06f0da503de1ce80f6926701bc3684931862e05ea12fc25f0ff522863ff8af9012107d633481f51445227e34a80410742170a359c06302590d1635983748157211c3f140a385e6078c4e18873068a211c4b78891014602ac5204711912204b212fc25f10860c3c44f46f18de2003c220425f913e097c3fd87df061a20b41558ca2883703444e8425f913e106c12f87110ff502c630185a301611c4618682950bc2186c1b18669105a228435c8b190d262b1c63181f509ba297c30186350b46003c2268c390e221b4c22088da917314d40138903026e0c741d8836691430d8c01380bd0e2327f43e0425f913e0d8c20d87fb0bc2097c4508711004e02f457f8875017d1c46013825f017a0c5c4c287111171097e30d8b190d26097a45cc61b004e24c40fa86950b3a22e405e8b1904bd24c63348027158e02f445c8bad0b3a0732388c45b09aa19a445c888b02a212641ce80c1020601543f8441b913e22743fd887b061a20b415588ef11ce008406789030e22240c010887b06ce0da413b814108362af2481c31f02ea0da2388c31d157d0d76151857510320a34388425f80de0c5c058c6d30da218d405881711032097c418835c91db1c7403188469197211c1ba48ab869222aa464c2ef156522de3ff86d4915f296440a48ad81ba213a1b8c2f306e2241443e47958be2160c1ca8bcb0b0117562f880270ba91df6178878a8ccf0bc40f5877c83ab03e404840e381c60752133c2670f2a2a422a1c29d14810afe22c8666857b0af415f8016800b00142a148ab800a273a212c0050849073600281cc914700144e94811800a204244dc00513511dae002876a8ef700143bd4891800a340a308c0050c2107c600281f08b7f00142df487d800a24d2439c00512b121a60028a4a81cb00140724573800a15ca143c005050d0dde002837686fb00141be43e5800a0f9242ec00512890f9e00283e687b700141ed4847800a2802056c005015920c600289cc903300144c147ff800a25c23f1c00512d11eae0028938851f0014147433f800a0cfa048c00501211ea65f380fd05de00a23d2c66909b22eb2223c00505421edc1b183db07ca0f9c35c866b017a0dee334837a8543111c15087d4888f111c3a780d30f011e8e06d846c888f0014260837708da042406d40d3931a208c4c386ab0d5a0b0c0698685037e31da150c3630cd20a821bdc50b03ea2d72150c0d1054200143c480d1021215741bd837d0e9e02fc3bb8c9911ca1e62033c5a3088e019a2c0c3950b0e17c42c080dd156a05723d0c31703d605522aec00506ee0dec5238669151d09862ae8260836f15740db42678aba099a019cb4f00651e7e47680328c6718cc01941ab835600ca3bec77d00651c7638e80328f37267c01947958aba2ba23c9cb4900651e4659480328f1f217401945c18b8200ca3c6cadb00651e2e4f280328297052c01944c9899200ca091c12300651dee68480328ebb33dc0194715986600ca388cd0b0065184e60380328c2333d4019460d942a00ca0f8c1f10065182e53880328c0f3294019460599ba00ca300ccb90065015602a80328bdf265c01945bf92ea00ca2ddcce30065018603080328b4f268c01945a590e600ca2d0ca350065167e55380328b3b2ce40194577982e00ca151c2a3006501e603c80328aeb303c0194573935a00ca2b7cb6f006515265af80328a832adc019453f94c200ca290ca25006512de51380328933254401941ed83da00ca0f4c1e9006507960f2803283df07bc019439d873a00ca210c60700650fae30880328747182c01943a18c0200ca19cc60d00650c862a0803283d707ac01943178b3e00ca182c5a100650b1e2ae85a6846b167401941a98aee00ca0bdc575006505562b98032811715bc01940898aba184a041c55d116d01be3028032808314fc019403f8aba0e8a01ec55d0b49003e2ae83a0801b2324019400582aa022c0208671055201bc01e879b001e001401f800d058a1e4c06580d10eee1e2c34f812702e60da418c85210106001404483df00ea01040aa82a9058a03443c5803d007e032c093817306da09c416181bb0b7e16e4124878e811301bc045804105520554002800d001e0b1406586710f361e4c3bb80d10f1600f401f812702e60da418c817b0112283c166836308420bd40fc869f07d6135c23786650f460c1c290873f046a0c343d4417b80820b340aa836305520b1406580d10f16108417a81f90f3619a43d4873f0f4505563ca8041055201bc16280cb007a00fc06889310f15038e0aa836881170014006800f124e0104154806f007a003c002803f001a27f43c582c50196049c0b9819914161e22044c089001a022a069c0d3058d022e09e84b7126501be0078005001a1fc40378a2b01161e7c0688499008102a6071817b022501be02082a9058a00f401f80cb024e1084044808306e6067a021c559142101060378791001e001400680a9055601043bb8349060a315a020c06f0d1a02a41558791001e0c1401f804105d20c6402189fb0f16110418b879e8153003c00680050f1201bc3c88041007e)) (q (ReplayFast.packedGroup 6 0x26e22a1c6790c5d047e179811e8a730bcc2bf45318cf23022297c35312a514b6179874a8a5706542a145298cee247a002c2ef000910960438424817b1ba405e450b8a161bba0cfc50b033d137e28584de8a4f142c37945258a161bd2226c50b0899112e285844a84c7142c13145078a16141a282c50b0a09097e297825e8a4714a412f451f8a5a097a28ec52b04bd1466293825e89fb14c412f4197832e097a0cdc19b04bd06460c8825e8327064c12f44f589ea097a269c4d304bd1346268825e8333066412f44fb8a46097a27cc52504bd1126224825e89ef147c12f4445888a097a221c44304bd13ae28c825e89b713ec12f44d98a3a097a26bc4fd04bd12de27b825e887f13e412f443b887e097a20ac4d704bd104e26d825e877710ec12f437b8dc2097a121c6ed04bd083626c825e83f71b9c12f41b38dba097a090c6e504bd040e375825e809321e402487d913ea209c18687f480c316540e18060817b1b6c37380bc80c31adc2e2820c80ab0054009800b0e9d0126024825f10ca00dc430830500aa203c421883d102a1eec0348061104e0c6c1ec8271127e29ac4734061806e2184024825f108620f440a87bb10ca02f43fa84eb00c2125c438839d0bde117c0e64061830e2c4202ac865006e218418281eb00aa16fc1768c510eba1eea02ac04904be20f402a882710ca00dc430830511ce20540dd87bb00d201e202ac049017a20f412f886506a60adc3be88150f750126432803710c20c1420a8413004e01240818843107a1f7c580880f0cfe191c34681eb08fe209c43882b7073a03fc2d3856f13620154020874f00c2226a081c865006e2184182810310860482081c7bb093a21c433484d9073a116448b89151116040c06080550e9d0486024803710c2142c0a584d913ae19a4484874f107a1ae443283cf00fa01ec20a802702422c2c1dd87df0632203c0aac2f11385052e32e86950d2e07d2090c3050f1a01a42b585390b720dec22d84c90622090c0a540ff873a0552024c0370242218201bc0370b2e06f412f841308222d443fa88790b9a2214186882711de239c0658553122e0ebc24d8870806f06f412f80490fb20e944328881062e00dc444806f0dc2235407f839f096e05ec32d81e90aea024207fc6e114ad00de44081bd04be0e9401b84a309361eec43880ff0dda06645be8a4910e903fe0138a63107a116443281bd04be19a426c89171212222c065884f088d00de02487d9037a097c43284150826009c53181fb107a1f7c4078b010366191c346831908fe209c43882b70f7a170407f87a5122e00dc06d41fb804e07ea0dec0270a1606f435c80bd03f707ec53141bd90f2222424f8415082e10442c981bd11022edc2878623098217142e688850cd2255c0c38b0e837b222424f80490fb206f4432806f082a104c013864f05560aa423f8827101e21c40f58791089e122466741bd893e2232024c3a5082610442cd874d0f7622641da83af009206f20fdcb010d1a20b20dec02706fe0f3c20a84130ada222444e825f03f611fc32784550586070c0de8754913b009c20a8413113a21c423f864f111b1054208850f111a2c42450c4150822233244ec415082222744668884913b19a45d684c116a515b620a8411004e298c2b6825f1602143c5888649111915b6334841508261e9426c88710ada11aa44cc0270822104c3a687bb0b360e94432849f0936097c438845903f62224531866909b2245c484888b01961d3c427c4c911de209a0fdc02710e2116427c848d01ba03f440782a9109e0b5418c8899110207ec58b489989f21b844b8474d8b361d323aac755070d22360a382c490cb219429a887890eb009c5314865804e21e42be850290870c3c3fa482d8616209a40ac4a116291fee14a87f48fbf0c9c0d9475d93fa209a3a6c4a316a918be24d8c088a07104c20b856089d717743ae418b8a2e14440508be4817b009c05e825f03161ed4426883d085f208c2508027192e27f40688181058a045c16588e50c920ab400e842f1606139c4bf8c0d18f61d32217caa109d5062e12f850303161284588842e8a07009c05e8aff0f95099e56883d684bf097c44c82670ff61f7a247c3310a050ea64a389b707522b72062c0c1018a0bac317848e8ff721d4353c1c30e8116462e685910d4d1fc62e681c315291f0614982850121047e44881e7023e25022bfc8ed00190f8e29a8585141215fc2b0876104b61cd217ec69d1141099e44c8267105a097c43a82ab0d0e1aa416285d30b96035406788e70ea22ab2133c7fb04ce0c244214103873a040a170c2b105a20bf40e9822504dd099e013836312ea1f0405e825f10ca22741f182f90ff61a9443a86f504d6205415b82f106a625f45228aeb069e260c0f580f912ca30f43f882e104cd038e154802714b20b1407182d290cb25d43e0889910ca0bc44c2881490cb009c1b189750f8202f43fd829507c622bc4bb8865130a205415b835315d627543be81d312ba22324c2c25f03f221d439f48af804e0d8c4ba87c1017a0f8c3fd81bb0392072c3f888af130703d44be49778b462fba1f1c82d11320aac416825f0ea21a1c35586a907f621d44c68761058a0b0c0678ad886670aec1f140d38b1a173419986a9038a06fc32285551046034c1fb847492eb097c43a889912e7034416286491366) (ReplayFast.packedGroup 6 0x32c18d8579055219c403489e704e20af44568126857b05cc1b640f388fe224c6668c93010615e4452880105520d8c16685a114321f1c03488e50586032c06781bb15b20af417a801701e61f0410e81d303d202440498961127e03ac191844685eb15e400389d7071a100c01d83cd10a601c422584d109f22cdc17a822f1586041c0b68306857b196433282bd071a15642384689849e1d0223fc5790106324c66681e508b2126406e847f01fe074c4b0447f808211fc4a541e58642079407f455f81ba258223fc4b5073a293c59b42f5825a049c17a842901061682214c0d713690e6622184fc86d70834484428b864e2882000ca73010200041988327109620d4184880282f70a2c448408180020cc4193873b06160daa026c069025d000651484e7092e19c4460897f0d86263c07580e90c8e1a2c34485eb05a211fc0e9825b0726157c0bd84290af2143c46c850301020e6439087090e6e0fdc1db804d00a200040f048d989ce19c424b897f0d161b0c34488c101d6263c168825b0c8e11fc2af842914dd2356121819906e9234619380e2919f1304625820c919b09dc5e448b992c60b52457c2ed03d63142450c805061220da293c0bd0a4d22764fe830b106d226e352873e91331aa432486450d061a1416285550d5a033c1fb870308e91cfe45a873f111b1bbc3b8c5d30b9617343a88641006d1cfe45a8a95037e1dc443783850e7e22ca3b8c5930d52192432286830d0a0b142aa80cf0e051cfe0e187e9116a1cfc3e580d1058a192445487710d511cfe40282950b4601a439f881f05e2088c0dd86ef11511cfe0fc873f11512226034886e8b5f16bc2d6887083171aac341818a90d3211c5298868910b168c22183cc8aef0c5c0f5857690f321e40554025804a008c16548818cd2083435b4273971e2fa4223827306460d9a43cc2b905761dda0aec5f1174e0574591856690ef2b640bc8b47088d21d63698449106121c62c38b9890cb180c5b284d71029218618d80e28ee715f43b94855896e24ca427c9590121210e0c984db04bd04d624d84e7080d04ce09981350e9920f618f8b8c907310fc245482d80de184a25ac39d0969209e3358a2e902b1eac31c480f8326066c048480b89ea14623fdc32702191fd622183ca8fbf112412f43d987b20da404e824c8fb3126c1ca895d0f8b074c5d482188c5f168c31747bd887e1b523ddc02715b21534157865101760b12269c3fb0f75104e269841300fd1eee2d683d680cb03f41778199025a1ea4032884713a91d2e22c839d091608d43a546e188b21b823d2c37b04e21eac1b384d716d9099e5088909107100de01b82668d4f00dc3534795806e1f121f1c03707c5038e01b80e28e7f00dc39f40d3806e034a3c8c03712e50e1601b83848ee700dc45c4771806e26ca05fc037017d19d601b867489c700dc271426b806e09aa3b2c03716c118b601b862c8b1700dc2c5455b806e156a230c03708c11d8601b8afa8ebb00dc5a04571806e15c23aac03714251be601b86f8849b00dc126422d806e08b23a7c03715951d3601b88d8871700dc1c5404d806e01320bcc03702f104de01b81368e8300dc46843d5806e0f52390c03717551b2e01b86ca8e3700dc4af4537806e14da1b2c03706c91b2601b86c88e3300dc4674717806e316a389c037188d1c0e01b8c448ddf00dc3a046ed806e2ae2375c03714a1038601b80e08dd300dc389432f806e0cba373c03715dd1b9601b891a87af00dc1eb4655806e1c6a303c0370ec917be01b87208b8300dc38c4081806e0202281c0370e2d12e601b8760888f00dc381442f806e202a208c03710a90f4e01b8a06867700dc19d43d1806e24021e7c43b09f906f632f80aa80ff2b5c00980150016111a03ec037085d01ee25c887680ab00dc3b987710e3e1c6c1cb8a08809311140cd825e806f00dc024888514da00dc0de803700aa21c424b841080ab015403d86ed11021954330847108d6198c32d88650dca01041ce8499046a17bc52780c1113501ee02a866110ca0c84020839d093217044a5405590f201ec02a888080f70f4c03d807f00fa0f3c1e880370822125c54f849f0a0621822e0c4b50399140e43282350b3e17040378888882f165416b41bd837a2182208c049110a228401bc0370dce22241bd86ee80ab0124442841708221baa01bc04910f20154281803710ca1bb443088810886181c3ec87fb0a7e1ba2303c03710c2110c4328503009222140e185c11112181c2e28a948e97110c27a839d0b3a07341e146f5833204a22f7c4b3097211aa2e0c04914c5140e1e983d1079e01fc03e807b0cd619bc2f7888880ab21e402a857d0a6a19b4281405580921bbc37985c1046a110c28c825f09a2015451f859d074202b443886d70cde1ba20a6c45902991bce21d84150a311bbe44086ed87a60f441e7807f00fa01ec3768b510b1a2d32376c049110a0f4c1e883cf00fe01f403d85cd16991bae2e6858d0c451ba653188888dcf012443a46e588b200dc43288610dc30e7424540af8a3a02bc28c46dd887e2d92339c1f50296176435b462f888618f22f7c43f153d170601b88608b7f19ac35e459b87960f241fe800a8aff10fc3684575833213f22b7c67708b90e162e68384880f19cc203456d8ce61e521ccc67d07310bfe34382fe81cf07e4073456b8d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x374055808902ce05543c38017039e1dda0aac52d0196019c01881c902aa0c6419e81ad032a20120d6c0670376250c41941958cda17c41314167908e112c4e183da815700c4002803f078a0bc446b8199088a0eec42380ab09f6270c17183e707ca19645ae40e585e2082a044c2f106920ba44e182e301f20f9c1f283db0cb20fbc5ae86df09bd01de17888d70b460014033820904260dfc45180e5077e0e240d681c906e201dc1a489c280ef0bc446b80050062019c0dd8077032a22440de8847128209bc2f5808907d2059c4a388a9111e20bc3468b7080ef00c403381bb05e2013406580770a56211c055850b0616250c279437180620bc40cc895508d213f429180770242142429583e9108e0244044826e86df00fc01c803513ae0d9429683c507fe112a164c031068a0dbc16483710eee22ac01e43ef869222ac17885bd06ea14140cc43718062019c0e4803d11562012164c36f068a00c400784410592019c1b8878703921fe21b8c6b9068a00c4007844100ce082410982f109360dc40cc895507de0f94284840b0b02005a205c19911aa090c3ef884687df0664033821300620bc40e4803d11aa090c4238449081613f21b8c03105e204d21b7c2c900ce0bc401a83650062019c01e88ab0396201401880670396003c22082f1026a1fe21b2c199025d0d1607a80d702f50b26033820905e20ccc1648759067307243f942c980ce09160e587f284172504388417b85e22504448812482bb019c178820700c6211c174411f81ae0b22033c11f02ba0bc4096817b023e019c17880630416232a0f8c069025905760bd81e700ce05720bdc06705e207c443e836f1209057607c82df13760242076c4e701d9047e0bd811e81570bc41ba895510f9019e018815d0156079c4488365007e09140f1806706720d1444b436585e203f43598868868b0bc45ab849101ea0b2219cc0670156079c122889103c6057419c834501ea0d9406c875886cb02ac0f3824502ba22440338339068a0bc407c887d012203d40f1897706ca048436f8057085206ac582878086cb03643bb434585e22d5c444812c8673019c01880ab03ce091444881e303a6057417882db01ba2d5c01480d70eed0b6e24d83950b0e19b45b34067806219b405581e7048a074c17882db0672037407c811b10fa088c2bc8067072a126c5b340678156079c19c80f90122091407a82db03c6074c01880d908ee00fc1bb83e707ca0f6c3ac8067166e30843c043398156079c122889103c60bc4096802900d20ce406b8758867302ac0f382f105b600c412281e3093604d4121856d08510b6e05581e7048a22440f1815d05e20b6c096802900c621a423942db8156079c12281e301ea03f4164c0d90f0d091644882f10a5a075409440ab82ba0bc41b8821900c602aa0e7c49709ce0fba0d7c95d026a22a20c7c4b30a090576178815d031e086408f82dd025906ae06c87d4831f057415c82bb05e221f40c780f9024a0a4406c876282bb0574105887282bb0aec15c805d00c6211c034875900620bc408f815d1192235443c81350de21e1a0aec2f100c6211c08f837505760ae402e82b7124e005c0ae877702421b7c50e87d482bb0aec03482b900ba1d64018858500c6211c007866505e205743c380fd05d2124c0e984e101d905762c28027072a126c0ae403185e207ac3bd80310432018c2b988470cb21994306811b0e7100c63bd82f10062018c10a87150ae500c60f582f100621df44de8319069206bc0e48321035617ac45782c8835f07ac1788031137a1df41a482e701ea06bc043877b0a72073c01a82448593009c40282638d7e1a343f64245832a0bc409741cf87ce0df430b85ba806306bc0ca82f10cca00c407e8125006a2cba018c2b90576198c0d78195010e1dec29c81eb05e216ec018834905b6185c092803507cd00c633181eb0b760aec15c81af032a021c3bd853912a20bc44dd8031148204bc01a83e707b6185c1318120835f1dec45781eb05e215cc42386630cb2199415d82b90c1a228c07c80fd012216ec3198339048a06bc45182a70592073c0e58315068a21420e7c78107ca0f6c0e78777075a0c3c59f42c98376032c16441af8ef614e40d74245823211c20f8c2f10432047c03188ca835f009c17881eb115e1dec41981f1048a1df42b982e706320d2403180f51166086434686bf0bd616ec0d7837d006a14b2122c77b03d60bc415d82b9002e017410c81cb100107c60f582f1137a03f40f88a7a82a311b41fe839081e72a8419d4079900201e44588a3900f222c4079820d004e0aac47388ef019605445608acf1102091458d40f380f222c44008a39114a23a44f1825104e203cc40d8079116219a44fe8365120627d447387c711661d043f281bb05e224ac50680930142259433282bb002e146c4d0805d112621ac10c87d903d51a2e22c883880f301e43e3879111490fe61fc83f3075d13e60cb80838322024203cc079114a333417a407981e6206c400808300f2229417ac2f50ddd020e3f286a7114901e62bc808300d20bc403c88d70396072400b447f832e0242201c44501210f365678880857b04740718323064a1b241ea40f38552229407982bd11620b0c17ac1bf038a1dc444c42bd90c22932079cc93199a11fc44980f310660c6c15e8c010f8d0af647381bb11de) (q (ReplayFast.packedGroup 6 0xdd2053c88b194e11ba01cc0391875028e02085c2805f168c0174083871a2f6402b4077852a25da038c39f0351019e2e986e4806319943f1402f80d21fd2014c2fb0c920c02006c00d00620c64474802e801b00c400680fd05e200a45f389bd03ce07ac02c88f7012207c40b8800f14f901660318197025900a6006803101fa0bc4014896b032e0b6447b4031801a03f4378860c805f003417880fd129a0014017876f001a035c017c2f101fa2534002802f0f120aec1de402f81fa0bc4321400d801a0ae40f180770ff1003601882f1001a0aec4b2806311ad00363fc805900620bc403888a306ee003410c8a9d0f8220c4482400d911e1fe40188071001a224c0f5857b0a6a01641bf802f061a2fe444a402f83d620ac447800510821dcc13f81830ee50036018800510820bc414a800d12ee00ba02cc05900ce224c18b85a30105019e3fc803105e2019c0f5833300ee198c15c86330f0e2a74418809101f2183203bc03105e20ccc038896518822a7451b878680cf019c30d8059007a01a43cb803105e20f142228965054e0b1416180cb0376152c05a40678c36016401e80051082223c20f83a50ee60e14415830d1129016601886b9000a210417880a700ee2594042806301461fe451b805900cd028e018896500c60bc4051407785e20aec15c878700ee029c1cf8031000a21041788831005e1e4a053c03101da029c4b240ed80d20bc407680a383d6028c11040ed80d200fc1e440e5807e07aa053c6590cca0aec15c89a10f0d019e033878681470a4c3fc408380620014017884080ef01643fc4031800a210444b883f10560bc401880f501ae05ac09580a700ed00c644b8027107e20ac178803101f2020c3c3811f00ba04bc212834f0121020e41f8a77105500c61788031127a0c641b48173025a04a403180cb11de020c41540318f0e047c321402f8de21ae40338031002e0bc407282ab005e20ac051897c81cb1ae403380710062005c33682f1058a032c16181bb01ca278c24f818711d2049413883190cfe191410c81d30ac617ac36c86d309c22edc47d80ec81cb01c4178854b01c9049635c8067006204c44b282c501960b0c0dd807105e2278c50d8271112a1fe410c822300760b740488125150a02f401e4131858a032c16181bb026220ac0498773111d04c603886b905e20b3417c82b712fa0d4c34f896501f2024c07289e3093e061c4748a1b04e2094444a8223067619a40af8bb70a2204c403c84c10da618ac563402f80e219b417882a70c921934155885b12ca20ac1a98aeb1386074c3c385630d3e0d4c17885eb0db230f401781870d920dec2f98078805f13841b682710262065c26c812f005e215a098c49f14362edc076c895017a01e2072c0b500e3017403180710f0d02d6178812f032e024401d87f8814707e416680dd0156028c178801901aa1e1c15c81e315d61e12055c66d072a126c241864f08aa0b1406a80b4814719b416681f90de2225c1ca849b0c82028c3bb80ab01ba120c05a864f01aa0b12055c2f11299028e24d8641072a19b417882cd03f2006402e80ab016a037409280cb058a193415680a2816b19b45b38ba70906096c05a40ab893619041ca866d059a07e40b9836d06d20c6412880ab01ba2d9c24180b58e0e193c60240ab8cda109417882e9147a074c0d78190814721c420c808984b61c1a041c97b06a20242033c03105e20aec07a806712ca035c03b883711de239c07a82bb016a001417882cd03f203543788929112e01ec0e981a305d21c1c0b4824b06bd01ee20c895d0a7a1bda03bc2bb12f602441a882e480cf018c06b80f505760bc403b82e4806319b40188005107603d415d82f101ae019c437896505ca018c03bc3191409019e15d80d701ea24a4098800510760bc435c8239104a05ac212813912f6024201dc285174500c6033886f00ee00c401d407780ba018c3ac80718572259201dc03b05e201c40f381e30eb2036403b854b012101de01e80590fe501c601d82f1007a087a033c005107600ec43580170cda0bc435c86f110c6019c3ac805d01b22bd4412812f084a023c0e981e701da020a033c00510762bd44128a450fe500ee018803b0eb2001441d866d0fe60a545228a0d104a10f4437403b8062001441d8867002e19b401d886f00ce0bd443640678fe60c3421e882480770bc402e87f3052a08640f3866d002e019c37881d30a6a158c0fc80d90256036443185eb0fe6006429a80dd01f20b7416f809100e200ec1bf838f17ae155436281bf0b8a09240db807709c2120422a807b08a610bc005850510da1a6c1bd888080f7129403d8669085e21b203bc6d9089e1a6c4df406780ba0bc403386f110c5019e24b80d90a9611fc0974031867209143ac402b80ba2eba00bc5870afa219a002c00500ce005c10a80a2802f019c002821105e20574031884701fa03d406e820701120244015806900621e1c1f387590b0e0e5424d8ba70bd609bc11e8c51046d0016002806700620bc4378801700ee00d40e5817b01ba03e443e822103a61fe416d87f281130d1c4824077802e0d1401886f1126e224417880e512aa037443e896f04421d643c381d305b5005e01886f1007e0d1449b889105e2017c4aa885d10fa25ba002c03100ce0bc41098209059200142d1803f06de235c03b83c501ca) (ReplayFast.packedGroup 6 0x164c3408993131a15342b8415787f20f5a093c21308d9010e3fe859300860bd44014043804a010c3f54033874a126c251849f0ff21ebc22c80330446049c4018669175a053444383fd0d3213f40cc8310824f088c019849b0ff2116425187af093e0e9401287eb0ce2055c402868104262b04237897908da19643fe89ed0a1a1fb418c83270fde066428e84fd09c213d426d83fd0d7a2b341c885eb000e00240168b91025e049c11882f3091207cc3e68a69075206a2111c49f044500ce24f803304470834401815704462012019c49b0ff200943f580331006010e33480428067126c3fc8459093e00943f58157100a1a043fe850d064e1fbc12180328447127c260820d11f1084e01285590fd5055e24d87f909461ebc24f83a5004a1fac21f890b001e084440082130242055a109c43f04260fac1d184f90a3a105410ac4d11599084e22c843f091a3404368869b159a10545bc81190a39084621f837b16ca01bc3798d011599082e0df87fc841315bc47342078d061a1425c41b7856a32820b4c625036e188a02ac05509e1055e13587ee813f19c42c4890e806726e440040258066027c012833d0fda0c6412b8804813f027c401815702d107d6251841a82af0094002830b15cd027e0ab8801004a0d8c0fa892f004a0bb4352809f016a0d3c18a409f813e0092102c2430c5d07d63e686a70ff9049622c812482af00cc402815710060eb43fe41b781421c620abc033100a055c0b4ca69004a239c18587ec82af009400287af05da1ff406382b71555031e3c589f105c500ce019880102ae05a40638693036e317a063c025000a1ebc0638aaa83e317343fe41bd872a1fe2063c02506920bb44e180050f5e25f418588030e5a04843de80c70a5d05a60198801004a1f340de87ed061605a20dbc8030ad61ff20b4c8030fe21ff20abc1690d3e1fb40de81690d3e055c3f64169806600940b481f10fda0c2c40181b7013f001404f41b7804a07c43f6830b100600cc40083ed036d07c60ab81bd94d2239a0abc157004905a6400841502d21ff20dbc7cd036b1d4408e85f5097105a60b4880302f7173437784110c822b620b4c025024219a4030830b0f9a1fb40abc00513fa1eba019c157004a06d456680330ff9027e39687ae80670fb404f8803004a1b8c30d817b0c0200cc32d87ed0f361f3421b8168836b1b8c34d870a82f714d404f88030c360fb40bd869f036905ee01280270a6a027c40186e3069230644a485eb02f61cb43d786a7000a1f320bdc6e3126a1ef4407841502f506d60b487ec82f70e643fc88710fe505a634382ab004e0b1435485cb0ca202ec473894f095200da0abc0250dc60d24013869d0daa24d460c894909fe140417e85eb0ff20a3c0ab87fd0afa14d443887f3138e29a40d841578bd2027e01286e30c360d2435c80270d2612f415189490bd6180c3fe857d0a6a025c63184ff0a0217143fc8aed10e21f3454987f305da05ea04bc669159e2b3426e86b6804b1ff404f87ef059a070c2ca89f502d22cc410281ff05ae2c341618b21004a055c04b885b04b21b9c19d4169813e16540e181b1013e20043f7859503860b5c54982c305960dfc01283810b8a216c06587790d4e1b2c40185d7100a19a456381d10b5605a2062c1d3155e07aa04fc0c50ffa027c3d787ef059a06d4068817f0c82276c16282cb0226045c550836d055a0714581809901c106d6489825113b506be1bd853e824709741298366818b1ff404f87af094212743fc84590246031427a848d036e029a091c4a1041a06d2062c1af013e1ebc24e87f908b2128c3f987fd06220adc3f78027059a06f440080d30b1a200c3348c5d0246130c4458aa30a661d8c0628319071506f625187f3093a1fe4250874b037a0dfc0f2c5350afa128c24e8027128e07140df8823039f1bec3ab8733072e06b62b081ad0ac906f624e87f908b211ac0dbc669036b1e4440141af813e1ebc24e87f908b2128c3f984a10ffa1f3401382cd159a07d40e684150776200c236846b01a6032c2d388010afa14d42d182c50786208c0d882ad0726071437d85610aca1ccc0d6c25b03bd0656617832b065208b20c1c8230e0e0ab4602409f8ffa1f341788311056e1fbc0c187f300d2027c0f583050efa21fc110409f8f9a060c3f98069001a11dc17887ef059a15f401f8195100a06b40d785a310022ac42f881b1037606fc10c827106da0d9c632809f06521cd437341b185862f5c54982ad055e009418941af843e0f240dd8766835b01a417888d7001a11dc01f81d303c62ac43b188010b46017a0cac7cd001a11dc01f81830fe601a41788311056e260c1a989651386020c3b14183804e1f34006849b0b260bc418882b7059a0654326864f055a0abc1c186fd035a07ac0c1841d011e310457581bb01ba018c30888051526120440084ed0ec106b64ae808910e1065601387cd001a126c16682c5058600840dd81bf030614d44ae839510e22ee404441838f9a0bc418882b70fde07ac3be808f0632018c647821882f706ec3b5416f863a04da0b4c4dd1599059e18281e482bb0dec3de415586f624d2092c39d09320494485413980822cca098c46d06fe251a092c16f0a0d047e26a869708b6221a076c6b50d2a182c1d185410da205c411981b50a4206c43028487031e083205ac243101e))) (q (q (ReplayFast.packedGroup 6 0x1a344e54081887e1ef402487fe80cf06043d3404f896a0492019c41508d500be407851d09fa135c201402d8c3624bc2d18634804b00bc3f7802d004a1fac154867111ca032c06887af058606ec53482f300d2152c095887d01ba22e2016c0250fd60aa43f9802d023e27ec3d7402d81ce201401688030066013c40089a5005e1fbc371867f0d0e084c49a404f805a200c11c84c103e21ab2019c02d10061fcc01980e7100a00943f5802f0fde239406580ed00ce0484085811f0f5e0204027410b8fe603b401787ef01ce20140338121085600b440180250fd600cc2c385f509821aac35687a70a1e191434285d102b2231432a81850b81019e0168803004a1fac3f980330b0e03b42fa82a90586239401080e7100a00bc3f7823909821aac4a786ad0cfe1a143f685cd0ba2181c25c83430e1e1d4c1c38151021207440da87bd037a01aa027c6710b0e239406682a9058600840338a030216013c59282d481db00943f587f311ca057401787ef01ce201440086e3004a1fac15487f305862394010802d100603b420a84d1159a033c2d586dd0c061fe434d802f0fde1b8c01287eb0b0e082c36886d3145a138418c87310a86299c0e3864b0ab503b6260802f0fde039c40288010dc600943f582a90fe600cc2c382c311ca00840168803129e1aac35687ed0d061a141a180d1019e1ebc01b81a307da1fe426f845909fe25c2016c7f30066039c40280250fd60aa401787ef0ce21b7c34981750586239406880d5019e1ebc01684c109aa083426e8acd0b5603b400781d11002180c0d187f9122a238436941a3837600bc3f780250fd619c42c5807b072a1f340d18a31125e0bcc37b874d08461f620e8c0250fd600bc21587a70a1e06140bb84e10daa1b4418c85eb127e299c31381dd0e3103b626a84dd159a19a401787ef0dbe03b20bac5930ff9039e01287eb05520b0c47280e710060aa42b787ed005e0c2c3f740e781ce1ff20aec11f01a21eba073c0250fd60aa433880978d02264c2e585d3058628ec3dd854d0ebe12e2033c5cd0b1a2f8a017c097100600943f5875114fe00bc40283270d02269c51d8a2106d230c4267809d02ea1b92017c0250fd6025c40180e7005e1ff41358801045a1fb434f81d10fe6019c4748211087e003c485406784d60c64192832302ba13344f18c4b00cd074604b8803004a1fac0738a7f0ea200bc1358801074a074426681870a2e1ab41b683f301421be20e8c44303a1039e01780250fd61ff404b880304d6200401987f301ce26043d78a73100a0bd42bc857d0b2a0e7407b806f0f9a017c3c6876281cf00cc3f9802f004a1fac04b880304d6200422181d1100a0c9c0738a3a83a30dec21f823d0de6085428c402f8ff208b43f680250fd600bc329865d0d421a7c3518805159a000420a81d114461fca017c2450fe600943f587fd012e200c1358801005e13340738319064e20141bd8935031715f417a40e7804a1fac04b880304d620042668443098219c41b481730732148c1bd84e1145e2012017c7f9048a1fcc04b8803004a1fac3fe826b031600bc1b38369013a05d4033824f127d019e0338740805f00943f587fd012e200c135880106320c9c1928323100a019c1bd87cd126a039c01f802f0f5d062e0c3849715c623a41b685d30646062a122c09710061ff42c982f4847b0dec36e423983a21fca11bc5b30b6108ce46281dd0646322a118c32505a5014e0298598812f025c11880bd100108c601282310fd5025e01287eb012e08c63fe80b1871621ec67d8325026d025e01287eb012e2b3c4e088e4812f00943f58097100a0c9c11687ed0d3223a44404097900208b43f686690d3200943f586b904622b1c4408c630982061c04b80b10fe600cc4f180e304a20c941ea8c4b0e8102c611687ed0d320d8c01287eb14b202c45344231804a1fac11687ed0cd20aa440086990b8a2cd456786b500c2074422d87cd0fe60d742be8535177627e2116c2f906c60c42033c2790d5a26343a8806684270d0c3f6420f8ca212a435541d1823e05463d7802514321faa093c65909610146215862304a60ed460a81fd00a21c2428180eb135d047e0e88801005a200c10987fd137219142c7808186fe11b2021c15109f900b63fe866903a220042cb83a500860e7c01287eb01022014349811f0fde1b7c4ab85c511ca032c236837f0aaa14d4016411f8102201433481d100861fe40848033023e14d4107837f024d083e4008597045a2a6c2aa411f83a220042cb8081100a1a4c33483a500860e7c3fc81090066049c1bf822d023e255c4ad842b0bce0fa4107422d900200943f5859719f606cc21588c3083e0edc2238a5d14b20714152420f8d26171435886230bd61b4436981710a0907ce2aa8b690a6a17fa040c1d110020e94021839f0ff200943f58081138a047c08187ef064e009407187ea823f084c560846d110200b64438661023e19a4012846712b62b341c885b9005a06a40458267041e16a20e8c1f30c360e94021839f0ff200943f580bd0ffa164c52e87cd11ca032c0e8880501022b0408f83cc83a319a430d89570b8a2b3c0e8837f12d1088e067842e83e700943f5867100861fe440187fd055200cc2c982c303e620140df88e50042032c52e87cd074a0e7c084897908da0dfc3cf8395019e322403541f3837e) (ReplayFast.packedGroup 6 0x6f20c5c4a1017a22d40848995093a225c3a5818b1151026e4118923013508c6235888b07220f7421d86f3172a13f204dc71318e6081a036c0eb0461001e003806d0135093602187e4841721343e580050fd104962be85350aaa1ab435483f7040d00560e181bf038a14d42be8027055e216c37d87450efe1ccc00a836706d20ec404e8c1a802b24e409285628017005400540138c0609f40d4863908921a6c30d86d304160c6440c836706d20f1c04e824d01c6201a005c01300160a843db422d880a10242354025845a0092059c0b3004900ae0158024807700ec012407780ee009213ec7a5004909d6416802484bb1f04012425b8b420092124c5a50049091e3098024847f28dc012423b93120092115c8110049088e496802484072a740124201850e00920f6ca450049076611d8024839f0a2401241cb848e00920e4c23f004906de1158024836b0924012407380e600920d4c5db0049056e0e4802482070a540124043804a010c03c83091091010e02188330352056a073c4590a19010e021881b1066051c00289fd0f8d010e4198147036a032c06887c705e61bd406e80430242262c4594043828e06d406580d10f8e0664179804d06ca017402188b10a5a20cc18a829106ea1ffc459894f028a039a021c199041a040c02141b590660ac416241a983be051a0adca1d1161051e03c884881ff11645d6890911160dda02fc25b04ba24fa027c05f009e207440b84cd0dde1bfc51986ad0ea206fc0e28222809f017c0278497093e205c07f88e70d9903fe013857d0a6a06fc0e28025061a0f1c16280cf039d017e40b81c3009e162424f81b0809f125c4098459093e203425087b1073a126407b80fb025a1f3c02f87990546051c08d899b03da03fc0d483c107d6013c236405f9342275c02f86690982205c11a881d0386164440d414789421ec424b8813093e203409687cf028e15e40b18816828f12843d884971026127c406812d0f9e0e741e4837f082e205a096c0f7073a01a4182816700be217208fc967004903a60e58024813f202400687d280a70ce40298477036d026e09680c1025d014e04f81470b120764029820304f603a40ad4053828e0c6c19c810903b21624338811f0ace026c31383ab00a60fd445d411f813e051c13d81fd004a06d408f884a836b009404f88e70369056e0128895061e210204fc14706360ce408481d90b1219c41c3809f0ace23fc326815b040209f4230872704ea0e5407780b7053109d61c381d90b1219c447f815b0136159c19c8109063609f413a85ef0eda027c29d835d0c46174419d435d8c4210cc1f88bbe84fb026c31286270ba20eac21983f500a5026e13e809a85330eac31381fd11bd080619c858903b204240a383870ce223fc0ad809f0c9a080c230872706e216240ec8147040603a613a838711fe056c13e8447040203a463741c18f5600920a3c35d028e0ce40dbc10903b219c404f853d05520b0c47281c1036d051e0128389028e19c42c481d917620ecc4334147863607644b08a67013e0ecc0ad8645028e21141218298828f0aa416283230d56051c1ea429986360ce44228299061222a447a882e8533110c42282970532134420a8a5f19f10e261d988a486bb0d741d988a686df13e41e7435d86ba01e41b7802486bb0764338838917ee0e34564835d0b122ec441d830b10490e361c683b310890e3618d833903f6083414b438985a60c6c0fd88e311010e1e2c488c686e303bc05b88e486df22c418788488637027c32283b30636286c453431b8b12231c1d981df108a0c6c1afc1f1105d0d76420830b10550d460da80248673286419c4345882a2cfa122c20d0cd21164122422d89460c3c420884d045a20ea19dc7510eb906de0db8b8a86730ecc3e1422f845e00920aec5350be219dc5e088c502ba0e5c3ad871f0e921d84311862508620a02196cac90d7e074c2ab431f89ce1a345794255964e095458e42b58e2e09dc223425584aa1f2c3498313030e0db41b4831904a20c7c012832d0f8e1b6c2f086d318c60ad43018ac4865b09fc09b87c2865309543da431383be0c4a18ec5dd00490c4e3da83130f8e009418687c30f6621ec1c5816f920605ba189c3010f960c4612a8b2686030b4c0fd86931101082e105802485fb0ac418d83d885f70e5416b42f98bc6009214dc29b00490bd61bd843f12650b7e11a859e85bb17642ef807e85b71a0461883291441095612a87c9132622343e142d98bca009212ac83f163900a6196893f04aa00a216bc66d0c7d0b5644082d38bc20092164c81500490ad633484dd158d00ce67c81cd00650a5e221857481670a5c1b980b2854b0054005801306f10126090869d096e0122151c32106f90a4e33d8bfa850b19b41f041d789d2075a133c44306f61462131c64b0a85092e22c8a88848b110c4058672847319a41068459014e2452116c669041a2eb421f81b312160ee428c421585320092105c60310ea082a109c309004908462668b9a8417176c43241f1861a0092024c049116d077e187802483a311644f641c7852200920dec9fd0e7506d6184830f1069068e2298651095e14c20bac8810d2a1a5c03f88e282b3056428b415d89ca2e7a0acc4a70a29054612e85f6824b09640ef411f91ce0c34410410b8d1a123a076c32103de152403840e78556)) (q (ReplayFast.packedGroup 6 0xdec00a806f04ea004c13e863908762bda04bc43f01250206343882e8093157c095402f842620ba012c6610d1a0cb200cc2a9041223ba004c4a10012009426887db10ce006404b8092803300bc4368a550011004633881d0801304240048a1913c1002600c80090022042401283910f450066017886d004a0204433804908da0e4400c80d10ea2029204bc02f10da042448684a1047a034c43540498212219c486802f10da009406580970e1a242c3ac800f003201243ed84a5014b1bbc51981bf10462634267874c809300bc4368867070a21ac2bb8048812f032c08480270ca61964486802f10da009422c84a109c210fc27a80930fb61a0436088ef0632209411780c302020c1a040c109121a00940a6402f804a042448684a1041a19a40a640258212243422c84a1082a009441d80af091a00bc43686691422222c23580c107fa157428c81b30126242c00784c9010100be084890d094200bc345800f004a20ec22c80af091a219c20a80a701a6194c17a886a805f009441d8109121a1164057848d0942219c20a80930d0226e4435843b0a4605840ce80a505f210341c787fb13fa2034412890b0e1a00bc1bc40258212128448680250126077c43684150d0219ac43389b910d610ec121884309fa0a3c407819b01a21aa447280970b8a20341538175027b0bb443440af89420424486843f012619ac27080af10da27740f88824815f1284084890d087e024c340866b09b6138443380d30ff621ac0e082f9087602bc0e187d708ae070c18b86a90aa60792057c2f90d0219ac35e85eb0c6e15e40d8402f82120f740088009057206dc06d813d005e07dc183408195e22092017c7b909422b045bc84c109a200bc3ed40498d4e1f5a017c6a114e9009625184a10242009421f802f0d16003c024808109a210543ed4081824202bc28e87ff101e0fac36b40498d360e8c2bf402f8942009421f812101020124329865d0d36122c0178415054900be28c83bb16b9009625086b906c612740178025112900be0fa8109093a084c415890d09421a1c01784b704ce2162017c49d09420484084890d03ea00bc1a58213105606e40e689eb08d907d624e821310561284260820d129e225202ac657093a128c2508055012607ec0fa843f001e122a0fdc49d0946034c44740558b0619b43408a9913262bcc51d85d1094e057c02a41f58942194c040843f0cae122c1ce848d01ba23cc1c9866d0b0628244dc86a90d5621142e884c703b312e40bf80d117be0b14088801d10b50206090808082eb18f431c82c70841052e0ef807f80fe07ec1ee82d302e901fe180809303f6077c16e814b00fe0764118831102e609c4081836d107607d43e9423183b201fc0e784f883b30c0404981df05ba07ec10683cf02e901fe0fd83010126077c16e820d11021a640ba843b00fe18e4210836f037a0c4208cc1d90c6901fe03f85d903f6077c1ef817480ff0464180809303be07ec03f85df0297052c440411983f6003c0ef830101260a2403f84130bbe19a4440865d0462284448a83cf0232029a118c669060207ec118428983f60f7c2ec8174848b08343348b5c847727f43e84239872a2d9a0d7c28f11a906b62688af6833f110c0d7411390aa024a07bc0690b4616741ce80f708be166a072c5330a6a1e82049c093061e1fa2049c8a90e7e03940498b1b03f2093447182d4812722a404981df01622132072c289116a024c072884d03e223ac41b40e585122722049c093052103860f881bc8127024c3e580e109420912049c8a9061e1fa4072881f000a213407082f1143e23a44f1825100d223bc48180cb026e01342a58093033d03960ef8113061e213407281ad04990396070830f0fd2207c07287cb05e2278c474827104170c6438e41ad915221bc070884d061e1fa440f81f1037a1d9411c4113915203841878113109a149c334820b035a093211cc00d0f95082e0f8841f0ee620da0d6c8a911c621bc24f82d303e21adc41b88cf0ee5044e187881f06c60c2c4ff820a81c30a4418787e9103e03843e581ad106e23bc47380cb03760bc4002820d0cd20dac0ea897903ce00ec11d877481c3038408941ad83e20a42089c29115c20b0a070c8a9061e0394126858d038a06fc0848291004e208c38286fb0eb61ccc07084a3093a265444b839704720e7429a81ac81c322a40e281bf10461bec391830f01ca093414880d1113a21340bf818913b60db40898aa104a2038407840ab81ba02aa0eac4f9025e04a403181d4862b12543fb430f91520a2445a830d83e20c264fa801e85ef017c312824f04a224fa150c179150d0a66215849f076d059e3358afc81ef0c14034816701ee217214bc43b05910a56081862e834f090c14b418b834e1c6c37b40e581ca0a5442640e582fe039465780e503160916068889d0c5a2132072c0e510de062c30d8295109a0db41228368852b034447788a0848b03440b1c25113a2045c550804b0e8103960138109074a110c454816301ca11dc3a5857d0a6a208c0d881bb038606fc0e287e90df6040c3ab8733072e15842b281ad0bd6074c166863b0436090c17b4163874a15e42d181630fd10396454844301a2062c472881f0596045c0dd81c3008a1fa408183cb01ca08720c5c4a10212265424e889703160914148c8b50513226c45442878426) (ReplayFast.packedGroup 6 0x2c3e485950afa1f9c02b80f786320c9c40e82b70ef9015e2ca87e70afa0d8c2c6814700161f242c9886d01ee2254034866b06d20d9c138809d0f1e2074154806d00ad034e09481f101a504a641f835e81a720fc00f405781a61d02003c14b000a20740cc824305e60a7c1ba81ef00fe015c003834102da20d409482b113ed015e0cc824305e60a7c1ba805702e205b448840578296229c002881d0ce2066412182f3053e0dd40f7807f00ae13ac2248091025e0cfc13688350c6a0ac434683170a6a003c32884510915015e0d7828f0332090c0f7825f0c72025c1368213036d001e0cc8243051e0dd40a58107000e015c40e410783de097c31c84b303660442003c2cd033211241158619000e041a115c28f03de090c0cc8375089202441328269087600d403a8a5b036908a60f7863509f618da011c0230fa5083e0a7819c84130a9404b848a83df134447e822283c7025c0d141cb812e242a0aac12f0892072c295412f82c20554048405d8b46110c1218920806b017410c8035025d04fe00a81a2823f0c5c0f5821a80cb04240808cf880af090c0cc8139108e0d1c224825f096606cc3d483bd08ca06641218139108e0d1c19e844900ae04fc12f81b300ca29ec4ec89bd10be003c0f78378823704e40cf408b8cb6042408082a5011501ae1cd806a815b0bc406c861f185a078c05682e6823321240a5884a815b03e408d823e8133078c034811f043203e44aa80ad05d10186037893080ab116404b848c8047082442280230d4e212a011c849017a19a401188450386018434c8b42804719a442480bd0296009c26084dd09aa10e459e8b3b0b5601541d08041108a16540e18119046a20ec46e82c3054e0abc15f8bd710820e9c381401b8046006c04c420984120c3442242098f2a212a102c45b095907f6087819c83f7093c31341f78bda188a0f4c1bb045609740f4884e83eb056c0f2c0e90f11076614d809083ab13ac0e8c1a9059106e62f582fb00dd059622183990b4614640b28013051a285c0e640518cfa01420dbc6b906c106ce35c850881271b6404941a38da2024a0cfc6d5012506763698092832b1b5c049418989ae024a090c121012505fe1d1809282f3183c049417586aa024a0b1c357012505861a6809282ab0d2c049414f86b2024a0a6c35b012505261a1809282730d24049412b8c12024a092c603012501be037809282471b1c04941118d9e024a087c35301250436371809282171b6c04941098d3a024a080c69b012503ce34f809281e319dc08540db8936101a069c337045102fe33c81a280fb002c03e40a98cf208e2052c66f0b5d028e33c88708137128405440998b2e0a62036c67d00d9020e17881d480b7016c04140958d021afa01bc6a1006d01fe14f820480f319a41b540558bb2227a019c043192500262518008803b24ec0494013896e024a005c10901a201540098093017e1fec25184a1093a0024070888f0016229c00e861b032a00cc05284bb0dc1007607088a702fe0252009c05502fe034408480e1114e1cb4009836d13b6034c12882cb022e058c55081fd003a02641e8405582fe0db402a849d094205fc068810906c6026c03c807f0026024c36587fb058a0da415682af04a20cac3a08099059604440e28b02813712840bf80d102120384009809b012501560bf80d113b6094408b8aa1013204da005c17f01a2223c02a800b10ce128c1b6816313b5002e4478055114a19a4453872d02fe04240058093017e1fec04ac36d012605fc1b4832b014627f41288741012a026406888230222053c0a480f1098e1caa02ac669114e1cb450c881701a6128c02a800881a728640bf80d106da062405f89db058a09dc15580f280ab19a4453810900aa004c2d3809301461f82052c079014a116c268846f1116036c0bf8463013613d444740a580f20334019c17f13fa026c453888f102e20bc22c82b7032a04e40194013894612740048013114e223c00580a501a5002e21f823d06f6099c37984d10015029622c843f091a037403c87510b9217440ec40138026225422c868b014a0e4c2be810d1162040416b88230362048c30e8ad902f20db2086c43f047a0dec13386f309a22cfa080c5350afa004c01388b11332070c0df81c505ae159441181230e0e299443b40d391e61aa2066c0e104a9030e0d980928183047413940af81aa033c3a640a78a7a2b4a052c39d107100ae08183170055028e16d8b5b13e605e4373836881372d1c33a882315b20b2a01bc22f014500561bd80928027009c04d8013094600241b180370b9a051c00a85cb0ba6208c49182cb058606c44c3877f040e12e4087857d014a129c1b686bd04e2067c0494037813600dc03c88f3137100de01b8013093a1aa433f86810d0e024c17a815510560c641a9810d1025029609185fa806f1aa432482c5019a248c09240158c36070c009849d0946002401385d30b9615342a98823002a1f743a58923006e079410382a9041d00560138551104615342e585d30b8a004c25180090886186c0df81c50386127408185a3052a18dc1bd85eb01261a0416d87fb0d7e28ec35e832b0e0e129c2b18240802727ec5f086490d52261c156898d1046070c0e282c1124610bc25284a70026024c16d882705421b9a009c6490d52070c2e283631372051c154898d0d72)))) (q (q (ReplayFast.packedGroup 6 0x229410a88d50632095a029c81701aa229c00b80530552084c4178331129e23940a282fe80a72344422401780a6034400b804081bf0bb406c81c70051036609c812105da00140c9880f03ce25041718a810576046c04b81048153043c6274017802e0344029808180161f0c178806911ae020404c803b0f020364041408182b603a43c0401781a2014c00b8041908a001407b401780a6034406a88a700161f0c006802710ce126c06f80ab0c361d441788041002e0e5405480810ea902ae06a88a710ce002c3e1800d05e20b340fc88a5199a32143a783190f1602ac17240df81aa229c15386590cca0adc0408bfc81a3205c06f884500a6071c47288450242014c06580d10f860bcc49283750a5a04ba06fc0d5114e037c1358b5881bf002c3e1805301be041c14a806903de0594442410781aa229c02981f901be186c17e882f01e6219c08b819f033a138404b85eb00de223c13180a281bf0354453826b1149014e06a88a70fc21e54452814100a604e410a80f705de2352029c1410fc20354453881701be1e5445280530886048410a863903de06a417c81070a31037e40b8a190f86205c3f080d5114e05041b1892502421e5447288a50196014c10a81290982134453c8229129e33e416380de82831f84422813d02820354453879516b2229400587c3008209e408e8055007e050c41782ab0d0e054c58484468287110c079810f03fa067c09581250312004c0e6899c80ab03f402a414181aa229c3ca88a510ce32fc08e84110ea2010400781cb111e126c052839502ad010606a88a700de010209ec8450fc20af440b40a9856e043c04e82e301ba074c054413b8cbe0404130878a81830a7c18b80c08253048427e851d079e2b04224801319f204bc02b40c182420302010c0211149045e18c80e281ab077c422800b0f86045c0c38129017a229458f87e103e220bc1558861102e003424b88e70c820db4162827f04ee035441e88bd117e1bdc0c586e5034a1a3c2a285b7028a145a094c6a503be21140268129114a045c59a80db0d5e19a435b84dd19f204940c3808a825307c441782ab03be211408b81870d4a0134357800b0f862c7c3f08861102e003424b88e70c820b141b680d504fe09dc474883d117a22fc37b831903161b940d2819f0d1e16dc5d941178d4a077c422804d0d5e002c3e180c3041a01e444081f1063a0b6467c845b002612fc089c51d032204ea083c01319f103de3e189fd005d036e34b8c608193041c27e40538bd6014c03740c180de18ec2008449008d027608782e480cb053c17140218c362e3c010836706d20274032402191a2186c06082fd105e03cc47280cb063203dc0c6836d0142032408980930bd6239452c80210016009c26680cf0d56145c37b8645093e125c0ed856901b60e5a089c0a109c20842064c0a100de024c27080c90a26127c24b84c110ce223c4bc82de81ef1bb44f14065990e24fc34483668083010440b828b0286005441780f304920674089816302ea03da020c00b0f86010441f8a21105e0c6415b877d0d961f82020c00b0f860054020867f00ca1aac21d82f9098218e40e7836e8083005402081a30226083c0c480f783b233e2020c041074216ac30d8249035220bc2e1894f0556234c343822507f60c0c25583d681bf092441740db8eae1d6c159872901dd022e5a5819c808f01bc097808b008d034e3378671001a2072063c0c700161f22063c57d0cda14d40a883a5001e127c02687e70632031c4ae839503a60b5c2f580d3103a0c94167848308aa296456c844713c610b439740d385e22a041748b2b0125031e44a87e7001a2074192890b09c2061c053c49f06da2edc06487408137005404b81cb032a0e4c2f582d700dd019e268834480af04940ce404b8c2a20d2023c06f021a0672014c13902420dd200dc86d0856127c00d80c71096107c0c389e311d2145413b815f0095006e02b881d0036212c20f8233171e012a00dc81d10da07e402b8363008e084c41a88e705520b1400d8641004e026c0bb8185028200a409b84470dee1c9429e81db00cd026e215849f00ae056445f88a7037e2b643a6876103ed019e20c80ee809704dc4534047804e127c033818101a2325c04d84cb098a011c08b80df07a6012c46286e90e321b940ed80a70b5a2472063c00505da1f244fe8c97105220d202bc58d114d0026453804d001206c4425805705560d4202bc84b038e06ec16280cb00ae03443e4405790da07e44258adf000a0bcc0348977060a20741b288b100020572004c04d1096002402b82ab055220d4457881c80af015c4fd87c880af009c026884b000a015a004c027009a212c0048057903a0aa447282c308ba0d42004c8a70a6a0e0c1d281f9009a212c16680050f92002402b8895037a00143e482ed067a0adc09e896d069e031c14e80dd1162325c05a40578a6a257405185f90305013606988a700161f2441f883500ae234440e86cb0fce00341788477009a03dc29a803f011e036c35d80a2811f0bc443681b100d206ec46b803b03da06ac3ea854b00b60242026c00b0f92015c468881d0d961f9c178800d0cd620fc41a836906ce05cc04e816b011e14d41d8812910da06c402681bb013206aa094c9c501b613bc3a0408f86ce09c41b182f103d6023c031878f0716051a02bc83f106a) (q (ReplayFast.packedGroup 6 0x7e4154801d10da04b444a849706da01b447588e9106a0c6419180f3026e2d14049401d830e0b344f180e304a20c64025832501e6007405340558f92186c2c6852501622074006847700aa107c3b9803f00b2023c41a4055801a125c20f82f101a607ac0548835055623bc41e88e7037606fc02a80bb017202dc29b84810cfe13840d1819f04da053412e811280b310ac4668395092a061c1c58059083e2ef428a40598556009c20f82c505862ee402ac83d15b20ad2014c0550fa6003c01486af00b20934169810b01b619a435b84dd030e2bdc092808a80b301543e98029001e061c00b836906da09fc0b780d080af1adc21c8125033a068c0a6818e80ab00a4029c30d002d00de0bf8036805300a405787e6805300a401140338cc211640384029801e005c0e18595086e06c424f838311e20b2c5eb885b01960dfc0c389e311d21da43a34023802e02ac425400f8046003a00ac0170b1a00ca007c0150242014c007813905da0364014829f10fa06240ca813b0235003e02b8055002a014c0078121038e084c1ba819900b1015e00a8053001e015409781490632207402b8059837a1f2202bc8ad00b1015600a8053001e0bcc009c2870f91003e029801501be015c029801502420254021829f001e02d446a8375011a04ac0ca84f7002501061168b828027048414f8639032a004c0e88040801f014c04a804300ae00541b9800e80830be45628a1915c9003e00a80170426007c343800f0136005414f812105e601040ca80550c5e110c0f7851e80830054060866d002e0a7c179801f09c20104095805d037a1efc3d887b905c20e544ae82cf090901060c48015002e01040484055802e06f43df81b90f71010622480130312030401f829f024213f414181ef00820b2431e8217016601cc66281b90fb5003e17980c1024201540f7807f001e072c4864095802a005c109809c80af015c00a812f033604843ef80150292014c021809d002d015e00a812f0242014c0888013012e058409c81490632005c04a809d0086112402b829b03a230046624095802a052400b8095008602762b5801e812b058443e812f0242112431c829b03a20554562405d82560172040c8e71069014e02980150102084c11d40578892004c088829b03a22b9202ac4fd0a3a110c04b890c80a7015400a808102421f3c3d6813905de06640294055802e015452e87e680ab0054090801701aa1eb40bd8199049a085402a808900ae065428e81250359015e00a81210112004c57b810100ad022620a83ce80ab0664090816100aa04ba040c01500cf005c030c213061101562248117012e0322029c0290402062407c89450235005600a8023819a1abc061888105b20c740f88106802b04240058015015e1f2200ac1090046014c00b81f9015e2074178800d00aa01840218103002a0204033886d073e0084072801f01ee06ec0df81c5023e23bc20c80a3019e0222030c2f1071621ec18c89c302de20d41a782b7013a020c07a81aa80a704240118017014a02c40218015010201840e58053001e01ba030c86d0162010c1548671059a22541cf81b914b206fc0e282c5019e1c143c18095106a012c4f481d300c214d40ee80a30bfa03ec56a4095802a03cc08e817502c602442248094823b00540ce40a5814a005a083c2450026041c3ce4117832e1f7a040c10308860204317411392320242084c0af1096030c357888103e212b4009879d020e06f43da4107841a01e4089406583ce0192082c66f0ce2027a07ec06f048d008e00b80230fa602bc3f386af0186052c126838b0632220418e82d9033e004c57b40d183e21f42057c017015702ac37781bf038a1d444c6874d015e241a052c8e5015629640678ad90ea2263425c402380460294068801681f716d42fe40d18d4e002c01740a5802e008c05280d1028e052c0e180d5103a015444a80f700cf00540a58125025606e427c886d00ce0e6207bc0150042239c00f40d594ba005a068c27b071604740ff836d04b21b22055c4cf15150296353801680a7014c04b81e30cba04242468223041203ec14b4095859202060f7822300261462011c023002d014e080812503c50106092818903a9008e011884b01861abc0e1820d0cd2220410287428047070c011804117c21ed2020c1c317aa1e544248041038604c2020c01509a2105456b8101024a078c52e8809008204fc0ce84f9031213ac0e080c8808305e4107402f86261f22010c0f303f9005e017804103f203544538017099a009c422800b030e1f0c010800d15c6125c355851706da23a432380a10c4209440eb87408043211400b80d5114e205c01080d504d6229a020c041005f03544538017143a00ba020c0d5114e005c3f08845163e01041d28053111e002c3e184cd027a03f448884e10d5a0474355821107e6081a029c187099a2b8c24b8be917e21aac28b868307e61be2020c0d5114e005c0c384cd10ce127c50d8bf111ba28cc28b8683084602ba00bc0170426014c0688017000a06f43e14017802e014c06880811089005e02980d1008203444338053002e0354453802700161f0c00682f11476133c26389930156186c08184d307ae0254052820a8157014c00b80d1107e20bc15b80aa81a3005c3f086cb108a03dc06a88a7002e1f84365884500a60bbc109882f0f2a) (ReplayFast.packedGroup 5 0xbcc0378317080207a40428046806f0c1456f40298fce1f2417981bf038a06ec002881d0552071c0138023003621b412688e50196033c37d87230052074c03d80ee80530bcc0e3821900c604bc1ba8891025609bc0e48639089a0ff453c846c804701a410c81d311ca032c0244021803a002c1098080803b077c005c02903f2003c00b800b0d5e0074010804305a6042c0c3866903e21adc00f84c106d20db4475890304a21d040508517092e0334006804e80430074005800f002e061c1b6836904fe07c40b7801e803b002c014800f002e00740218b0705a603f4013857d006e1ed42508023101206f464b82b7021e008406e85eb018a0baa011c00f0052002c00e8022806f010c1698b070d5e07e40118809013e11dc334805680472c1c02182d3125e1abc166866903e21adc26e8439024a00b431c844d11b6067200ec00b01c2002c014800f002e1ed400e8477004600fc01c8809015a0bc40f88821055600ec41d80690a96235c01b8091047e016c3c4403b90120bc400b8535092e07e4082861b074a10ac05f8315072a10645e28381007a074c02283e3043e0ccc0d081e4807314d424b81f9020a163415488c503e220844738641038a06fc56c87450076155401c8475084e132c314840f050100e629a80bf014617b4381402388ee1ed40fc81050cd2163435781f11042000c40480ad05e207ac0158333107610ac01185bb0bd605fc3138623087209c42e286b702461df4616803910a1008e0f5866306420df40328c4104060242001c2ab092e163452c8641038a06fc56c80030efe1cdc01d82f7004607844b082d101d60cbc0b4818503e622fc23a403b8b8e173c2a687610dd63162011c42b05ee18a431181e100a217fc4b0847b046d00763da8029001607e433480170b1a003c420809f08b20aa400e8535118a0a4c0ed803b1042239c47281c50196033c508847115b210e41bf873d0b56155411385cf0ec204cc011403b83e2002a00ec7b5108211640fc809f0cd204b441d849f003a208447388e50c8207140df80cb0e0a28b4238875b0e120dfc035401d8cd2096c00e843901fd00de032803b01d230b2015c2f103d60ccc0fa866680471a442a2401d863a00da005c0230016008c01481f9001e005c05787c900aa010c00e881d05e20034015857d009621b40d881bb00ed012e29a80c701460da41b38253031a05f43a0402b801a11dc178806f01da07ac01583330fa9007602181030f9200742be853500861f2406981f90552296447280e3037607140df80cf0646031c37e870110da1dfc39380690b4608740e9896101de15942b1847b046e17f200ec06f030e))) (q (q (ReplayFast.packedGroup 4 0x2b44e2808308de2b040f58087011a00c44408bcd00650046001801702ce0aac346883b0cd6202401083310022262c294839f10820cd423c8025093613b423e86510a8e04542a783ae805319a4256845b0081009e00380170c3633340bd80088037001c00180170036008e1d6804c8037006c011884b01c200ba011c017000e1634004402180061a3400b85d504962f0440683951025002600181df0011007634089b9002d006e003801382f6005a003c0af049a052c001804d02321f9c10a8243002606641798007011214741ba84fd034e05c4224809104d2099401a8075072211b406b87d502b6086c31881b48027052c0094015802a00140ef881c802b000c00b884b1076202404f82d3017a01a42d182f109ce00b43c782210bd615f40e982850b7d003e03e87c8801701f419440038006002c00780170426287400f40038016005c030800b050e002c00e87e7038e005c0138363001e1f24002881d055200840dd81c5037e00a408688b1002a006c01b886d0856190437d87230e66008c077800306a1008e0f0805f03f5006e00e800f1162002c002881d05e6071c011801a805306fc0e281bb0fce1f24002881d05520bcc0e3802706c6084c41a8029006e21b42c9849f11ca033c37d87570e4600e44588003085603bc1cd87c48073) (ReplayFast.packedGroup 3 0x212c0f8800f104100060ef8000801f00640014001800e000c21a8003000e000400b8213003e1a3419880e7000e287444a400b800e000c00581df0006001c539800e801b000c026884a8013077c3f34007815e001c0048003009a014c425400980ce001e0018017000e002400680230fa5003600480070006077c00e87e68013001c0018017001a006c1d6800300120134425820d00f2275c3c4815b03e2208400882f1013100463c4880911ca175406582a3024e03c2004c0170b1a004c004400d800e006c013801702f6000c30d8ccd009a212c334820d03e220840088003009a212c106802903e219a441d8017001a)) (q (ReplayFast.packedGroup 2 0x41668005001a002435281f1061220843e9809f05e204d418f8849125e0052006c005001600041668007000619ac00b800903e20c2441087d3013e1a340f5802b08ee125c273883b073e220c2df85eb1262138c42440098006001c539800c800b002c0008005002e084c18480af001100060008809015e) (ReplayFast.packedGroup 0 0x1000e000c539804c8003002c0038003002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292856 : (runProg 6 (evenMask 217) (s2292856,get4 s2292856 0) p2292856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  intro h3 h14 h22 h26 h28 h33 h58 h60 h64 h94 h106 h108 h114 h123 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292856 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4013 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1934 101),Z2833⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4124,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1203 u22 22),(R Z2193 u171 171),(R u57 Z3106 57)⟩,⟨Z538,(R (R Z1471 u30 30) u157 157),Z2424,Z3323⟩,⟨(R u14 Z771 14),Z1724,Z2651,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4050,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1021,Z2011,Z2875⟩,⟨⟨(R u7 Z344 7),Z4152,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1227,(R u60 Z2242 60),(R u121 Z3149 121)⟩,⟨Z583,Z1557,Z2471,Z3390⟩,⟨Z811,Z1814,Z2683,Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4071,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u94 Z1116 94),Z2053,(R u57 Z2920 57)⟩,⟨(R u65 Z415 65),(R u26 Z1296 26),Z2329,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u14 Z653 14),Z1582,(R u121 Z2529 121),Z3545⟩,⟨(R u26 Z878 26),Z1860,(R u101 Z2745 101),Z3953⟩⟩,⟨⟨⟨Z183,Z4103,Z183,Z183⟩,(R u71 Z1165 71),(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨Z497,Z1388,Z2382,Z3298⟩,⟨(R u71 Z736 71),Z1605,(R Z2615 u179 179),Z3665⟩,⟨(R Z940 u3 3),(R u101 Z1895 101),Z2794,(R Z3993 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4035,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1000,(R u101 Z1939 101),Z2841⟩,⟨⟨(R u71 Z327 71),Z4130,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1212,Z2214,(R u57 Z3116 57)⟩,⟨Z546,(R u94 Z1528 94),Z2434,Z3351⟩,⟨Z775,(R u106 Z1749 106),(R u60 Z2656 60),Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4055,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1051,Z2026,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u71 Z366 71),(R Z4157 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 (R u26 Z1239 26) 57),(R u37 Z2281 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z595 u108 108),Z1562,(R Z2483 u108 108),Z3430⟩,⟨(R u1 Z823 1),Z1822,(R (R Z2699 u114 114) u124 124),Z3936⟩⟩,⟨⟨⟨Z157,Z4075,Z157,Z157⟩,Z1125,Z2057,(R u57 Z2925 57)⟩,⟨Z436,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2343,Z3247⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1586,Z2545,Z3551⟩,⟨Z891,(R Z1868 u108 108),Z2755,Z3958⟩⟩,⟨⟨⟨Z187,Z4109,Z187,Z187⟩,(R u71 Z1172 71),(R u106 Z2161 106),(R u121 (R u106 Z2978 106) 121)⟩,⟨Z509,(R Z1392 u123 123),Z2389,Z3305⟩,⟨(R u71 Z745 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2620 u179 179),Z3690⟩,⟨Z950,(R u101 Z1901 101),(R Z2804 u114 114),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4040,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1008,(R u37 (R u7 Z1962 7) 37),Z2850⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4142,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1219,(R (R Z2221 u108 108) u123 123),(R u57 Z3124 57)⟩,⟨(R (R Z567 u28 28) u140 140),(R u94 (R (R Z1547 u78 78) u90 90) 94),(R (R Z2458 u64 64) u176 176),Z3372⟩,⟨Z791,(R Z1761 u114 114),Z2660,Z3906⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4060,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1064,Z2031,Z2897⟩,⟨⟨(R u71 Z370 71),Z4163,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1248 57),(R u37 Z2291 37),(R u94 Z3199 94)⟩,⟨Z599,Z1566,(R Z2487 u108 108),Z3488⟩,⟨(R u65 Z849 65),(R Z1841 u164 164),(R u37 Z2712 37),Z3943⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4083,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u7 Z1137 7),Z2064,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u26 (R u14 Z452 14) 26),(R (R Z1363 u28 28) u155 155),(R u106 Z2356 106),(R Z3258 u123 123)⟩,⟨Z705,Z1591,Z2554,Z3632⟩,⟨(R (R Z916 u90 90) u114 114),(R u37 Z1879 37),Z2767,Z3983⟩⟩,⟨⟨⟨Z285,Z4116,Z285,Z285⟩,Z1182,(R (R u106 Z2167 106) u108 108),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z519 u3 3),Z1428,Z2404,(R Z3313 u124 124)⟩,⟨(R u71 Z751 71),Z1641,(R Z2642 u123 123),Z3752⟩,⟨Z961,(R u37 Z1907 37),Z2811,(R Z4004 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4045,Z35,Z35⟩,Z1017,(R u101 (R u71 Z1988 71) 101),Z2857⟩,⟨⟨(R u7 Z340 7),(R Z4147 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1223,Z2230,(R u121 Z3138 121)⟩,⟨Z573,Z1553,Z2463,Z3384⟩,⟨Z803,(R (R Z1788 u3 3) u33 33),(R u60 Z2665 60),Z3916⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1075 u69 69),Z2036,Z2909⟩,⟨(R u1 Z392 1),(R u121 Z1276 121),(R u101 Z2313 101),Z3211⟩,⟨Z637,Z1574,(R u57 Z2497 57),Z3506⟩,⟨Z859,Z1845,(R u101 Z2729 101),Z3948⟩⟩,⟨⟨⟨Z179,Z4094,Z179,Z179⟩,(R u7 Z1146 7),(R u121 (R u106 Z2093 106) 121),(R u121 Z2934 121)⟩,⟨(R u106 Z481 106),Z1378,(R u106 Z2367 106),(R Z3263 u123 123)⟩,⟨(R u7 Z714 7),Z1597,(R (R Z2565 u58 58) u178 178),Z3645⟩,⟨Z926,(R u101 Z1889 101),Z2781,Z3988⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4120 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1199,Z2183,(R u57 Z3013 57)⟩,⟨Z525,Z1447,Z2414,Z3318⟩,⟨Z764,(R u101 (R u65 Z1698 65) 101),Z2647,Z3813⟩,⟨Z970,(R u37 Z1911 37),Z2824,(R Z4009 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z4015 u22 22),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1936 101),Z2834⟩,⟨⟨(R u71 Z319 71),Z4125,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1205 u22 22),(R Z2194 u171 171),(R u57 Z3110 57)⟩,⟨Z540,(R (R Z1472 u30 30) u157 157),Z2427,Z3325⟩,⟨(R u14 Z772 14),Z1728,(R u60 Z2652 60),Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4052,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1022,Z2022,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u71 Z361 71),(R Z4153 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1228,(R u60 Z2243 60),(R u121 Z3150 121)⟩,⟨Z584,Z1558,Z2475,Z3424⟩,⟨(R u1 Z814 1),Z1817,Z2692,(R Z3928 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4072,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u94 Z1117 94),Z2054,(R u57 Z2922 57)⟩,⟨(R u65 Z418 65),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2332,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u14 Z656 14),Z1583,(R u121 Z2532 121),Z3546⟩,⟨(R u26 Z879 26),(R Z1865 u108 108),Z2748,(R Z3954 u114 114)⟩⟩,⟨⟨⟨Z184,Z4106,Z184,Z184⟩,(R u71 Z1167 71),(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨Z499,(R Z1389 u123 123),Z2383,Z3299⟩,⟨(R u71 Z739 71),Z1606,(R Z2616 u179 179),Z3668⟩,⟨Z945,(R u101 Z1896 101),Z2795,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4037,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1002,(R u101 Z1940 101),Z2843⟩,⟨⟨(R u71 Z328 71),Z4131,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1213,(R (R Z2217 u108 108) u123 123),(R u57 Z3117 57)⟩,⟨Z548,(R u94 Z1530 94),Z2435,Z3352⟩,⟨Z777,Z1751,Z2657,Z3896⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4057,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1054,Z2028,Z2886⟩,⟨⟨(R u71 Z367 71),Z4158,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 (R u26 Z1242 26) 57),(R u37 Z2285 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z596 u108 108),Z1563,(R Z2484 u108 108),Z3443⟩,⟨(R u65 Z840 65),Z1825,Z2700,Z3938⟩⟩,⟨⟨⟨Z159,Z4077,Z159,Z159⟩,Z1129,Z2058,(R u57 Z2926 57)⟩,⟨Z440,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u14 Z2344 14),Z3251⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1588,Z2547,Z3609⟩,⟨Z902,(R Z1869 u108 108),Z2758,Z3959⟩⟩,⟨⟨⟨Z189,Z4110,Z189,Z189⟩,(R u71 Z1174 71),(R (R u106 Z2164 106) u108 108),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z512,(R Z1393 u123 123),Z2392,Z3306⟩,⟨(R u71 Z746 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2626,Z3691⟩,⟨Z952,(R u101 (R Z1904 u69 69) 101),Z2806,(R Z4000 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1009,(R u37 (R u7 Z1971 7) 37),Z2853⟩,⟨⟨Z334,Z4143,Z334,Z334⟩,Z1220,(R Z2222 u123 123),(R u121 Z3132 121)⟩,⟨(R (R Z569 u28 28) u140 140),(R u94 (R (R Z1549 u78 78) u90 90) 94),(R (R Z2459 u64 64) u176 176),Z3373⟩,⟨Z794,Z1765,(R u60 Z2661 60),Z3908⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4061,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1070 u69 69),Z2033,Z2906⟩,⟨⟨Z386,Z4164,Z386,Z386⟩,(R u57 Z1250 57),(R u101 Z2304 101),(R u94 Z3200 94)⟩,⟨(R u14 Z605 14),Z1568,Z2488,Z3500⟩,⟨(R u65 Z853 65),(R Z1842 u164 164),(R u37 Z2714 37),Z3944⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4088,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u7 Z1139 7),(R u57 Z2076 57),(R u121 Z2931 121)⟩,⟨(R u26 Z454 26),(R (R Z1364 u28 28) u155 155),Z2358,(R Z3259 u123 123)⟩,⟨(R u7 Z707 7),Z1592,Z2560,Z3635⟩,⟨Z917,(R u37 Z1880 37),Z2770,Z3984⟩⟩,⟨⟨⟨Z289,Z4117,Z289,Z289⟩,Z1187,(R u106 Z2168 106),(R u57 Z3010 57)⟩,⟨Z520,Z1437,Z2406,(R Z3315 u124 124)⟩,⟨Z758,(R u94 Z1644 94),(R Z2644 u123 123),Z3753⟩,⟨Z964,(R u37 Z1908 37),Z2813,(R Z4005 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4046,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1018,(R u101 (R u71 Z1997 71) 101),Z2859⟩,⟨⟨(R u7 Z341 7),Z4148,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1224,(R u60 Z2231 60),(R u121 Z3142 121)⟩,⟨Z574,Z1554,Z2465,Z3385⟩,⟨Z804,(R (R Z1791 u3 3) u33 33),(R u60 Z2667 60),Z3919⟩⟩,⟨⟨⟨Z87,Z4067,Z87,Z87⟩,(R u94 Z1104 94),Z2048,Z2910⟩,⟨(R u1 Z396 1),(R u121 Z1277 121),(R u101 Z2316 101),Z3231⟩,⟨(R (R Z646 u69 69) u78 78),Z1579,(R u57 Z2499 57),Z3519⟩,⟨Z864,Z1847,(R u101 Z2736 101),Z3949⟩⟩,⟨⟨⟨Z180,Z4096,Z180,Z180⟩,(R u7 Z1148 7),(R u121 (R u106 Z2096 106) 121),(R u121 Z2939 121)⟩,⟨(R (R Z487 u78 78) u90 90),Z1379,Z2369,Z3292⟩,⟨(R u7 Z722 7),Z1598,(R (R Z2567 u58 58) u178 178),Z3651⟩,⟨Z932,(R u101 Z1890 101),Z2783,Z3989⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4121 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1200,Z2185,(R u57 Z3014 57)⟩,⟨Z526,(R (R Z1468 u30 30) u157 157),Z2415,Z3319⟩,⟨Z765,(R u101 (R u65 Z1703 65) 101),Z2648,Z3816⟩,⟨Z971,(R u37 Z1913 37),Z2829,(R Z4010 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4016 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1937 101),Z2837⟩,⟨⟨(R u71 Z320 71),Z4128,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1209,(R Z2195 u171 171),(R u57 Z3111 57)⟩,⟨Z541,(R u94 Z1475 94),Z2430,Z3327⟩,⟨(R u14 Z773 14),(R (R Z1734 u33 33) u42 42),Z2653,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4053,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,Z2023,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u71 Z362 71),(R Z4154 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1231,Z2276,Z3158⟩,⟨Z593,Z1559,Z2476,Z3425⟩,⟨(R u1 Z817 1),Z1818,(R (R Z2694 u114 114) u124 124),Z3930⟩⟩,⟨⟨⟨Z141,(R Z4073 u114 114),Z141,Z141⟩,(R u94 Z1119 94),Z2055,(R u57 Z2923 57)⟩,⟨(R u65 Z421 65),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u14 Z2333 14),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u14 Z659 14),Z1584,(R Z2537 u114 114),Z3547⟩,⟨(R u26 Z884 26),(R Z1866 u108 108),Z2753,Z3955⟩⟩,⟨⟨⟨Z185,Z4107,Z185,Z185⟩,(R u71 Z1169 71),(R u106 Z2150 106),(R u121 Z2944 121)⟩,⟨Z500,(R Z1390 u123 123),Z2385,Z3300⟩,⟨(R u71 Z740 71),Z1614,(R Z2618 u179 179),Z3670⟩,⟨Z947,(R u101 Z1898 101),Z2799,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4038,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1004,Z1957,Z2845⟩,⟨⟨(R u71 Z330 71),Z4140,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1215,(R (R Z2219 u108 108) u123 123),(R u57 Z3118 57)⟩,⟨Z553,(R u94 Z1535 94),Z2439,Z3353⟩,⟨Z778,(R u106 Z1753 106),(R u60 Z2658 60),Z3900⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4058,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1056,Z2029,Z2887⟩,⟨⟨(R u71 Z368 71),Z4160,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 (R u26 Z1244 26) 57),(R u37 Z2287 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z597 u108 108),Z1564,Z2485,Z3445⟩,⟨(R u65 Z843 65),Z1829,(R u37 Z2703 37),Z3940⟩⟩,⟨⟨⟨Z160,Z4078,Z160,Z160⟩,(R u7 Z1132 7),Z2059,(R u57 Z2927 57)⟩,⟨(R u26 Z443 26),Z1341,(R u14 Z2345 14),Z3253⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1589,Z2548,Z3610⟩,⟨(R (R Z912 u90 90) u114 114),(R Z1870 u108 108),Z2764,(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z190,Z4112,Z190,Z190⟩,(R u71 Z1175 71),(R (R u106 Z2165 106) u108 108),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z514 u3 3),Z1425,Z2394,Z3310⟩,⟨(R u71 Z748 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2636,Z3696⟩,⟨Z956,Z1905,Z2807,(R Z4001 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4043,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1012,(R u37 (R u7 Z1973 7) 37),Z2855⟩,⟨⟨(R u7 Z337 7),Z4145,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1221,Z2228,(R u121 Z3136 121)⟩,⟨(R (R Z571 u28 28) u140 140),(R u94 (R (R Z1551 u78 78) u90 90) 94),(R (R Z2460 u64 64) u176 176),Z3375⟩,⟨Z801,Z1773,(R u60 Z2662 60),Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4063,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1072 u69 69),Z2034,Z2907⟩,⟨⟨Z387,Z4167,Z387,Z387⟩,(R u57 Z1251 57),(R u101 Z2307 101),(R u94 Z3204 94)⟩,⟨(R u14 Z609 14),Z1569,(R u57 Z2490 57),Z3501⟩,⟨(R u65 Z854 65),(R Z1843 u164 164),(R u37 Z2716 37),Z3945⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4090,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u7 Z1141 7),(R u57 Z2080 57),(R u121 Z2932 121)⟩,⟨(R u26 (R u14 Z457 14) 26),(R (R Z1365 u28 28) u155 155),(R u106 Z2361 106),(R Z3260 u123 123)⟩,⟨(R u7 Z710 7),Z1594,(R (R Z2562 u58 58) u178 178),Z3641⟩,⟨Z919,(R u37 Z1885 37),(R Z2776 u22 22),Z3986⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4118,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1189,(R (R u106 Z2169 106) u108 108),(R u57 Z3011 57)⟩,⟨Z522,(R (R Z1442 u90 90) u124 124),Z2409,(R Z3316 u124 124)⟩,⟨(R u14 Z761 14),Z1657,(R Z2645 u123 123),Z3754⟩,⟨Z966,(R u37 Z1909 37),Z2815,(R Z4006 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1019,(R u101 (R u71 Z1999 71) 101),Z2863⟩,⟨⟨(R u7 Z342 7),Z4149,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1225,(R u60 Z2233 60),(R u121 Z3143 121)⟩,⟨Z575,Z1555,Z2469,Z3386⟩,⟨(R Z805 u78 78),Z1799,Z2679,Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4068,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u94 Z1107 94),Z2049,Z2911⟩,⟨(R u1 Z401 1),(R u121 Z1279 121),(R u101 Z2317 101),(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z647 u69 69) u78 78),Z1580,(R u57 Z2503 57),Z3521⟩,⟨(R u26 Z866 26),Z1848,(R u101 Z2740 101),Z3950⟩⟩,⟨⟨⟨Z181,Z4100,Z181,Z181⟩,(R u7 Z1149 7),(R u121 (R u106 Z2100 106) 121),(R u121 Z2940 121)⟩,⟨Z493,Z1381,(R u106 Z2372 106),Z3293⟩,⟨(R u7 Z723 7),Z1600,Z2594,Z3661⟩,⟨Z935,(R u101 Z1891 101),Z2788,Z3991⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4122,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1201,Z2188,(R u57 Z3015 57)⟩,⟨Z529,(R (R Z1469 u30 30) u157 157),Z2418,Z3321⟩,⟨Z768,(R u101 (R u65 Z1704 65) 101),(R u60 Z2649 60),Z3820⟩,⟨Z982,(R u101 Z1932 101),Z2830,(R (R Z4011 u22 22) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4034,(R u65 Z21 65),(R u65 Z21 65)⟩,Z999,(R u101 Z1938 101),Z2839⟩,⟨⟨(R u71 Z321 71),Z4129,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1210,Z2207,(R u57 Z3112 57)⟩,⟨Z545,Z1499,Z2432,Z3328⟩,⟨(R u14 Z774 14),(R (R Z1737 u33 33) u42 42),(R u60 Z2655 60),Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4054,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1046 u5 5) u22 22),Z2025,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u71 Z365 71),(R Z4156 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1235,(R u37 Z2278 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z594 u108 108),Z1560,(R Z2482 u108 108),Z3427⟩,⟨(R u1 Z821 1),Z1819,(R (R Z2697 u114 114) u124 124),Z3932⟩⟩,⟨⟨⟨Z156,Z4074,Z156,Z156⟩,(R u94 Z1122 94),Z2056,(R u57 Z2924 57)⟩,⟨(R u65 Z424 65),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u14 Z2339 14),Z3246⟩,⟨(R u14 Z665 14),Z1585,Z2542,Z3550⟩,⟨(R Z887 u22 22),Z1867,Z2754,Z3956⟩⟩,⟨⟨⟨Z186,(R Z4108 u114 114),Z186,Z186⟩,(R u71 Z1171 71),(R u106 Z2152 106),(R (R u121 Z2945 121) u123 123)⟩,⟨Z503,(R Z1391 u123 123),Z2388,Z3304⟩,⟨(R u71 Z742 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2619 u179 179),Z3689⟩,⟨Z948,(R u101 Z1899 101),(R Z2802 u114 114),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4039,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1005,Z1958,Z2847⟩,⟨⟨(R u71 Z332 71),(R Z4141 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1217,(R (R Z2220 u108 108) u123 123),(R u57 Z3123 57)⟩,⟨Z559,(R u94 Z1541 94),(R (R Z2456 u64 64) u176 176),Z3359⟩,⟨Z790,(R u106 Z1756 106),Z2659,(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4059 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1058,Z2030,Z2896⟩,⟨⟨(R u71 Z369 71),Z4161,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 (R u26 Z1245 26) 57),(R u37 Z2290 37),(R u94 Z3188 94)⟩,⟨(R Z598 u108 108),Z1565,(R Z2486 u108 108),Z3446⟩,⟨(R u65 Z847 65),(R Z1839 u164 164),(R u37 Z2706 37),(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z161,Z4080,Z161,Z161⟩,(R u7 Z1135 7),Z2061,(R u57 Z2928 57)⟩,⟨(R u26 (R u14 Z446 14) 26),Z1358,(R u14 Z2349 14),Z3257⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z1590,Z2551,Z3613⟩,⟨(R (R Z915 u90 90) u114 114),(R u37 Z1873 37),Z2765,Z3982⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4113,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1177,(R (R u106 Z2166 106) u108 108),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z515 u3 3),Z1426,Z2401,(R Z3311 u124 124)⟩,⟨(R u71 Z749 71),(R u94 Z1634 94),(R Z2641 u123 123),Z3706⟩,⟨Z958,(R u37 Z1906 37),Z2808,(R Z4002 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4044 u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1016,(R u37 (R u7 Z1974 7) 37),Z2856⟩,⟨⟨(R u7 Z339 7),Z4146,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1222,(R u60 Z2229 60),(R u121 Z3137 121)⟩,⟨(R (R Z572 u28 28) u140 140),(R u94 (R (R Z1552 u78 78) u90 90) 94),(R (R Z2461 u64 64) u176 176),Z3382⟩,⟨Z802,(R (R Z1787 u3 3) u33 33),(R u60 Z2664 60),Z3914⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4064,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1074 u69 69),Z2035,Z2908⟩,⟨(R u1 Z389 1),(R u121 Z1274 121),(R u101 Z2311 101),Z3205⟩,⟨(R Z625 u5 5),Z1571,(R u57 Z2493 57),Z3505⟩,⟨(R u65 Z856 65),(R Z1844 u164 164),(R Z2722 u181 181),Z3947⟩⟩,⟨⟨⟨Z178,(R Z4092 u114 114),Z178,Z178⟩,(R u7 Z1145 7),(R (R Z2086 u33 33) u42 42),(R u121 Z2933 121)⟩,⟨(R u106 Z470 106),Z1368,(R u106 Z2366 106),(R Z3262 u123 123)⟩,⟨(R u7 Z713 7),Z1595,(R (R Z2563 u58 58) u178 178),Z3644⟩,⟨Z922,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z2777 u22 22),Z3987⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4119,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1191,Z2170,(R u57 Z3012 57)⟩,⟨Z523,(R (R Z1443 u90 90) u124 124),Z2411,Z3317⟩,⟨(R u14 Z762 14),(R u101 (R u65 Z1692 65) 101),(R Z2646 u123 123),Z3756⟩,⟨Z969,(R u37 Z1910 37),Z2817,(R Z4007 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4049,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1020,(R u101 (R u71 Z2000 71) 101),Z2869⟩,⟨⟨(R u7 Z343 7),Z4151,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1226,(R u60 Z2240 60),(R u121 Z3144 121)⟩,⟨Z577,Z1556,Z2470,Z3388⟩,⟨(R Z808 u78 78),Z1813,Z2680,Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4069,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u94 Z1111 94),Z2051,(R u57 Z2919 57)⟩,⟨(R u1 Z402 1),(R u121 Z1280 121),Z2325,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z649 u69 69) u78 78),Z1581,(R u121 Z2525 121),Z3524⟩,⟨(R u26 Z873 26),Z1856,(R u101 Z2742 101),Z3952⟩⟩,⟨⟨⟨Z182,Z4102,Z182,Z182⟩,(R u71 Z1163 71),(R u121 Z2102 121),(R u121 Z2941 121)⟩,⟨Z496,Z1384,(R Z2379 u78 78),Z3294⟩,⟨(R u7 Z725 7),Z1603,Z2613,Z3663⟩,⟨(R Z938 u3 3),(R u101 Z1892 101),Z2793,Z3992⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4123,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1202,(R Z2191 u171 171),Z3105⟩,⟨Z535,(R (R Z1470 u30 30) u157 157),Z2420,Z3322⟩,⟨(R u14 Z770 14),Z1712,Z2650,Z3821⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 Z1933 101),Z2832,(R Z4012 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292856 ok2292856)
