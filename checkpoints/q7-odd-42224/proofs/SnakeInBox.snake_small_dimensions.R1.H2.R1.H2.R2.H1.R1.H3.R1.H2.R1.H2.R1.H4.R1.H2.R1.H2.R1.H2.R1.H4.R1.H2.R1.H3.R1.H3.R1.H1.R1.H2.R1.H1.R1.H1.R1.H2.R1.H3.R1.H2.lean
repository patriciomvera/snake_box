import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2425682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178845) (lf 57349) (lf 57349)) (lf 15100813457) (lf 3837319124235667931144) (lf 8707908163813707907236)) (node (node (lf 95118293082253) (lf 10201194520) (lf 95118293082253) (lf 95118293082253)) (lf 468400752277372936) (lf 6510223433) (lf 8389501035)) (node (node (lf 46731190542357) (lf 13423370312) (lf 46731190542357) (lf 46731190542357)) (lf 3288719401) (lf 48934106505241) (lf 1859795)) (node (lf 10404368998033204142098) (lf 17114325167) (lf 69825364451415) (lf 17249067261))) (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (lf 3020202019) (lf 8560262138234951729288) (lf 9076870068535266394278)) (node (node (lf 1302673) (lf 13892812828) (lf 1302673) (lf 1302673)) (lf 8560118009301034123400) (lf 6107619411) (lf 130307900350637)) (node (node (lf 954846693886673028) (lf 16913031292) (lf 954846693886673028) (lf 954846693886673028)) (lf 4093943829) (lf 123709622509721) (lf 16577650871)) (node (lf 720662262378037388) (lf 1153025970560958624) (lf 53332690051153) (lf 3211535))) (node (node (node (lf 1105927) (lf 1490951) (lf 1105927) (lf 1105927)) (lf 125905692598437) (lf 1794243) (lf 7047258185)) (node (node (lf 2951695242168969035784) (lf 117659019165736) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 59927477755949) (lf 396363501956268052) (lf 69826438324271)) (node (node (lf 6715326495144419672198) (lf 15033172047) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9076653869361651925158) (lf 4501428942933745877018) (lf 2072701)) (node (lf 10805829783) (lf 55530236715013) (lf 1153045214162190496) (lf 3178789))) (node (node (node (lf 79790579942186610048679940) (lf 15033491552) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 100617059377319) (lf 13758931085) (lf 1925227)) (node (node (lf 5570224147) (lf 126455380754476) (lf 5570224147) (lf 5570224147)) (lf 7449468971) (lf 119311441748167) (lf 60480119504944)) (node (node (lf 88520954929289) (lf 123159664394326) (lf 88520954929289) (lf 88520954929289)) (lf 67074370387994) (lf 68725987057741) (lf 572024230805094494)) (node (lf 10625473221738958618640) (lf 7822338331541218279556) (lf 59930162520101) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 1106053) (lf 1106053)) (lf 2885984291) (lf 128106595147973) (lf 1892455)) (node (node (lf 112710479093893) (lf 123155503644696) (lf 112710479093893) (lf 112710479093893)) (lf 128104447402149) (lf 101553310987325458780586000) (lf 68726792478765)) (node (node (lf 1946329093) (lf 1695939) (lf 1946329093) (lf 1946329093)) (lf 11215841098488869093392) (lf 53332287332377) (lf 2023543)) (node (lf 86871888846994) (lf 1144019320927797406) (lf 123710025195735) (lf 3162371))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (lf 55528357437477) (lf 876621) (lf 9076870067985174806694)) (node (node (lf 1433735) (lf 125354795368476) (lf 1433735) (lf 1433735)) (lf 10994736874783114616866) (lf 14430150867) (lf 130307497500845)) (node (node (lf 47830433718291) (lf 13893173320) (lf 47830433718291) (lf 47830433718291)) (lf 4026826772) (lf 119311307448473) (lf 8389615707)) (node (lf 86321998758028) (lf 581699) (lf 436900847076180048) (lf 3178773))) (node (node (node (lf 581639) (lf 1597575) (lf 581639) (lf 581639)) (lf 1026915284316102818) (lf 1679437) (lf 57731139051561)) (node (node (lf 14026940557) (lf 138549740404776) (lf 14026940557) (lf 14026940557)) (lf 130304007577765) (lf 119311307530389) (lf 140203773485231)) (node (node (lf 1253401) (lf 15435874383) (lf 1253401) (lf 1253401)) (lf 9076653868811560468630) (lf 14698569883) (lf 68727664771132)) (node (lf 12819095707) (lf 97926681079912863791333380) (lf 6778806307) (lf 3227943))) (node (node (node (lf 92919001325701) (lf 15436144742) (lf 92919001325701) (lf 92919001325701)) (lf 127005875298467) (lf 663631) (lf 7449960547)) (node (node (lf 14161191059) (lf 1597622) (lf 14161191059) (lf 14161191059)) (lf 11879702695) (lf 8191327264458147414166) (lf 974931)) (node (node (lf 101715094446217) (lf 139652339056726) (lf 101715094446217) (lf 101715094446217)) (lf 8389107757) (lf 68725718556701) (lf 572022031244836926)) (node (lf 123705863954589) (lf 56630687899719) (lf 486445941139456036) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (lf 11476967587) (lf 114912455598217) (lf 4353927054535982596166)) (node (node (lf 253969) (lf 139648178307096) (lf 253969) (lf 253969)) (lf 97318121808009) (lf 1008921229322191048) (lf 8389501005)) (node (node (lf 86321931657363) (lf 14362894422) (lf 86321931657363) (lf 86321931657363)) (lf 11879686313) (lf 6510288969) (lf 8523800679)) (node (lf 18143888236565) (lf 17248542881) (lf 140202833862815) (lf 3252619))) (node (node (node (lf 13221568645) (lf 10200743943) (lf 13221568645) (lf 13221568645)) (lf 3020201989) (lf 876635) (lf 57731273498697)) (node (node (lf 927837191354318982) (lf 94569274638376) (lf 927837191354318982) (lf 927837191354318982)) (lf 128654538801323) (lf 14430134419) (lf 1135037413930401964)) (node (node (lf 100615582834835) (lf 125357748158536) (lf 100615582834835) (lf 100615582834835)) (lf 101717107957911) (lf 1008925627905540248) (lf 1040507)) (node (lf 4228128799) (lf 1630403) (lf 436899747296051232) (lf 3277079))) (node (node (node (lf 1630343) (lf 1695751) (lf 1630343) (lf 1630343)) (lf 1368103) (lf 6241755205) (lf 7047028777)) (node (node (lf 11879587985) (lf 13087637548) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907596) (lf 972894631594852500) (lf 1144045712696787118)) (node (node (lf 396334361072549908) (lf 17046683727) (lf 396334361072549908) (lf 396334361072549908)) (lf 12416524441) (lf 68725987057755) (lf 140754468946156)) (node (lf 14966841503) (lf 112713432342661) (lf 15504023779) (lf 3309867))) (node (node (node (lf 110511187435657) (lf 17046757502) (lf 110511187435657) (lf 110511187435657)) (lf 8486322024707295297670) (lf 1712335) (lf 16040960235)) (node (node (lf 7748434236364146507923) (lf 14228570196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 9076798001593970114710) (lf 67078128943186)) (node (node (lf 7969822190145161576596) (lf 139653010145376) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8389107741) (lf 105181121517887267174711324) (lf 140204578693311)) (node (lf 88521223381137) (lf 127008023060679) (lf 128108474425541) (lf 3244363)))) (node (node (node (node (lf 1597603) (lf 3309923) (lf 1597603) (lf 1597603)) (lf 8338730055520019054755) (lf 128107668906121) (lf 131407277777063)) (node (node (lf 647199) (lf 10469531676) (lf 647199) (lf 647199)) (lf 6789194545579406164104) (lf 1728595) (lf 68726792429613)) (node (node (lf 117108525703317) (lf 15302418532) (lf 117108525703317) (lf 117108525703317)) (lf 797232803100295312) (lf 123709622509781) (lf 17114783959)) (node (lf 51131384602653) (lf 104465954111648) (lf 8265145767599913156766) (lf 3350935))) (node (node (node (lf 11074183301) (lf 11274616839) (lf 11074183301) (lf 11074183301)) (lf 95119098552483) (lf 1794253) (lf 7047274569)) (node (node (lf 5435957257) (lf 109962437656616) (lf 5435957257) (lf 5435957257)) (lf 26941055131685) (lf 46734814781461) (lf 7449960495)) (node (node (lf 118209782161559) (lf 14227767375) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 6241869907) (lf 16980599019)) (node (lf 6375596059) (lf 46734412161093) (lf 1013431976446263456) (lf 3178785))) (node (node (node (lf 22541666230281) (lf 14228185172) (lf 22541666230281) (lf 22541666230281)) (lf 10846892702916925472774) (lf 14027432133) (lf 128108474212521)) (node (node (lf 1204243) (lf 116559775957036) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 4353854988144777773126) (lf 7315529777)) (node (node (lf 88520954929301) (lf 125358553464916) (lf 88520954929301) (lf 88520954929301)) (lf 67074370535466) (lf 68725718605853) (lf 17181941996)) (node (lf 53328528793625) (lf 125908377247941) (lf 15504007331) (lf 3350935))) (node (node (node (lf 7379382255801213173892) (lf 12215058456) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26940786663433) (lf 1712209) (lf 16846250155)) (node (node (lf 1946329107) (lf 15436529766) (lf 1946329107) (lf 1946329107)) (lf 16040583343) (lf 53332287348809) (lf 2023603)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 8523341855) (lf 53332690034719) (lf 9445881521099197104318)) (node (lf 15100813469) (lf 1646665) (lf 128108474179749) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3195229) (lf 155653) (lf 155653)) (lf 8264866511433774596240) (lf 3837319128084159971336) (lf 1044961022799544484)) (node (node (lf 112710479126669) (lf 13892780056) (lf 112710479126669) (lf 112710479126669)) (lf 468400752277356552) (lf 53331750363153) (lf 7315742765)) (node (node (lf 1677893637) (lf 647235) (lf 1677893637) (lf 1677893637)) (lf 3288703017) (lf 5973401625) (lf 1859763)) (node (lf 87421711769747) (lf 17114325151) (lf 69825364418591) (lf 17249067233))) (node (node (node (lf 4630585349) (lf 3309933) (lf 4630585349) (lf 4630585349)) (lf 6778298403) (lf 8560262142083443769480) (lf 8781695141208057757862)) (node (node (lf 1433745) (lf 116558702215196) (lf 1433745) (lf 1433745)) (lf 8560118009301034107016) (lf 5839151123) (lf 139104127639725)) (node (node (lf 954848892909928580) (lf 17046683715) (lf 954848892909928580) (lf 954848892909928580)) (lf 491556) (lf 119311441666201) (lf 2056315)) (node (lf 720662262378037388) (lf 140749837828256) (lf 53332690051105) (lf 3244303))) (node (node (node (lf 73735) (lf 1491079) (lf 73735) (lf 73735)) (lf 125905424130181) (lf 1925315) (lf 7047258153)) (node (node (lf 9731940489) (lf 123156577386536) (lf 9731940489) (lf 9731940489)) (lf 59927477723173) (lf 414377900465750036) (lf 69826438291503)) (node (node (lf 7895918115861830975622) (lf 15034081376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9076653869361651925142) (lf 14967070931) (lf 68726792364093)) (node (lf 12819112095) (lf 55531042086981) (lf 1859683) (lf 3227941))) (node (node (node (lf 79791760605864921497911300) (lf 15301640199) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005338443943) (lf 15906480269) (lf 7449976939)) (node (node (lf 369309464572100627) (lf 138550008840236) (lf 369309464572100627) (lf 369309464572100627)) (lf 4228243495) (lf 122610110881943) (lf 59380607877168)) (node (node (lf 119307817394327) (lf 125358687682646) (lf 119307817394327) (lf 119307817394327)) (lf 499757) (lf 53332555702301) (lf 572024230805094462)) (node (lf 10625756950164884652048) (lf 8412634141899923931268) (lf 55531981545509) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 1204357) (lf 1204357)) (lf 6644080675) (lf 128107668906183) (lf 61029808365639)) (node (node (lf 112711552966797) (lf 125354526933016) (lf 112711552966797) (lf 112711552966797)) (lf 97318121824393) (lf 123709085556937) (lf 8389501029)) (node (node (lf 5704491029) (lf 14227767363) (lf 5704491029) (lf 5704491029)) (lf 97318524526761) (lf 5973385289) (lf 1040503)) (node (lf 119857371906203) (lf 12819308705) (lf 140202833862875) (lf 3187075))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (lf 2751766533) (lf 745551) (lf 1908841)) (node (node (lf 1433759) (lf 126454307012636) (lf 1433759) (lf 1433759)) (lf 96218878664867) (lf 14698586323) (lf 139104127393965)) (node (node (lf 47830836387863) (lf 116561655005256) (lf 47830836387863) (lf 47830836387863)) (lf 4026826772) (lf 123709622395033) (lf 1024123)) (node (lf 87971467526284) (lf 680003) (lf 436900847076180000) (lf 3227925))) (node (node (node (lf 1122439) (lf 13422362631) (lf 1122439) (lf 1122439)) (lf 1026913085091496068) (lf 5436448837) (lf 860233)) (node (node (lf 10805715081) (lf 139649252048936) (lf 10805715081) (lf 10805715081)) (lf 130304007577741) (lf 119311307415701) (lf 140203773452463)) (node (node (lf 18143619768341) (lf 15436734566) (lf 18143619768341) (lf 18143619768341)) (lf 12416639145) (lf 16846119067) (lf 563017030879117372)) (node (lf 14966579355) (lf 97926681115943859833552900) (lf 7181492323) (lf 3309863))) (node (node (node (lf 110511187370117) (lf 16912449543) (lf 110511187370117) (lf 110511187370117)) (lf 127005875364007) (lf 647239) (lf 7449960491)) (node (node (lf 10403111059) (lf 13423263816) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 9076798002144061571222) (lf 1007715)) (node (node (lf 119307280490633) (lf 125359358771296) (lf 119307280490633) (lf 119307280490633)) (lf 8389107741) (lf 68725718491165) (lf 141304358887647)) (node (lf 10805829785) (lf 98530627489893313900199942) (lf 468429893160960036) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 1335431) (lf 1335431)) (lf 12013838499) (lf 128107668906181) (lf 4353927054535982596134)) (node (node (lf 385041) (lf 92369446043676) (lf 385041) (lf 385041)) (lf 128104984289445) (lf 941365585509941392) (lf 8389500973)) (node (node (lf 117108257235091) (lf 15033172035) (lf 117108257235091) (lf 117108257235091)) (lf 97318390276241) (lf 53332287234073) (lf 8523800663)) (node (lf 51129237069845) (lf 17248493745) (lf 140202699612375) (lf 3285391))) (node (node (node (lf 10000375941) (lf 10201653272) (lf 10000375941) (lf 10000375941)) (lf 6778363941) (lf 12175328519692063703106) (lf 860263)) (node (node (lf 1187857) (lf 12215189544) (lf 1187857) (lf 1187857)) (lf 128654404575394) (lf 14698569875) (lf 1957999)) (node (node (lf 118207768879251) (lf 126457259802696) (lf 118207768879251) (lf 118207768879251)) (lf 105015642841255) (lf 1008925627771322520) (lf 1007723)) (node (lf 6375612447) (lf 1728707) (lf 123710025179297) (lf 3195163))) (node (node (node (lf 1122313) (lf 1105999) (lf 1122313) (lf 1122313)) (lf 25841275035683) (lf 7315497029) (lf 128108608659657)) (node (node (lf 14027071633) (lf 109962706092076) (lf 14027071633) (lf 14027071633)) (lf 1062944631225090188) (lf 117112082825364) (lf 1144045712428351662)) (node (node (lf 396330512580509704) (lf 17047347326) (lf 396330512580509704) (lf 396330512580509704)) (lf 101717040758936) (lf 53332555816989) (lf 140754468946156)) (node (lf 8191210140627843104918) (lf 125908377215173) (lf 15772459235) (lf 3326251))) (node (node (node (lf 110512261177481) (lf 85772107743256) (lf 110512261177481) (lf 110512261177481)) (lf 1384489) (lf 1695943) (lf 15906726115)) (node (node (lf 1220629) (lf 14362787926) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 1777753) (lf 2056439)) (node (node (lf 7969822186296669536392) (lf 126459138850916) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570745373) (lf 1826911) (lf 9445881521099734106334)) (node (lf 10805813401) (lf 7896134315035445444742) (lf 130307497681093) (lf 3260747)))) (node (node (node (node (lf 873787397950718084) (lf 3342691) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 8560262142083443769540) (lf 128108608413863)) (node (node (lf 647215) (lf 13087506460) (lf 647215) (lf 647215)) (lf 8560118009301034123428) (lf 5839167571) (lf 68726792233005)) (node (node (lf 117108257235077) (lf 15435874371) (lf 117108257235077) (lf 117108257235077)) (lf 12282388643) (lf 119311441764553) (lf 17114783927)) (node (lf 3394471143134332092428) (lf 140750240546992) (lf 9371954918371161129118) (lf 3178761))) (node (node (node (lf 13221666949) (lf 11275395112) (lf 13221666949) (lf 13221666949)) (lf 125905424130211) (lf 1925325) (lf 7047274537)) (node (node (lf 3288604689) (lf 11274936360) (lf 3288604689) (lf 3288604689)) (lf 59926403964965) (lf 51132995510293) (lf 8523735143)) (node (node (lf 100615985488019) (lf 14228774996) (lf 100615985488019) (lf 100615985488019)) (lf 135802505322663) (lf 8255152219) (lf 16980599003)) (node (lf 4228112407) (lf 55530505183301) (lf 1153045214564909216) (lf 3244321))) (node (node (node (lf 40133852274697) (lf 14362001415) (lf 40133852274697) (lf 40133852274697)) (lf 10847144907794593103878) (lf 15906513101) (lf 128108541542600)) (node (node (lf 1543675923) (lf 117659287601196) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 4353854988144777773078) (lf 60480388137040)) (node (node (lf 84122774184073) (lf 126458065109076) (lf 84122774184073) (lf 84122774184073)) (lf 67074370535450) (lf 53332555767885) (lf 2089087)) (node (lf 53328528777241) (lf 117111747289221) (lf 15772442787) (lf 3178821))) (node (node (node (lf 7379454313395251101828) (lf 10201096216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26940786647049) (lf 53331750395977) (lf 9224444023324234498218)) (node (node (lf 46731190509587) (lf 16912924796) (lf 46731190509587) (lf 46731190509587)) (lf 8781505959783715651750) (lf 6510288983) (lf 2056419)) (node (node (lf 1946378259) (lf 139653412798566) (lf 1946378259) (lf 1946378259)) (lf 12819292335) (lf 69825498701911) (lf 9445881518900173848766)) (node (lf 10805780625) (lf 40136939708425) (lf 130307497435301) (lf 3342673))))) (node (node (node (node (node (lf 286739) (lf 3244381) (lf 286739) (lf 286739)) (lf 1335331) (lf 3837319128084159954952) (lf 1062975421309026468)) (node (node (lf 112711552868493) (lf 116558433779736) (lf 112711552868493) (lf 112711552868493)) (lf 97318121824421) (lf 5436416017) (lf 68726792478821)) (node (node (lf 46730922074117) (lf 1695811) (lf 46730922074117) (lf 46730922074117)) (lf 3288702993) (lf 53332287332425) (lf 1728691)) (node (lf 120407194837147) (lf 140200551833775) (lf 105784551419033653416149022) (lf 17249050849))) (node (node (node (lf 2483200005) (lf 3211631) (lf 2483200005) (lf 2483200005)) (lf 3020234789) (lf 647245) (lf 9076843046387410583718)) (node (node (lf 1695889) (lf 117658213859356) (lf 1695889) (lf 1695889)) (lf 1400875) (lf 6107586579) (lf 139104127590605)) (node (node (lf 1237015) (lf 17047249022) (lf 1237015) (lf 1237015)) (lf 491540) (lf 123709622493385) (lf 8523849851)) (node (lf 87971467575444) (lf 1597507) (lf 53332689952801) (lf 3260687))) (node (node (node (lf 188423) (lf 1597447) (lf 188423) (lf 188423)) (lf 125905692565637) (lf 1925339) (lf 7047258185)) (node (node (lf 10805715085) (lf 125355600674856) (lf 10805715085) (lf 10805715085)) (lf 3984766962290204639244) (lf 414379549934518292) (lf 110621361574202983892762670)) (node (node (lf 7896026205551489900678) (lf 15301640271) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9076626847213796245654) (lf 16846151899) (lf 68727664902236)) (node (lf 14966595743) (lf 55531042021381) (lf 6913040483) (lf 3326245))) (node (node (node (lf 84122371432581) (lf 15301927012) (lf 84122371432581) (lf 84122371432581)) (lf 127005875314855) (lf 1062963875027648652) (lf 7315742819)) (node (node (lf 10134659219) (lf 139649520484396) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 119311441649815) (lf 1007735)) (node (node (lf 119307280507017) (lf 126458199326806) (lf 119307280507017) (lf 119307280507017)) (lf 499741) (lf 68725987057693) (lf 572024230804963390)) (node (lf 88521357631641) (lf 8412670172895966150788) (lf 59930162274341) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (lf 6644129827) (lf 119310502125705) (lf 61029808365607)) (node (node (lf 918828891648401540) (lf 126454038577176) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104984289447) (lf 123709085556881) (lf 7315693645)) (node (node (lf 5704425477) (lf 14228676692) (lf 5704425477) (lf 5704425477)) (lf 11879702701) (lf 48933972287513) (lf 974951)) (node (lf 119857371898002) (lf 17248542905) (lf 140202833862871) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (lf 6778331173) (lf 876623) (lf 7047274597)) (node (node (lf 1695903) (lf 138548935098396) (lf 1695903) (lf 1695903)) (lf 129204361732267) (lf 14295916691) (lf 1135037413930598604)) (node (node (lf 10256524826167014998022) (lf 117661166649416) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 105015777091763) (lf 1008925627905638600) (lf 8523833451)) (node (lf 1302559) (lf 811075) (lf 436900847076114464) (lf 3211543))) (node (node (node (lf 1237127) (lf 13422878792) (lf 1237127) (lf 1237127)) (lf 1026915284114751620) (lf 6241787981) (lf 860201)) (node (node (lf 11879456905) (lf 12215222316) (lf 11879456905) (lf 11879456905)) (lf 792728653582860428) (lf 118761551708356) (lf 1144045712696983758)) (node (node (lf 13745439023113) (lf 16912449615) (lf 13745439023113) (lf 13745439023113)) (lf 12416639129) (lf 1126021967331868826) (lf 68726725247036)) (node (lf 12819095703) (lf 117111747322053) (lf 6913024035) (lf 3326247))) (node (node (node (lf 110512261111941) (lf 16912539772) (lf 110512261111941) (lf 110512261111941)) (lf 6715398561535624495238) (lf 778319) (lf 7181459499)) (node (node (lf 12013723795) (lf 1491023) (lf 12013723795) (lf 12013723795)) (lf 16040468655) (lf 9076770979996205891734) (lf 1007699)) (node (node (lf 6789122479188201341064) (lf 126458870415456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094009373) (lf 105180088500219139439820828) (lf 141304358887615)) (node (lf 123705863954585) (lf 98531217785703672605851654) (lf 486445941139210276) (lf 3162443)))) (node (node (node (node (lf 1335443) (lf 3228003) (lf 1335443) (lf 1335443)) (lf 11476983971) (lf 128106595131529) (lf 4353900032388126785574)) (node (node (lf 647185) (lf 94568469331996) (lf 647185) (lf 647185)) (lf 128105521160357) (lf 1008921229322190992) (lf 7315497005)) (node (node (lf 117108525670547) (lf 15033983072) (lf 117108525670547) (lf 117108525670547)) (lf 11879686289) (lf 6510288921) (lf 7986798679)) (node (lf 33537319477269) (lf 17248493729) (lf 140202699612319) (lf 3293443))) (node (node (node (lf 11074117765) (lf 10469212167) (lf 11074117765) (lf 11074117765)) (lf 6778298373) (lf 1695949) (lf 7047274569)) (node (node (lf 2214731785) (lf 11274838056) (lf 2214731785) (lf 2214731785)) (lf 128654538793122) (lf 1744981) (lf 7449960551)) (node (node (lf 100615985504407) (lf 138551887888456) (lf 100615985504407) (lf 100615985504407)) (lf 105015642841239) (lf 1794139) (lf 1007707)) (node (lf 2080595991) (lf 1859779) (lf 141302345441489) (lf 3244315))) (node (node (node (lf 22541666164741) (lf 1695879) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613411) (lf 5167947789) (lf 128108608659625)) (node (node (lf 14027202705) (lf 11543371820) (lf 14027202705) (lf 14027202705)) (lf 1062946280693858444) (lf 118761551593620) (lf 7449976913)) (node (node (lf 396334361072549896) (lf 117661971955796) (lf 396334361072549896) (lf 396334361072549896)) (lf 8254890011) (lf 68725718605909) (lf 17181942010)) (node (lf 1318945) (lf 117111478853765) (lf 15369789603) (lf 3178801))) (node (node (node (lf 110512261243017) (lf 92369177608216) (lf 110512261243017) (lf 110512261243017)) (lf 26940786663461) (lf 1827023) (lf 15906726059)) (node (node (lf 1677893651) (lf 15033876576) (lf 1677893651) (lf 1677893651)) (lf 12819226791) (lf 53332287348821) (lf 2023651)) (node (node (lf 7969822190145161576584) (lf 138553766936676) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1564735) (lf 53332690034775) (lf 9445881521099734106302)) (node (lf 10805813393) (lf 8486430125394151096454) (lf 130307766132933) (lf 3293515)))) (node (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (lf 2751766563) (lf 7969930299079227113608) (lf 131407143297191)) (node (node (lf 9961593105864873607174) (lf 109961632350236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560081976655523119240) (lf 6107603027) (lf 110016824868412175078228012)) (node (node (lf 117108525670533) (lf 15436636262) (lf 117108525670533) (lf 117108525670533)) (lf 12282388627) (lf 119311441764505) (lf 16577781975)) (node (lf 86322065875085) (lf 140750240546976) (lf 9371950412022486253726) (lf 3211529))) (node (node (node (lf 13221798021) (lf 11543085063) (lf 13221798021) (lf 13221798021)) (lf 125905692565667) (lf 1794255) (lf 57731273269289)) (node (node (lf 5436088337) (lf 13892911144) (lf 5436088337) (lf 5436088337)) (lf 33538393350181) (lf 414379549934633028) (lf 7449927727)) (node (node (lf 118209782145171) (lf 14362001487) (lf 118209782145171) (lf 118209782145171)) (lf 135801968320663) (lf 6241869851) (lf 17114816747)) (node (lf 6375596055) (lf 55531042054213) (lf 1153045214564843680) (lf 3277089))) (node (node (node (lf 40134926016521) (lf 14362402902) (lf 40134926016521) (lf 40134926016521)) (lf 100616656707747) (lf 14027432077) (lf 128108541313192)) (node (node (lf 1812111379) (lf 123156845821996) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 4353827965996922093590) (lf 60480388137008)) (node (node (lf 101715094462613) (lf 138552693194836) (lf 101715094462613) (lf 101715094462613)) (lf 549473243426537498) (lf 68725987057749) (lf 69827243663423)) (node (lf 53328528777233) (lf 125907840311429) (lf 1876069) (lf 3195205))) (node (node (node (lf 1155085) (lf 13087473688) (lf 1155085) (lf 1155085)) (lf 468400752277372964) (lf 5436448841) (lf 1941613)) (node (node (lf 5704425491) (lf 17047142526) (lf 5704425491) (lf 5704425491)) (lf 1450033) (lf 53332287348761) (lf 2056403)) (node (node (lf 6107144219) (lf 139654889193596) (lf 6107144219) (lf 6107144219)) (lf 12819292319) (lf 53332690001951) (lf 9408965512754617893054)) (node (lf 123705863905425) (lf 44535120437257) (lf 1062977070778040516) (lf 3227987))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2617548835) (lf 119310502125765) (lf 1062977070777794724)) (node (node (lf 95118293049477) (lf 117657945423896) (lf 95118293049477) (lf 95118293049477)) (lf 92919941079177) (lf 6510223377) (lf 59930565189677)) (node (node (lf 5704458261) (lf 1597519) (lf 5704458261) (lf 5704458261)) (lf 3288670225) (lf 6510288981) (lf 1126035161941164210)) (node (lf 120407060603027) (lf 140200551833759) (lf 105785658223678075989245982) (lf 141304291885280))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (lf 24741763391493) (lf 745549) (lf 9076870068535266164902)) (node (node (lf 1302663) (lf 123155772080156) (lf 1302663) (lf 1302663)) (lf 7181017131) (lf 102157552558725185994768402) (lf 139104127590573)) (node (node (lf 17044108140563) (lf 13422420040) (lf 17044108140563) (lf 17044108140563)) (lf 294932) (lf 123709622493337) (lf 8389615723)) (node (lf 87971467575436) (lf 565315) (lf 53332555735073) (lf 3326223))) (node (node (node (lf 319495) (lf 1105987) (lf 319495) (lf 319495)) (lf 774711505958748292) (lf 1053962173398220994) (lf 7047258153)) (node (node (lf 11879456909) (lf 126455112319016) (lf 11879456909) (lf 11879456909)) (lf 97318390292621) (lf 119311307530437) (lf 140203773485287)) (node (node (lf 7896026205551422750854) (lf 15302516836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9076653869361651826838) (lf 14967070875) (lf 68727664902204)) (node (lf 10671579287) (lf 97926090784102505085681668) (lf 7181475939) (lf 3211559))) (node (node (node (lf 92918464454789) (lf 15435874311) (lf 92918464454789) (lf 92918464454789)) (lf 100617059360931) (lf 1695823) (lf 7315742763)) (node (node (lf 10403094675) (lf 1491011) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 9076798002144061571270) (lf 974947)) (node (node (lf 119307817394325) (lf 138552827412566) (lf 119307817394325) (lf 119307817394325)) (lf 1024061) (lf 68725718556749) (lf 572024230268092478)) (node (lf 10805829789) (lf 1630279) (lf 486445941139456068) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 1597573) (lf 1597573)) (lf 11208532131) (lf 128107132035269) (lf 56631493189671)) (node (node (lf 918828892453707908) (lf 138548666662936) (lf 918828892453707908) (lf 918828892453707908)) (lf 128104447402121) (lf 123709085524113) (lf 7315693613)) (node (node (lf 83418980732527781374738436) (lf 14362001475) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702697) (lf 5973385241) (lf 974935)) (node (lf 1286173) (lf 17248542897) (lf 123710025162911) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (lf 55528088969221) (lf 876611) (lf 7047274597)) (node (node (lf 1695919) (lf 139648446742556) (lf 1695919) (lf 1695919)) (lf 129204227498147) (lf 14698602707) (lf 1067481769849749676)) (node (node (lf 10256777031044682629126) (lf 123158724870216) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 101717107957927) (lf 977398781112287384) (lf 8523833435)) (node (lf 2214846487) (lf 1614019) (lf 436900846807679008) (lf 3227927))) (node (node (node (lf 1368199) (lf 647175) (lf 1368199) (lf 1368199)) (lf 1026915284316102788) (lf 7315529805) (lf 7047028777)) (node (node (lf 14026940553) (lf 11543273516) (lf 14026940553) (lf 14026940553)) (lf 1062946280693907620) (lf 118761551708308) (lf 1076488969238724782)) (node (node (lf 18143619751945) (lf 16913129596) (lf 18143619751945) (lf 18143619751945)) (lf 101717107875993) (lf 53332555817045) (lf 141304224768237)) (node (lf 14966579351) (lf 125907840344261) (lf 106993846205060452603936802) (lf 3195179))) (node (node (node (lf 92919001391241) (lf 17046683655) (lf 92919001391241) (lf 92919001391241)) (lf 8486285992611741450374) (lf 909391) (lf 4501501009324950700074)) (node (node (lf 12013756563) (lf 1695926) (lf 12013756563) (lf 12013756563)) (lf 11745452199) (lf 9076798002144061472918) (lf 811091)) (node (node (lf 7969714099905612644488) (lf 138553498501216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8389107757) (lf 105181121531399715726917660) (lf 140204578824415)) (node (lf 15100813471) (lf 98531217821735768159698950) (lf 130307766132963) (lf 3195211)))) (node (node (node (node (lf 1597587) (lf 3260771) (lf 1597587) (lf 1597587)) (lf 12013854883) (lf 128107668971721) (lf 4353927054535982366758)) (node (node (lf 253959) (lf 12215091228) (lf 253959) (lf 253959)) (lf 128104447385737) (lf 1008921229322158224) (lf 68726792429645)) (node (node (lf 86321931657349) (lf 15301640259) (lf 86321931657349) (lf 86321931657349)) (lf 11879653521) (lf 5973286937) (lf 17114783975)) (node (lf 51129505521685) (lf 17248428193) (lf 140202699579551) (lf 3326211))) (node (node (node (lf 13221601413) (lf 10470088732) (lf 13221601413) (lf 13221601413)) (lf 88255274378863047984037892) (lf 1679555) (lf 7047274537)) (node (node (lf 3288473609) (lf 13087604776) (lf 3288473609) (lf 3288473609)) (lf 1417261) (lf 51132995624981) (lf 8523735147)) (node (node (lf 118208171548823) (lf 139651399532616) (lf 118208171548823) (lf 118208171548823)) (lf 100617327796375) (lf 6376104027) (lf 17114833147)) (node (lf 4228112411) (lf 1613893) (lf 1153045214564909264) (lf 3326235))) (node (node (node (lf 40134925950981) (lf 14227767303) (lf 40134925950981) (lf 40134925950981)) (lf 56628003282983) (lf 7315628109) (lf 128108608430249)) (node (node (lf 7674638256168252833928) (lf 13892943916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 1761367) (lf 7449976881)) (node (node (lf 396334361072533512) (lf 123159530176596) (lf 396334361072533512) (lf 396334361072533512)) (lf 34088887336986) (lf 51133398294557) (lf 16980590828)) (node (lf 53328528793629) (lf 125907571875973) (lf 15772475619) (lf 3326257))) (node (node (node (lf 6198790635083801870468) (lf 94568200896536) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 22542605918217) (lf 1958095) (lf 16846282987)) (node (node (lf 46730922074131) (lf 15302312036) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 5973401685) (lf 2023635)) (node (node (lf 7969822190145161560200) (lf 139653278580836) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8523341871) (lf 69825498701915) (lf 9445881521099733975230)) (node (lf 123705863938193) (lf 8486466157489704943750) (lf 130307766132901) (lf 3342667)))) (node (node (node (node (lf 1409359877) (lf 3195245) (lf 1409359877) (lf 1409359877)) (lf 55528088969251) (lf 8560226109437932765320) (lf 9076870068535266394310)) (node (node (lf 1187975) (lf 10469629980) (lf 1187975) (lf 1187975)) (lf 8560118005452542083208) (lf 5704933395) (lf 139104127639781)) (node (node (lf 702645114753925252) (lf 16912449603) (lf 702645114753925252) (lf 702645114753925252)) (lf 100067571941522) (lf 123709622509769) (lf 16577781943)) (node (lf 88521223348365) (lf 140750240481440) (lf 1843297) (lf 3162383))) (node (node (node (lf 7231862348606289805445) (lf 11543830572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 95119098552453) (lf 1925327) (lf 860261)) (node (node (lf 5436219409) (lf 116559507521576) (lf 5436219409) (lf 5436219409)) (lf 59926672416805) (lf 414379549934632980) (lf 8523735087)) (node (node (lf 118209782210711) (lf 14362992726) (lf 118209782210711) (lf 118209782210711)) (lf 7010591510958326464662) (lf 6376087579) (lf 17114816731)) (node (lf 6375858207) (lf 46734143692805) (lf 9445746397715736690848) (lf 3326241))) (node (node (node (lf 40134926082057) (lf 15033171975) (lf 40134926082057) (lf 40134926082057)) (lf 127004935774371) (lf 15906480325) (lf 128108407095464)) (node (node (lf 5570207763) (lf 125355869110316) (lf 5570207763) (lf 5570207763)) (lf 4228243499) (lf 4353854988144777674774) (lf 495455339618631728)) (node (node (lf 119307280507029) (lf 139652204838996) (lf 119307280507029) (lf 119307280507029)) (lf 67074236170266) (lf 53332555767837) (lf 69826438225983)) (node (lf 53328528744465) (lf 125908377182341) (lf 59930162520133) (lf 3227973))) (node (node (node (lf 42334217805837) (lf 109961363914776) (lf 42334217805837) (lf 42334217805837)) (lf 468396903785332744) (lf 6510223437) (lf 7315742821)) (node (node (lf 1946361877) (lf 13422362691) (lf 1946361877) (lf 1946361877)) (lf 3288719405) (lf 5973401673) (lf 2056371)) (node (lf 6107127827) (lf 17114325175) (lf 69825498701855) (lf 141304359002337)) (node (lf 15100813465) (lf 3837319128084159971396) (lf 1062977070778040484) (lf 3277139))))))
set_option maxRecDepth 524288 in
private def p2425682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27544bb4acb86460c9c1b180f3020e23944488ab1811607cc0d54aa3843608cc11688e51196022c18882d495431cdc49289531562287a2fcc70d12f5125e39b892512a62b0c5518969096a21c449b850b092e25ec1fa863915421cdc4928953143e1a942fc85c512ed125e39b892512a6287c24b8ab18e9e1a943558aaf12ee2aae4d488e4892f1cdc49b850b15862a8c4b4892512a61ce432584b5143e1bec3ac878512e212045558aa107ce0ffc1db83bd12ee181424b821b09720c9a550c737126e254c3ac878512e2120455881e7159615cc52381d10b5e06945508acf81e62b3610d832695971bf437984e709e204dc2994ab18e761cdc37e86f30b36139c278853302be058c099818d03492aae39b89530e721bec3798ab107fe0f9c5554ab18df60edc1de8ab0959319542ff4ac7811606aa562c107098117e639b892512a6287c33e86a512ee0ef42f3449792a619544658a8f11ca022c24b8465076e17e426082d501e60e5c0d54497892e028c06a899e95871cdc4578ac186ca2ae608583249557189430f82f70da12a8e39b84f709362aac55188af02161e1425f855f12e12a8e555874f0e6e2ae4079849b0e1e1c8c37d86f1064e273c10d83b715452ae6555874f0e6e24944a98a1f15720d8c472808b03560e5c0f982d51122086c55fc107064d2ae6555874f0e6e24944a98ab9143d2af604581a905a605e4152835e95770bf41cc4ab98df60c94083889103e60c8c0d5821b08c2022c30288e5046625da555c737124a254c50f8aab01e6042c08388af11222ade0f98759156b118c0d54aab8e6e24944a98a1f155e2aac35286ab12ee239411983289557126c27b8aab09812ace0b0829895571cdc4928953143e2abc24d870f15552ac62fe8976955f0d8c4728aad8d561d62555c3b70e461bec378832904362a8e2f1860512ed296639b892512a6287c37e8a58954324940ea80f310e22a8444881170222006c5518aa991ca2a9e1b18324954b09741a04aa3924a254c39d8a1f03aa1bfc379808b05a6069c10a8a97069223f2550c9250e72254c50f80f30df60524192832706c6239404582d3034e0b540738311061a232c15a822d001a25dc0908a9f87b218123f9c8070f2710cc3c987f2953b022c16a4a9b8dfa0f3428d84cc95330bbc10a82b4952f071c0c64a9580be145c0a94a938dd617a2548c6e107fe1acc1f38628951f0d8c4d54a638ba219545314a8d94da090c14f85ff0c06117c01883e0936307b44d84a8b8c9e2a262408402950f04e41a24a858ba21c741f886530c492a0e32a829a95031c4c3928a22849f041c1954249849200341274a7f86de0c8a53ec1fb062e0d441d04a7b8d161d1a53cc243053d1ea6003810f0f1220b43d44a77848a08f400d4a7587b21332539c4ab09a529c62e883d314df194c3014a6d84860f7c3014a6b8b1e04dc2754a69826a02c2533c21b0645299625584cc94c708ec2ff4a618cee1c1a52fc5d30bf9297608d84d094b701ac1ea842094b30f3426647ed81a20bb4058478b8f161fb42194a5782720fc42764a558d7615ec3b34a538b8a17a2528c82f0f19293e24386e2949b0fdc32b83f294971c943a34a4986ce0ca2523c1cb0a8e166a522c49b09b51da620080b907fd1d9e3b486e50ecd290e398835894570c445154a0383fe280a520c30f07320bd41504a3f87a617f251ec6bb0db528ee00f8021064d28e637d8756946f1e044e44a358baa17fa3f7c7ef086528ce38d834294630d8c4664a2f8efe28b62c687190eed28ae11c829894530464513c4a9099d1e663cc87f6944b0d941944a238af61d92510c48b0b81287e39c873b088d28761c083830161286e150820f054528662ae85b0942f09840584a158ba217f2509c6a70bfd284637e8756941f117c3a84a0d84ca0a7a505c3f10e3a13b234cc7250d321d1a504c72b0e91281e30e877c940b1a3c2f64a038f0a0e8a500c3d30c0527fe12e831b068927f61bf871b0ee927ee1be839893f3006c1d783b1084127de13089ef93de0dec4fac6f9068d27ce12e831b067d27c617581c3838602c24f7c37b067d27b61878261054127ae18780b093d31a3c37149e78b8a18bc2f549e58956133a4f1c1ff02dd274638085d513a213424f0c71909d5277e1f886248f6720bc3d949dd8c7e17b24edc6a70ea52766294811302e5275e2af850709891f3e41787ce93ab0f3c302490d921a006a4e9c859127602c24e8c1130035273e24d84f70981273604e84330f4220bc3f749cb86820d140e68142898f1c04263860293931cdc3a949c7895213b24e2c17906b5270e25687069383174432a8620937f071c0758140937b12a427549bb8a0624b24dcc4a909cd26de33e8746936b044c25684ce936715a43a449b183fa02c2031c09d00c61e7c416879a935f020416a49ad8fd61e9e04e87990f4d26ae1128322935308cc19149a7842a09c24d2c1ef040202c24d1c3b7098126861168322933f0b54168821105692676003809d0f1a20bc3d0499b800e26663c8878e932f001c21989958f1e20ac3f849938e561d1a4c8c79f105a1f524c7c1f9073d110e221801a931b11fc2b185b09317262c27d85111259262e4b084ff125d262627d8515110d261e4aa84fb12ad261627984fb0a2224b44aa898387a613324c0c63f0c6625ca4bfc63f11ed) (ReplayFast.packedGroup 6 0x1b42369c4770da5167623a859c8b3311d42cc43f787620fda1f9c3b107e50fd61d883f4948f11d452349bf809a26fa5f5ca1d0f0616445cac779172a16f25e1c4790dc129de53b8bc297d31aec5f2c5c50c252f8e587874897c30dfc3c183a097b71e0c2c685ba97870d9c55c88351132227c5048bc30aba225c45788a706fe2c343c183a1020e0d344394bcf86e215a45a24b158e3a0fc430f4a5187e22c524cac21d0d02001c4ca8bda8f4b1e9404e47ad800e29443d64a77979e29dc5efcba5110529de5f084b5179e2f7c1cc834b17c60e7c3c18be50e4a0d9c5868747064603cc083867d04362ea40d581a510fa2a741678081010e29da5edc55517b52f9e24f86f097cb2e944484bdf86f60df45b18081034e06ac0738121031a003401c844517bd2f8e5e78a09161a1574083888896e719545b94be1979e2e9443c478d8f1a001a5efc2b505992f760338298979f2f3c2338851120a23bc1a6839906fe2f0c4a94bdb8ace10ca5e7cbcf069a0e641bd837d16c602040f881a702220634222899f17b319f45e84bd38d761d8a5e7cbd3073e2f3c3c1884111da239c5e188fc97af0eb43784a7794ee2f5c0584a77830a060c223801b14ee0abe15782ce97af0ab41558447030e006a5eac55d0e892f4e1ba872b06ce2c3407989c5938a06925e8c72b06ce1d1a5e7c99911e92f362cf878697971cac5e449f181a227c25e4c55d0e912f1e2ea821897870d9c3858bc316892f1609e83428f13001c11b8789105a1f025e1c5670aaa0d9c192810d01fa12dc5e14a07940e0d225e1c3670e561bc43a38323041619944cb4bc1800e173c3cb87d910352efe15782189333157450447d38302001c4cc87b48f330aa421987990fa52ef61b88324977715cc2734bb9869a0e725dbc721027e0d0a5dac6ff0eed2ece026804f10e21c6c1a44b5b96b61ddc1308bb18dfe0d025d7c13909d12eb603a817697571c943a24ba990ea08b44454ba7820e0c925d2c1071619085e10b87069747160c2c089cc97432de425e4b9f8baa18123dcc7b901392e762e8871d0c512e6e2858507125d2e6604e81e10f731e7c41687b8972f028c0508388972b11e435986e089df11d423885be89d313a437b84ee97271c741f884ee9723041c25f4b8f8ca617f23d2c8270f492e3624383070dc12e2e38588fc9713141c2878888970f08b446f4b858a0e13dc4b04b838e1e23ca1f2c3af07c92e061b88ab896ff0d441d14b7d943a02c4186839e96f7126c27b84bc96f31bbc25c85ea96ef04cc2754b7584822dce2e886028c0309042e8860096e304e42754a1786860d0409a8a1696df09841a04b6d826204440b64b6b8c66192c4994b6986ea2d9e359876296cb073405845f98e1617e25b1c37d06f602c25b0c233044a23125afc6fd0ee52d7611288b293d70c5c4f54b5b8e361de43bb84770dfe19dc1a082650d9d2d661c2838701612d5e09c817496ab0fa45a9477b80de035a3bcc77b0de61de25a9c49b09b92d461b78b46969f12043714b4d84c61b2c3104b4b86de26aa5a4c5d10c3d29e60368a78968f1a4c3a64b458e4a1d225a1c3bd0c96142c56a4b4180e60a822bac4a10aea136259fc7250ec907c604081f103552cf64168789000d1f7e41587de9677041c08581e0967301d41504b37824a137259ac74d0e8a0c845494b338e2e176438349f7869627da598c4ed09de12bc2cd4b2f86220e6a596c4d309aa12a42984b2b8e562ca62b28748964f03fc0ab47f78fee10ca592c25106912c8e33e875696431bdc2664b1f8952146c26741c3868a0d0c17a81c294130d9c5044b1d8e0218a258dc70509a12c660838156882b00c420a8078962f1bcc1a04b1580ea1082589c5cb0b9a265a588c55d097d2c160298b04961f1bb425f4b0d86ce0c92570c3bd15c12c2e02f8b0989021012583c57309e12c16128828095ff08b44bb49cb84ba272a57dc3e90c292b2e18a830d01612646184899101392af62898790955f144c5654aa38f0a25c250fc73712a62494554897701e628143a78a1f064a0d944578aa3064d2aa6502874f0e6e254c492849712be287c43886fd0df60f6430284d301e62abc53b8aa8955f03cc08a8aab915e29661b28324940b1cdc4a98925143e281452c8976940b1cdc502889112a6249450f8723155e2aac55e873701e62bea555c737124a254c50f8aaf0d562aaa3d0c7a101392bee492895315f6287a52cc6a50eb1281639b8953124a125c4af8a1f0dfa2abc502897707b22be2502c737124a254c50f849712be2ab44728a59126e192c557823315fe0edc5024b0387d22c062e2861095ff1bf457c4a598e6e125c4af852914b12bf61db8400957b0c9419180ff043608cc55e4afb955e0c9257cc4d315ef03cc1924af58dfa170422c84cc95e7072c0c64af18d562a72577c26506812b5e3178ad695db157c25f4aeb88b61d62574c49b097d2b9e23086048fe304045654791890216c23c7c0070f1e1e443f8867f08652b9609e834495c71fc42194ae18b8a179a56fc13909d92b761de86410bd92b6e128827c957b239455e88ae952f03ac54b4ad98216157c5694ad78b8a1a3c2f44ad58bd61bbc2604ad38a0a0ef42624ad182720d0a565c1db13a92b0e1db84c4954314344eac05f02ad125e39b892512a6287c37d8ac3092e2a84565821b1546)) (q (ReplayFast.packedGroup 6 0x1ec463b812e98fb143c3858107151e0c9c58c821b043a08ac116805918fa167c2998c8f19123202647c7310afe316a646c21f0b922de43784c8b860630ec34186950fdd30ee37186dd08fe30ea644c73106ee1afc3b14c83990e318c6418ad4990f087c117878d093e1bc42f184c0990b318c2f68c8387861fba639c50f0e16041c547832704360874115822d18e631f63c288dd12d614cc3538c7c98e71cc42cf81d9186214cc640837718e532061fc8c7b18fa31fe35388cf11aa20f463c4c7d8eae28e437d84130bfd31ee4318945122e31e63d087dd0f1a31de24f84bf098231d62ad83c898e71d943b1846d0b46131425f83b7074e127c63a8a390d4e20f46394a399472181263ac86318e71afc4ce419b8336131403e83b7007d31b645e8c6c98e31ce43ab4c6f8d1a2b8a636c00f0032005c40d4c6b85962b2c0d581a701ce0614007812098d31aec388876098cf071c0d34c6581ce0482631c67f0b8e17a2630c49d0a9e12fa62fc345071a0d2262ec6b70cfe1b7262dc3790ec92e3e1e78b8e98b31ce434f875691d3003c4744c5787460e741be8aca98ab09440928348982f003c60b4b87844a2e1a629c0450086054a576caed09d931461f386b30c3d313e11485e8989b19c43674c4b91de00640078017107d2bb609f859b09cd0406284810115d931263988a22988f1cc45e94c45876e17aa621c0fd021a265a620c2ed0d9d30fe1de85ea987b1acc36e447b890611ec6194c3b8d6e1fba61cc3e707fd288e3898a2297a71c445e94c378f2a1fa41f64c358c920ef456a4c338aee15fc4e64c3180b2077c0ab4c2f80be193c1414b1d963a13c2611c05504fd304e49d8c23182530860078c20985b0c0c1414c2b893e12fa614c68f15b930766118c1c984f11fc4e64c25800e1f441544c238eaa1d6439c873b0d56003a610c0170032206260fc67d0dc530763aa87590e721cec3558c1b8032005c4224c1980be2a2a60bc019002e20aa60ac05f0a262a2a609c7550eb21ce439d86ab11d300644744c118b861bc2607c80b0b09303629f87d298170c0c3714c0988d626b41f74c078c0617fc22f83e0980b1c5c363861e980725ac32388c29803071c075814697ff1bf42674169853a05a414d4bfd874a20344ce4bfb86220d441cc4bf9928614544414bf397e6250a5fbc8450a0620ba5fac8910a2a25c25f9c4fb127d2fc6475851710f12fbe4488517126d26ee5f789bb10fd2fbe27f8517110d2fb652688890a2e24ba526c5150a2221fa4d3c4e909d61c741fa49258ba61c1a490c91d05a21184269491d88be134a48cc70b0bf209a440f406780ce035a48ac5770af61fdc3c9879f0f2e24462e486f0921b1d343a385590ad61c9c57149098dfa1342483c70509a52406449822d1151188e31186f50c4d23a600b883691370ebc26947c1967a266c3e08ae30d2e08da3c8c5110f21006e430801a90fb21b444d4845906621f241fc843108920de42c890c905f2174417482d90d220b2415c8371055209e4328826903f21c440f481b9076206a40cc83f1031205e426881691a31cec5f648b788e62932223c855088d2036429880c8fb301043ec43b180a20ec21d2c84707491db617c876c9093013c4d343f788e60fda1f9c47307e50fd623983f4902b215440a43ef88d60fba1f6c46b07d90fae23583ea87df0ea41f743ed87520fb21f5c3a907d5111e424844680330064223400f801e111a00bc017088d006e48a801a9137248400d487d90fa006a422c8e9003520be488801a905b247400d482b9136006a413c9190035207e492801a903722dc00d481991a2006a40bc90100352056484801a901b241c00d47d9908a006a220c44100350ec61d8801a874b0e9400d43b38766006a21bc43700350ebe1d7801a876b0ed400d47978fb21e5a3ebc7d90fad1f363ec87cc8f8b1f643e247bf8fb21efa3dbc7d90f6d10ce4068432800f203400347e1901a1f823fac8270fe920464158810894f20ac25347c990561f223e1c82b0f851ebe41587ae8f5720ac3d547e990561fa23d1c82f0f451fbe41787ee8f1b20bc3c64813905e207a401c82f10051f7641787dc8ffb20b43fe409d905a0272404c82d10111f9641687e48b9f20642e74811902a173a3ffc81b0b9d1ff640885ce8feb205c2e747a39026173a253c7fd094d1e7e3ff84a688671fd4219409d8f3e02723cac7a30139001e3ca80068f2f1e5c003476d8eda19c43684a17869e285a546c00f15192d0e0838b4296270eb458947f18a0a1fc2574c4f715d127461da89d080c7010c03149858a0e261258cc50f16312d3638b8b4c8c0319543004bed8956153252dc52914b52e163178a52949b0ec452649ed869627b212dc04704b509660238258825b011409644a78756129a2e7c3ad0b9d0f261d383c88d8b11bc362458788da161a2c2c46d0b090f2e1d383ca878f0e9c1e34061808601821f7c04907dd0fb602483ec87d701241f5448988d21222097c045025d105602584148fdb11dc3f643e1875e0f8203dc04b00f501de025807680f3012c03c449388e2124a24ac471092912462388490828701340a14147809a051a0a0c04d028105160268144934f0bbc4d3426f809e09ba367c4770d9d09b6027826c84e3013c1384987970a261a2cdc4750b350f8e1d783e28d9b11dc36646d188ee) (ReplayFast.packedGroup 6 0x1b0c3ca81531516266c07081290f46302438685de93af143c4b7878312fa1c2c04986c09013143c5d38365115a041c193822d043a08ac10d8a8f11c6253448f886b0b3e31846188c810f0e161c02ac5df102201543fb878b0f2e1f6c24f83c9158901562878811126a31844ba86610d72015436e86e10a8219f423c83cf011611922efc7a707721ccc3fb45878a1e041c6188327045a25d410e822b129a247c435870f0e1a177c40885871269177e58586c28b0f1c3c3868a6f12ce25e410d8adb150901562878c8110221d6c4a687331836177c456849b13ae157c0ed8055079216ac3ed88090b0d307622986e298371cfc16b886d129e253439986b90bbe1b7424c849b0cfa259c2c9854d030a2b2c4d780b094df1ba438684c112f20edc2e88a6e9617302460c48e998c6321434687ee81ef143c07b812702a1216641286c48feb1a3433f85e50fee1e5c24f80f7098115064a78019001e005c43e4091812222143fa8540900f03fc19245418eb2216449d8a8f11b21a9c35586a312b208b4191832706ca03cc4518c6b03560e7c2a083a28feb19343c08a8f11b2201c3c289570a2a1d5c37d87390e7604144748327043608b44ac87f50c0923a607980ff158e228a403c95f0e16322454788d91272242c42b867d0d4e1aac3518959020a08b429a83270bd203d408185c90f0a266c4ab8c8f19420c1c3ca47f5876e0f3c585892a820b24ec4744091812204144418c1d151e21da3e7c73b0e72220c0078c1a820b024408247b384a2184a307c70f148904166548107020915061a9808116c50416385850f0c9a1cc463e8c890126314c40187a10f4e203c2a0850f0c9a1c2c6448c5310061cc463e80930f42316c630810506ea1d6433e87fb18750416287870b0c9a200c3988c53191231f404987a118b6183c63081db0f660414403818119161f3c3b183610d6e0aa410e8abe8a831fd41ba87590cfa15043fdc2fd073d1fd662d8c7d0eca1d8c3fa85850d6e126c63d454198a61e9c3fd87a118b61cc437186dd192a122435b8aa10fde15043dc4cab87460e7c1bf83529953125c3aa4ca7845a0c9a10fc21f0bd132963918b22993707645c6c1bb02a102460488c9b0f0a2224385864d191e32243988b8d01e62a3c085887710e606ac0d28087011605e43068c1b0eae2204418887b0cfa1a9c650888b17520c1c64287a09837220c39c873b18352e3664d878511121c2c5c4864d191e3224440883110f63184547832710ee086c5d4821d04561a9c51c83b70982131424f855b0f1a1e5c3fb87a10d6e2e32651c1dd0b6132863718c3b090e1e8264fc7f5097e32763d1856e99371e044484c9980be09fa64bc54f0b5515e62bc85aa95471e045514c95889a112c2624c9387660ed43834c918fee1e2c3cb87db190f24441e44c8388d211b42d74c8188fe156c371845309892046180805f09020a0417286e08bbf0c046308c5b09821e8c02a86f1060220442ef405580aa00a4141481184a6082c13e45df8bbe19a433286dc8bbf0c043c58ae30fb6204437086dd0902177c1e4481186021af417288110bc609f263fc78112a131ee3d187ee902711fc2ad85a8900f001400183b88f4712fc22884c08adf1e4c403856e844f1fd404e87a51002202c2c2849b139e12fc228856e8127143c385805902ae02f405d809318a6193437182810dc20a0c33186bb040e316c39887a318ee204c643878d0052089c26284570d3931de3e3825a8f47081c24f84c10de2096c2f287a30f8d155e0cc84be8a8312740be85570fea150263ac7f50b0931ce1ba8bd298b70eac1d384c08c1f143c0ab80551542314c04e87db0f421934398870b0c1e31dc5748c75139d02460488107092e2a3c193822d0f022bb647289770ffb1a9c3ab43b98c9a143c6308bd718a61e843ca86c30f1a1fa402f8a9509021014201849f02520ee41f78c7b0de1024604881070a1e1ff4618878511e91ff6287870b0ffa200e3988c79037a05423fec50f0e16314c3988c7d064a0c9c5eb8365043a08ac11686c119122bb455086c28feb127429b84be820b183c07b8105191a1e32307cc611905024663980908183077c060460d893a153c204c5770a810246287870b0e62041c192832706ca0874115822d17ae314c20486c10126024402c815302ae02ec05e87bb0de212fc260860d08a2194420182810c1e096c3e388030f4610c42b747bb8936127c3d6c7ad025d1836287870b0de212fc260845107921f6c3ef88050ade10c429b87fd0ec218ec30682808d83314c3988bd718fa1b045508151037a322436141bd8e6206f462d46c3813a1e843ed878d093e12fc260845107911b063988bd718fa31e40f187b90f761ef41bb899b0ec6127c36186c10fea1bc263cc1b103661d923dcc7b903c51026287870b020e314c3988bd7064e08b4115821d18fa323c61884091542322463c4c7b8b961fba204c1070a1e1c2c6188c8f0e622f5c193822d0456087410d8a8f18fa32242048c7b15d931f6237846d0ec12f5e1d58bd698f7011454a884a95db31843d0878d093e12fc2ad85a30fde1adc3b0440987f231ec63f859f0e161d6c3ab8a390df61bf4379873b076e17fc4e784c50ca610242d18aed0ec21aec4b24c7398e631f2060c059060e121c0604c7782a2055c6308c3100aa1e843d287dd1906))) (q (q (ReplayFast.packedGroup 6 0xd1a6bec13113b135ee09c87210a3a271a6bcc317073135de2b283710d161d326bac371100d359e3928a7a9a6b1c5c6b345598ab234d2501c3510622280a2a9c5530aee16a2534c71f14d135ce2678d7181e60c9a6b7cb3d0fb60f1a6b6c371149535ae1b883229ad3311426a4d678d960e043ba4a0d869e28326b2c34f026a05d26b1c177038205ca6b0c2db0b6216ac05f81bf0f29357e3e487949abb03e44cd4d5b816e10126acc2dd05b2184a6abc0f906493556111899a9aa7042c4e7c3bd139d354611685ec9a9f07d40f380b0817302dc05c86e28fdb07cc5bf41c586fe1c6c1ce839b038a1fb26a6c1d502a1352e01183ca997f0fc465f4d49817202d42d74d47840e0c8a6a2c7270d121d1a6a1c10301ea1e326a0c0a300f134fe0ef81549a5b34b41924d3d8436180a69dc107195934e637b84d09a6f154469ac7290e9134ce3a4874708ae15445714d31824a0d12697c6eb0bcd34b607984ce9a571e843c68bb581ea0c92529c68b045a294a0e2c1c1038a2ed2686c1f503ce2d8c6864d298c8608b413e4d278b021c4c35d87609a2f18dc68b4d258d7e1adc4e64d23805a00e414f4d21890218d451e4d1f847e021c16a8675859a19d415a4d1d84a2185a68dc05d090a1eba68cc6351a2f1af437047af8c6a0fa4201412d89461ebc0964d158c5a1c4435d8b0097d318b45f44b038e261aec5814d138dd61d12688c3b70bcd2ed65da83429a1f0c6c38f826906913436565839a99971d5c37d85fe9687145c32583bd1686088c56286ef093a332a685c4810b5d342627684e7039e050607281409a0f2f4c3758610966313a42768b310e0a07445db4cff8e5a33fa682c49b09b131be33f8c6e9a0712a42664d018d762f4c3b3872d186533fe39789cc99fb0eec1ff4cfb8dde184267cc5d70e0d33de08d84d1006205ca67ac72f0ec133ce1ea8a5c984f121c6134cf185fa1b82557c0ff155d310e2a7855b188533be1f4861099db1e5c3f14ceb8902193c3704ce98d1e1b72673c73b0ea933960fa83170745338e1818c2e99c3041c6534cdf847a09142214cdd8ba2189266dc705099d336629484d099af1cac47d4cd585ea0bdc3ba4cd38dd2126c24f86150f1a33463f383ea999f08d41934ccd8daa0ffa665c7f50bcd33261f587e915c526b6309861104ae26b41f54cc783820502535c7050df229aa662c4cf198700ec1f14c4f81fe2962534c34d16c60d041a1826b14d11a1e3438c4e998312842518996997f1c8409c89c6997b0c6c18e83ae933b04ac094899c99770f4c301870109a132e62bd85a88d931b243ba4cb78e2615ec3b04c518e2613646288760996b0bdc1364cb38bce1bbc25e4cb18d261d1a657c13d0962282a3d1c7830f4532b62848b10995715a45f149af862a26ba64dc49f0981313e2e38c4e992b02040d5499587de100a003c0630e56001c442887b106222041b38b0d064628243a380fd021a2652645c2e505ba09f2642c5c70bcd2a8654a81af15413206377861498f72b8c2e4899a98d71c7c2ec82690c41024e049839898770f141178ad4800f018c5d28857121624e461d83670e562a3c586832314121d1c07a8103043a115c003899b0fa22b8c29e835f06b60b7c1544c3b86ce306e39586810e8d2fae10e878c972b0d7c1ac81b703012c2e2ed867a8803017c2004adb8a2e24aa545c6b70ec51fce1cc8bb7159515b63f9856c94670dfc5194a6f80be100a51dc56713af1a443a2474388d211b42d446c187560e9c25e458788d211bc36d421f8b92087a2c1c67d0e862b0c30243b98ba2194c2ff40e181e6268a031c05510ea22fc0708062836b0dfc51640e18c56232431f8633118a231c2e88107174e0c9c1b1821b142622c2031c8bf10ea143c07088c9117a20e445d883b07721c2c3988c89020e2e9c0da806306c60d943ac88b111261aac3518c6b073e0e8c1ba83530eca2d8c0598226877332a445f40e1917e21d446487810f0a232c461810700c71c2c2878c8f191222d441c88bb18c22e9c193836300c6121c0ef81570b6228ec05b855b19421b8435b843310461a7411187f480c7143c630870b191e322439887a1013a1f541848c810fde1adc3708761090216943858c890a1e055c031815081231ad430840638f2a018c3d780030046273c09740558c9a03840488054812726bc5b14055911e257428780550e161cc40498379037a323c63c876512de05542b9858300be16ec4b3851f1269024e287870b19121cc44a68107174e0c9c04983650456087411683b90d810156447895d020e25f4436894f00aa06b454788e3159632aa02ac97d00aa0bf4655405592ba223c4be858700aa25bc54788e310da253c4eb8315073e0dfc47d49d797d62df202ac97d0a1e253448f886b190231846188a8f174e0c9c4718365043608ac10e822d00aa22b22c3c86d129e23ec1bf839f05fa161c0d68acb10132a3c471458791f60dfc38789670b0e25bc2c68b948f4716342de47358dda1ccc39a87a30fed038632680e08bbf0a0c1038280836b1c2c40140f784b60a02070c091111e2574287894d123e21ac0838ba7064e0d94115821d045a275c63080e103b2326c58c80f702a209ec4cd81b519022b8c39983610cd6199c36e40e18a1e041c5d38365064e08ac10e822d13ae30c4630894d123e21ac404830104f6) (ReplayFast.packedGroup 6 0x24fc49d8e8f8e4226e2746c3d30835371e38d8dc6963b1c7458e4e8b887a10fc21a81ff03e6250c2b289f49d131e14743c1f90b793a163c087789d071e046e34e8192b2041c4454e7f845a25ca0aec71f04d2343c0ae83409cfb22fc32389589cf70ef44754bbb9a2a31a41f38bba9cf30bb436848238866208c34e4e7385a20b3433e821b0bd12a7e11e86a9153d19067398641118939d63508e749cef1aac35180189ceb1aa400c4e738c86193c4984e718d1617b2737c3d5023a13426a1ce3f02a6350c3d04e6d834a06a4062808c9cd71a9c39d875696fb069c0408b7c8feb041c66787f5064d39a618383011865399e36a86bf0b6216a40ef8c329ccb1cbc2bb87610daa16a2731c7591cc30e5400343c18c9a017c617827f170a17b410f83010782397e3c68c769cbb0da43a34e5b893615ec38984d89cb30f7c4834e57933634ca72ac2f10599394e1b7835f06460aec3a34e518c8a0ef42858d889c9f021c16a4b778eca0b9c3b04b6580be23aa175c04b07460e7417580cd16c91ec62588b76825f1e943d8812e9c9b15843a64e4b845608744cd4e49869a0d0a723c58d0a4216ea722c6a90c09390e38085fc9c830d44037816c922b2f5c48a4e3f80b234fa64fcc5b193d334e1d58cd299930ea466447bb87561eea52bc72114ad36de2548db69c4b11cc23b86229c2315745a2491588da2452648c3a719211b0e62d86c2844f11b41134e0d80a2389264fc46d193d334e3778cd29ac3320c6b04dff874e37fa23dc46d08f534962378d24984f11a4613499d808a26725d1c46d17452046327881097fb1f645fe4c3388da30ca67dc71519f5277e1a589de999311b46644dc38e0238326b7c0111b8533961a58ce494a718dc5294d27874e35ba68fc00d1a3d33063978d26951b0eac66047bb808a1eea02ac27300a9070e6f981c294f329e45464a578a46295a6d0c6551b41272e00989ca9a2f0d2c7084b2b86d62caa5eec3011a2d2c0e3168b02855f1a841574ae186262f7219bc6f9066d18c63188ae09bcf19646f34ddb8cb2376a6f8c71b1be12b7e3908ade8c1b1cbc3064b8f8ba22e3a307c4f70c1d30260248c08923324645c54ae58e422b92701c7211c0529ae2908a6a980b175c6024c2191ae30826d6c04f1b591036028840c916f014445b43f780a20fda1fac05107e90abe11e82ae9c53254c0078e288123127424f8797012138f610a826e81231fac3fb83eb012138ee2e28631187d38e637a8c069c6f032c03d4e35819e01da719c3d309a138c6240863507fd38be24083fe97d70c94191810917d538b6050806f028e05d2715c3c1046a17aa714c9530032005c40f4e2788b2124a712c3f5091e16da711c6a30eb1388631a83e919f733ec26e4e1f8dea17fa709c2650e3e33726e0c3171b81298638f826506362a944e585d906f612a4530862897bb08fc5ee4dd38e4236fa4efc6570e3e09941f889df0c4a0c5c1878e12881713c420584ea93bf099432b8dd313bd33262bd8577199129e632c8a789ba71c0c37a82650cae374a70ec2850731386e39187569c3319642fe4a5f87a6196452f4e09823a2cb2672ce0919ca2d8a66ec65519b9385e34f87529c2b0dd462449a38b861bbc4d186028feb088c3fa43378e0a0cdc2784e138e06383a708c9ed04c20c3c708802f05350fce02883f29c23028c03c89ec9c1f2d8c5db80b09b4f369c03c829e9c1b1334267803b01ca0ed2705c57b1a151ece3d983409c130e6c1ce830f1a9d367e31a86bb1b3d381e2ec825f0c41272e00a89ca9c0b0f8c2694e03896204f42784483890616ba57dc6310b8a2bea700c483080937fe1dd83c1132d07361a281cd0681291e52384f09bfb1c943b04dfb824a2d4a337c6b5054e19ba6fcc031053137de3478233170937d618e81429be7013402783449be309841c283409bdf0a6c01782a093970c6c4e54ded847e0a8a552c31b154937ae38084d29bd312b407284d29903320426e4de780da0f5c20f4de58102069a6f1c36706c6238a6f0c2211335377e3498a4a9b7f03ac6df4dd39ba60d04150807316c5377635d8cb69bb701b46ecc2430545375e3928bd29bab0fc42104dd38096013c1504dd18d162e126e7c57f0ec937363458baa9b971c445f44dc3863a370a6e4c68b17a9370e5b18dc30161371e23b84750ee537162e2862d0c25370e09d83429b8301cc1514089822e02240d14dbf838e050a6dec621081618a26ddc1191b7314a426a4db78a32133a6dac58b0e7e1dda6d9c31b04d20d126d8c07b02e936be0b8802d02e936b630d83f49b570c6c1d84da9801600541254da78536033414f4da5821603fc4424da38e4a2ca2530ca610da12b9618e8ae49b431744121823b0762189260bc977126e2b644af440d881a0fca4fac8a1182d0cfe4fa833e9b3f0fa4389857b0c221bac3b046278e3a195c1f886269b3b017c28981569b371a9c51b4b5f88e611d423b871916be13c2573c46315cd365e00c8d96896712cc073854c9b33005c007811e96bb2d744664d97802e003c223831f192536560858ae89b272c3c3a24d91845a363e07a83269b1b1c9c34287469b170dbc4d44d898982361e37785e68feb17943fa849d0981361624085a898f7171c63d4d838dfa134a6c0c67d076e28442694d7f8d76184a1a3c351062e0c3c5b180b1026a)) (q (ReplayFast.packedGroup 6 0x1a43c281d511062fb40aa4787814a17146fb88d7062208fc739802b05310d76052847308ee09941a087030c5105065ef878712760294395814106ce220c53d8747023207cc4a3867d0d26235c188824117f60b3c0d28375054a05e41ae41418282250c052890510a2119c057843f0e560d9c60d874914f61d1c2b08551128e19f434987f711ae0c4412082cf056a08145868e8b81ea040c3cb4bdf8282250c59588a0828305044a9878317bd3a1e29384ee97bf05044a98e9311dd2156052847308ee3a323c3cb81114228240a0895308e211d42ae89430f063a1a0a0c741014a11c423a875b10aa1e1c751814103fe16e4290852b127e24a47458ead129505060a08bdf12753a362e886550c3d0506751875b0e8221543c38473015a11d475a8e8d12523ac44a58e8b127e12a474d84e90282133a746c0a508e611c432c8e8c9d6b3a8c3ad874110aa1e1c28c8525127e24a47458eb49d473acc4a34b49862229da50cc37114f521565a48b811142286442a888294332d2439280a508e211d40f985bd12862f5434988d706221fb242ac72516922e044508ea30e16029442a850f174e0dbc46b831114ee0e6c0ea81f906ea250c3b18bd50daa2862751cea301492d26052893b16923a8e1a588ee969323bc751893f1d66251c392847308ea1c8474d8b491372250c28d892909023ac44a586bb17a61b841ba82fd07353ad6758894a9d671c946a14ea38e4a3a8c4a58eb11a86251a758c0a51d5b195471288ee9d473a2c49486bb0e4a11c423a8cb7128614942db4e8b8d7618cc3858725014a13fc1f48e210c2e2f4c092825106ea23bc45ec34b067d029605288bc969311cc23b862b0c662d244a54e25814a22f41328e249caf02d42024d5d87d2136221ac6910e990296052872b1d5a3a8c052890510a2119c21e843f086a1d1c3488681161a0c8c50480f3043a08ac6ae89f5034a3a2c0fc8883128603d472b4d5d814a241442884670ab23572756c36701493aae0798b0c9d531a442b5874c9d4705e421e80ad031a0364052872b120a21441b38e53161a0d7c1ad8c1b0646009410482df85be3092741c35f05be0d6a731c72b1a870d9c53d4b1d84123092052c0a511dd1156239847508ee2c72052c94f120a214421e843f086a029437f86fd0de61c8c39b89530e1611541a68d43127e398c4a18bf30af631241ba837706f20d0c1a081250262094426d8e83196e2a3c250894b0d6e235c1348c271d5216bc2d489f51d33065c52c4e639d5a11526a1c47308ea3a6222ac94f014a1cdc4a9870b0df609cc21e80ad087e11c423a84351106322422a8c4f151e27d446b8e891286323c751818d1a8608147558327043608b44a386a70c0a17fc73183d30cba09a47484eab920a214423380f3020603d44cd8795035201f40604d438e6e254c3858dc7191e2a3c46b8435087a10fc62789f519121bcc37f86fb120a2144239846708ee2054754801d04a218a44a58c4704aa0dd41a481251c7e350c3ca82771b1f363c4cd4ea392861cdc4a988831b8e1c8c37986fd0df611cc23a847701b2380c49f8cb70d76252c30f8ea301e6041c49d84cf09a6104c2984ea3920a21442338ea3064d115622a894b014a3a441348251129e1cdc4a9870b1106371c64486f30dfa1bfc428847308ce10f421f847108ea10d46278a8f13ea235c7448943191e3aa4701893f0af631241ba8343024a039471f84df0c1e1e5449d87e9099e0fb41fc85309d5310fc05782b5087a02b40c68815010e3aa401c81a89d530b4c16686a705fa34a44a34455929e029439b89530e161bcc37e86ff04e611cc05780ad08ea182435d8c4706ea0d0c1a0825104de371400a820f128e050c2738a8f11ae1a9c6658a3908261972052c0a50e36254c754845511053aa638d89530e3e252c390893f129e0d34741c6bb0e62311c65b837512861e140d0c1ff073902964a78273087a10fc2388475086a3a0c4a98eab11060d3475889f51d1207cc4a18eb3151e03cc46b80a5127e31241ba83990eae0b2c0d540a588e610f405680a508ea380c09c8ea9031a05b429181a1005601ea759c32506c6235c193822d0ffa251a758ceab1106253c74189531d5a250c5f98a590e162414428847308ce0d9408580f902120c8c49d821d1af61e3449f8c89191e1e842bd8eaf890e07742d74ead929e11c423a878503fe16f2755c94f1d06254c22ac70b1912253c21e843f08e211d421a8c4f151e27d446b8e891286323c22a4ea39c9630c43ca44558c9a241442884670ffa251c1168d91064e041c0818ea31aa2087c1e08d271336115406087949ba70d046e9833e9abf0d340f983988aaf357c12d4195832a155a754c47308ea2eba753c47508ee1cdc38d877c9d4b1bb46344ea38cfa1a2c3ab894e842b08541364ea18646306c69980f51c9531de3c686bf18ed2c9e0ed8b269d3f049426f4e9d82620d125fcc22506552b463908ad097e72fcc5fc4e9b88e611d428c8e8e9d3304e42784e4f847e393a6d1c3711b453a5e11f803305a93a4623984770df61bcc3144dc788e611d427985030a1e3a425f9c47308ea13cc5f94b5f88e611d423b87090e161c343878953129623bc49f87791b8e2d7c37d83390c513a4e23a84771d252fce5d78bf289df07fc2774e95845a09fa6aecd5d15c53a4e1bf87789d23) (q (ReplayFast.packedGroup 6 0x236260cc64d0dce30644ac822d12a617a4765895c98331c344ad88f10a2a1934387895502921b942ee8e8512ba39bc495805f0902204460c840502060fbc3f387dd0796114c2b087449cdf2a140278dc784d62f7c0034b339aea22aa21fce93087e2ccc601c64d1aea254c4544b33887e3a4c599896b1806254a599c43f1d261c3459989730c8e254a599ce930a2a10fc233870f0c9a254c4b184a916663af44984b338c9a254c47b870f12c612a428d8caf1cde209c18d8b32887f3a4c21f8dc71d37313c4534dc78e1a35d46e388aa887f1c3c38681490e123a6c4b6896111ea17442548e350e0e0c7418d843f00353b5e1ef83d91dab111c769c01700320eba74dce930a2a1c3c3868e9b12ca12a475e89331da3146c75cc3671a593a6e749818f1b8f174476785150c9a1c3c3848b0d01e6371c2548ebd1d361c1a6e3c149125a14c402f84811b8e1012408c8111d723062767c3671d0d3a4e2338e931d0a3b364ba8647045a1c3c4b384a90dce329c07985eb076e134a765c67d146d3b2600b8019001e20b2749c4671d263a14763cc4f11593b1635289c89d7f1b1c4fe4e938e1e1c343848e8511f625e44b385d109521c1c18e831b1d2621f2742c7810ea9119e385814912e22fd44af84671d0a25f475f89771d8708b4760c36706453afe385897d1aea22bc4af870f12d212a42fc81491c6a24dc75ec05f0ca21c3c38684811022306420283b71d723aee07984d29d7330c46ce81d918113a16387896909521b9c5548a1f12ee134c11686471889119e385846712fa35d4457870f12d212a40a485f917161c24326895312ee174471a8707063a0c6c21f881e92a71b9c4a944678e163ae44bb822d0e122e2c2fc870f12d2119c49b892310de329c07a8e849d731c2c54787fd11c9119e25484670a361c1c657831b127e207a75bc5d50e0d3ad61ec86a90c0d115632984549d631dfc6a94ead8e1a256c753cce112e53a8e1ea84d49c6b12a41e986530a360fc4210841b1cde38d274dc8eb113a0c6c18e88171d270f7c08e84d29d232bdc2684e8d87b2134a743c6e50ca617444db8a3e9d0b2c8c1e04e77809a01442764e2b9c5623220e2c1c513f939d63728a7a9c5725d4670895c9c4b0134027833e9c1f28143aa4e0d8dd2255c0a0896a9c1306ec0aa4de781e6371e1db84d49b87086c6a74d99824a365e128850d86ea0cfa0a0c50d028135be028858d145a38345ac4d538e6e1d525b0cb61170e22c26a7c67d0bfd34f63ab893f099a1aac1f14855892e287c5ff895e85d712a442a40a5814a0baa4efc0a513bd27ae05289ea9a1b029473b4ce5814a39d25bec0a516f9024e0528092868f02941a34cc3814a3662651c0a51b2d315e0528d6e985b02947074bf3814a33925f6c0a51a192cc60528b3097bf02946a74a69814a29a23f9c0a50fe52d8e0528c56801f02940074017814a005a565c0a515950066052801896bf02945b149f1814a27c25acc0a516b128760528a1c942f029450b41c3814a070a4d8c0a51361269605289a48163029405849c3997a270a1e8c9a112ed01b603683d11ba92d0e3518e2892a708b44a7c68b0bd1252e45988f719c223c24a3cda11505250e01883e291df1954477493f899a00ec267493b814a27ac1c7813f067d24a626684cf141e330a482c67f139923be2e88da114f2369a2a2c5450e0d22861ca83910685220e07a879690ab146c4c14851844a30b240ac6430bd11e1e1db8ac488ef133c01d8cbc88eb0f4c26a447392c61a9c46d44718b5611342d744678bb21c0428d8a0b009a370a22ac6e9020e2b1419383b71a7905061de8ac4814b02940a0894f16be1c2c3c08952887b0fa4718435d8fd20faa057c73106b502961ae80a512a60dfc47740ad890e328a052c35d06ea05044a780a5120a21442398467087a02bc056847508ee1d6c238893f0712311c3908e03129621540c68e2504ca11544a3862b0cae3a4431481391252170c2ec88831c5620546278b43114224ec3aa811d07220692238c35d06ea02943c388ef188e252c38f8e2510aa195c4a389290282253c23a84711d1222843c28c4f1aa6220c743893a8f0f0d741ba8c4912850d760a0894f06ba2fb43c28bf3127e23bc3c38953014a0d2c38f8bdf12952fce1ae872111dd2fb637981410eaa253a5efc6bb0c66250c5f9857b196e1bac376861309b6094446bc125067d1e1e0a0894f08ea11dc742435d86ba23ba277c7970fd50fee0f98bfa86bb05044a780a508e611c423a8ea70696254c552835d129618cc35d83fb0dfe1bf4391834118d209446e28617128e13bc44187871c06139c62788151142379c7448533087f0f7c70443fb8282253c7538953014a0d2c1ae894b0d7618cc552847308e211d421f82511b8a184c30b89470b861bac3778c6909de220c6e387871c060cdc40a83430e0e379c09284a9125224ec0838ac507f6054a3c3c8830282253c2388475127e15ec4a18e89189e2282277c0a506960d744a58141129e3a9c4a98787127e15ec1f4894312521e1429584ee8f0f11cc23a8139066e392221fc141129e3a9c4a980a506960d744a586bb0c662a9423980af087e11c41a082b5063a20543c389471bce090c4948141129e235c17e86dd0dc219f424087530f0a250a46bc0a506960cfc0928141129e0a641cd839900a6) (ReplayFast.packedGroup 6 0x192c31f8930964f09941e08cdc95eb0edc5394a2184c202c20a0c70b1442257c083814115db0c941b3897c82831c2c510895f092e041c5c581b50bf21c3c4b4887113be24dc374832506c605045764a218e162e2c0da85f904ca1c241a5870f12d221c44ef8ae502921b94510897d06ce23bc530ca7b12ed28860da870b17160d2c38789690bf209943848a210df61bfc39c8341068a21541bd84e50da218a2510c70b0e1e25a443885f9171606d44ef89370e120524132834b15ca23bc4bb864517ea25c43738481189e22bc5f9893b0eae19f42f385e9076e086c5968299023a014c40f840307ce2982408c4b10e0d0f0618e8daa836b1c2c38481b511961c3438788c7118222cc1bf83c10f0616346da8a2d09921de463686ff0e6e1b2c5d988c9134a0d9c3d18477864a041c45f43c1836a0f0440888bf08ee23144a5c6e51a8520460da88c3164e0f0223bc1b50e1a231c38788c1078235d444981491c6a0f041b381b51172230c28a870f0e1a22d445d81490902192c19280f31412306c2b0855115c6115659687e9076e10fe1f783fe878306d438588cb1b8e23220dac43f08ee1e0c22a81b506fe0e045c188430b1a26942dd8519129506d621f84770f0611540da870b02921b9438683c11022163451687790dfe350c4b988f70d962ecc57a48118e1e258c670895487831e0c3848db502920f042c68a2d095214643bc873d17b639dc5ff81f91022330a1e0c70f0e1a1e0c3848db51706216c487896512c613241168467194e03fc07a88a503f228841e0892c90231bf42c687830a321e8c65686cb1349132639e8ebe88ef115421f870b12ee11dc385845512ee33844af44778e161c3c4b4851908ed0f0634583c088ef191c1168ca70dce03cc6b44455887e11543c184770e7a1cfc264877106fe0e0c1c08843189602c44d2848d0b79132621f8455099211dc39f873d0dfe1c340da870b0e122e942d987830b1a1de44ad88f1020a1b2c5d98811134a16f22d9c5191dae340a264c1b50e1e115423b83670e7e1cf437e843f029216cc4aa8107177a13222d9ced715f111de21f8455036a052423b84b50b660dfc1c0884315eb269400345b3836a10fc22a8477020e2ef425a870f0f06052451684c9914a07e400344778e1211dc1bf8b8311e212a459944778e1e1c343c1870b0e1228b43bb87751706259423b89550b221b2c1ec8af50b662c3407980ff09a613244524af5899a2bd43828bb3134932b627385b709160fd2599c5191cee1e0c5168381134a2f6a264c70509922ecc0588083810606aa57ac5c1099a12343828bb3016128862928a2088ab06d421f870b08aa2bd4385870f12d2146437e8eb888ab10fc0da870b08aa2bd65d2895e88ab1c2c38789690bf217445c5870909521464383831d0636207c1b383df1d2106d621f8709036a11543c1870d0e1e3ac447d897912ce21b41bf858d145a36d43bc873d0d9615044d28e2b0f47146457a4455887e06d438589770e1e08b44b48455157e257a22ac4a90a3235ca0dac7090e1a1c3c22a8783036a1bfc39b873d0e7e23ec4bc896710da15041bf858d0ef21b2c4d288110f45254e1b288ac9023123422d84590162285409f8619069111de3c1870f0e1a1c245c1896506fe27f46da86c708cd06d63c1870f1d6223ec0da896688cf003c00b8019105d1156387870b0e1221c45c585f912d225f42e8878515521154654895e88ab12a428c870708ee340a21fc6e9087e041c40884551a762ef4453445588ce204421f8107195a1c3421f84551d4e115421f81071666254c22ac46708aa25bc6e3c7811aa5306600b800f0032006a22ac467102210fc0838455183232b639b8a591159306674288ad0fe31fc449a4455887e204422a870d0dd20404455445588aa10fa408c43f174a2042593c1070dd232b2408c43f020e119c4088b270e6e2cca593c43f10222c9c25a8eac964f204421f8107164e2cce6538974964f20444a9c4670f0210fc083870f0e12329c4b188f706fe27f43bb86c70b260c9c5b087590d56343400b800f104d2046233843f096a1c3c3868149164e1cdc4b788fb12f2259c4a989350e1a143c083870f1021254e4368952964f119c5938e8512dd2c9e233843f0a1e041c387870d16662c9c74288111269300e1128ce296671c344bc878113b623841128abe964f119c21f84b50e1e052474288fb12ce21b4542826b17be0152233c43f020e1c2c2338809994e25da233c43f0e1625c428781070e1e1c342338811126d119e2fc84558ba2143c22a443f8e160524233843f0dfe1cdc39e873f101223c44ae81051aea0dfc4518bb306ce1b945478323000e1d1c46c821b03ce19f45658a9c92a7371c542480988ce10fc39b870d10122c9c4a98c0308ce10fc39b88091d8d2c9e599897892a7119c21f873d0e7e3b5c404873712a63a8474d49538e1e25bc4b388ad0a2a2c9c029805f126a194c28d8dd49013202421f8ebd12a63b0c4b549538dfa3064387864d12a63b444b14ebd9012119c21f87371d992026233843f0e7a1cfc76b87370dfa1bec74988089d433b3c37e8c189d271bf475d8b0c9cdf003c1234c198a2a1b9475e884b11fe249c58683671d41202676b854109a6047408a887d153e202221fc467087e255c60c88a31aea03fc4ae8ca7064a1e044ac836d13b6))))) (q (q (q (ReplayFast.packedGroup 6 0xdfc1a68e25038924666e381009023003c00c8d5290133b5c7228466828317440a086a1009e09a430283df138620ba3bfc58d0efe13a402889b11c8d155e02385568ee312a452e85d1027235ec27583c10e0e1dc42678d0f1ba90406387870b00da2e2c448887112d204e408086e7869a35bc13589ee82031c2c03688910e1e25a45c5813910e21c241a681011196099474d8ea115ca0d145af831b00de3904373881e82031c2c03688910e1e25a44048523126e14744af8811020225da408c70b00da2244387896917160d34404851d12be148c49b852109e61744408485186ce2f22408c6510e1625c403688910e1e25a45c581390e1212046e18a8f076e2394408899912f9204624b86a70c0a08f4122881f063a2042404cb8b0e1601b4448834d0e1e25a409c887102ea20244658ea100de2d7a404c70b00da22445c5834d0e1e25a409c817101e620245c5870b00da2244387896902720d346d78171155629ac139817510e239cc03d80cd0e1601b44488b8b069a1c3c4b481391b5e05c448c895f02ea014c438885111ca2cc453b897c94d70d341be8a6b176d2cc63c28b6290a3193442849198e161c3c4b48b8b02721c246bd8113078224641a24aab81e61c2c03688910e1e25a45c581390e120d3459883c1068a24640888aaa92ff0d3c132897f19ba0f041a24ea1869e099419f4a5d87be297274dc265068d0b162cb80b080ff1a5403f82c49d2309941a382a09ce717443298a85162a01c417b80b09c6b07ec0f58163016209ac19f4e2b87be383612286049bab044c1d84dc38dd21014260805301e605b26b7c1fb03d602c2080c22d0201284e1208a12945314745144d53802e21126a6c17102ee04dc03780b09a77003c00b8019104d34d636588b6995304e4290858d09d213ac37e8d6e987f1a9c3024bb18e7e3b5a5accdf316b2285a492c9251dad29e653c84f50a0a24b253cc95509f224aa032c06502ed27c603880b092ff01a41a78265067e0d1473b8d2313e205b24a3c65514f11b9e01c829882031b9c08045b38e7206d639d8ed68203192461f406d8e1206d4036870d02021e0c2d984e311f216341bf834b0eee1de437f873d1a7516ce03681010f0606d438581490e12251c2c68b33176225fc38481b5020201b43c18149128e16345998ca911f61c2c5d886e5095216cc53d88f6995301b4758810097631e0c2c68b3317620d9c47d4bb18f0616345998bb1195223c25d8c7831aa62ec447d8371112d251e3c187091a6a2e0a080c70b1b86257c0da8b8b00da251c6a681009b871c2c0da8b8b00da251c5d38d4d90e20d945f988ae94c30d2c1328ae513be23ba4a3cb8b06961c242fc82650e1e25a457288710b3e1b94551893b12fa251c1b38a609a7737c43674d3584ca0dfc1a58b33067e0d042c88df4976314640fc8bda966709941bf834b17621dda2d9cb330e7a1cfc2d94c458e6e1dfc3b94adb8a1e2b6a45bc629116e188222ac64b07fd050636385d70c510406385870f12d201b457b8db680db06d4384814100da1c34080895b11f2041c192837f06962a9422a81c516fb0d9c4bc41c58f021cdc0e244558022002441641018e1e01b40a081b502921c24080896111ea09941bf834b067e2b9402689df125e23bc706410180da040422a897f974e23c222ac10100da05040da81490e1209941bf834b06820c744bf8ba70e1e1b94384895d12aa115453d88ef12b125fe38481b504ca05041bf834b06821bfc19f804d02021e0469a8777039e27ac05883a10196299c14c41018a2a1c3c0368141036a1ba43848c4511e2040469d88fa820301b438481b502821c3c28a8c4511e2210c37386e50f021cdc69a810106ea0e0c50e89eb14620d944ed889711ee2f7c040897f1ce60a945be817906c1040639b87811a6a210c5c186e90e121ddc2cb89eb01620e7c0fa8101112d3116132837f06960cfc1a08125009a1bfc0e287810ede041c4ca893b1a9a0e624cac36712cd1dbe1b3895c88ab2a1453d895880db0504372806d0e1a11544b98dc71a8625e222ac06d0e1a05044b685151b8e25e427183670ede24cc4a4891b09ae05243728b6b09020c940798c1b08aa34ca494c36d0649138e386870f12c901b60a081b502921c246ea892911ea0994036834b15ca23bc271899512dd24a66ea8141036a1b944948995188a350c47b4c458caa17441b386e50646370c3a34995836a1c24132837f06960cfc1a0804d027e27ac1b38325064603cc10d8299120e00c465e4929828238d438481b502823754715851509ae1824132837f00da0d2c19f8aa515ca0d04092804d027e27ac5968c4509c6247c435887d126a25d400e8481064a03d4191821b04460a643cb80530fd62652271c34b04ca0dfc19f83410dfe01b425487810eee138c4944e778e0609943128def0781311659685150dce0e6c1cc878103aa25d40a880f3064231144834e2b8caa17445368e2b1c6b371c47d4e2b84ca0dfc1a58b27068137560a081b502921b94384870f170609941bf834b06820cfc37f8705063a32b40a18963039e1ddc3c08d4312cd36ae76b8e929ad31cf4492476f8952146c1e98e9080db0994254851b195e0fc432b86271cee139c3128c050b261dbc38185d9192601b40074407899e101c2694cad8caa17445368b270e0d2fd622883fe965b) (ReplayFast.packedGroup 6 0x1be40a04b758caa2dd20aec31b02b939060fd8e40953f175454f4ee18e423b8275ec59f1d7919061fc86409b5711846d5421585de085277dc64d10e939167228edb11bd3be607e83249def013409f80b0993b1cb439786ed1939315662a81549deb1c845434ef3802e20b2778c6a51841361e39c873b13e9177e3558c4a81ef177c07b4585901e161209dc13b030603c20c5c18b01e1130e6c384c29ddf11f45d14eed80de05da775c62907ce13724d8c52b136205c40bb813512313ba603d816c9dcf0ea41d686108aab15543a44ee58f5618e41f4875f0c2d2b5e1148ad69dc7389450b806f03fa05da577c71f15dd0f8601b83e0825f01140974ee1896204f42754edf85e6267a76ec05f125d327664e8b0e9db71a943ab4ccb8d4e332a76cc4a70de13b461e184c49d9f156c23f85b09d9b31844cb4ecb8ba617fa361c6ab0ead00860108107045a016402f821d0d853b1e11187ba9d871cbc2bb87649d7f0eac1d3890b158a21ea6cbc4511b2d3af628a8b8911093ae608d89d09a0f1aec6834eb18472097c14e4e579cae16ba756c8f31b3e23aa662ccc51a053a9e31f85ea960318bc58041a18a0e19140d04ea5821a333a64dc0fd19353a7e237846d0ecd39d61218e749d0f08fc11c883e9ceb08ec41f4e738af613e46c24e47923e1c945eb4e459842316446f4e3d87ae181a66ec6bb19b937566928cff0ec530ae07e8c2a87b714141ed4cf9845e33e26e1c325004e0f2a6dac1d51a1536ce37e873b1dae134a6d5c03707c513be27783ec94771c9451d8d2496f70f0c5bd8d9788ae17b26a9c6250c3e083c65a4ba181762e8267cc3c50bd5291e2588a4701e1337630986eb18d127664ec811b0761335675284da8f5718e41f487aa941b099438f86551b422832654c07507a619642104c978232133a530cd9f102d1eae74f8a60821f1eac0874c438932136261bc1bb09b530d66ab880881971c8409c817302e2032c0e14bdb8af6136a5d9cbff0ead2e8605f85ae97171fac1f54b838aee325a5a6c70507822b7a599cdf711c92c9e130829895a71cc43b14a63822e298a55dc78d0f8e0962531c1110035298626c86ed0dde1d946cb861491370ecc44d4a219c4a288419f4a5785de38f2516cd490505281e1d483ab121e15ec26c49f18abe36524f0c60f11b526961f4889c9297011402484de9233012c4f848518d4e2e7a307c57b0c1d120e0ee84829013392c19147a388d630da372c04500922d4c42d45f98b3613c21edc3bd045a0f6a271c71f1b650f6e2f581a1186a171c2e48c4283430ef45d08ad28203044408b882e81131ce467c406d8e1201b4386808909c617e444688f9020225b43c18ca882030224271870d11f201b444681390bf21b94384837f069a392471286ff0e0a0c7418d84c112b606844fb810105890686386808911f201b444684e302721c242fc837f1c921c1418e834d063613044ad86ff067e1b941378cd502031e044288978811301b408083db03421c2408083db01121e8c2c68783166502261ed808902021c3c036870910ea230409c858d0a4213a44f087050dfa0dfc50343db90120f6c47b8919129623ea1edc809123223ec1b388f5134a0f6c47849a5901204045c1806d10f2022445988430caa17445a68d6f06a2246447d86e50a3a12a452e8d4d0232044c44b883f06e226dc53148098f462464080806d0dca1c24404826506fe0d2c19f8e25027229844478d43111520263d189190112040403686e50e1221d446488c302720dfc1a68e491a1e1c1418e836709822f2445f47a392320224080870f00da1b94384888712ce23041a7826506fe0d044ca81410ee329ec4b142c594fa0b143bb44c1827214746bd8cf7076105063818265128e2c9a044c1410202022403681a1970621e429081ff17b50506080837f00da1c2c38780890f061c246da8141069a06820a0c78309920dfc13988871022163451687790dfe1b2c5d989a50f46001a044c9191716022447a88fb06ce0f6c0a088f087b71b945e4414186ce2e0c28e84a91a5902265c5810106fe0d3471284c1011204e419f86e704a2193419280f302da014c55d8280811304041bf8b8b069a389448c870f0e12259c0a086ff0e7a1cfc7248a690682119c0988a9703f609a421b808912aa0f6c74940898e1e2e0404488a482831c3c48c896712c213043728141179225520a0c70f1232259c37284c1020229ec4b185d112c20dfc5c5834d1c4a1c2474383f3064a03cc65888db06461d2410d85650282229440481f31abe06940c28aca898304041bf8b8b12321c3c38489950272392437f8b8b0e1e2464080837f069a38944ca8709027239243828a570dce18643b78b9b07320bf419f82510dd21934260827d045a0c844b58b1112e9186609c851d1af636bc1e044c182022e2c387891906fe0d3471289950e1204e4724870514ae1934373839905fa0cfc12887030dd21dc43b78b9b04fa0a0410d8225064213041db86050c0619f430c877d0b2e2b2c37183fd11a51dc628e877097172464036888f06ce2e2c66e8e751115337603688890dca3374080873f0e7a36aa5c5c06d1232223c1b388890dca29ec4458b8b19bb2f244424b8b8ba201b443c870f110e1c242548707063a0c6c192884501e60f7c2694aab8076180a535caf702d927be33e87589387)) (q (ReplayFast.packedGroup 6 0x26c64ff882c8da73c144da882d047a28d233acacb0162020433a89ae858f23e415b81f9031e167c4a4891b10d2219c64a81a513622d7c0bc888d058e2b2c1cf87850f0625e44bd8a770e4a2c341b3810306be0c8c10482de858f07e40d5808b034a061476482c712f21e1471142c783f221a40d581a5010e060c41681cb192a2d7c163834b118e022c4d8872b06ce001c6a78f24858f07e4043808b10d22cc41cc839d12f20c441868acb05960b1c3c188c7030a060c3698ec9105a3cd458549b1869a07e464a81ab16be021c6af83fb061a2b2c4d881351dd1353e4348b5f0636149c2928dd309260c8c463865d1d12086c73f89790baa353c3a34f2583f206ac04581a5192a13542dc8f85092625e41e98f249e2b021c78a4f8f8f0a1d626e9c34b04ba374a7c6c67d14953cd61b383230df61d047c687230e8e19f410d86050bfe087411582731292246c43384b712b60f4c32e44b7961a1d2422b806d1e6a12dc3324f8d92f23e344b9868b12f13e364b98e7f0e461bf43a28f63076e0c9c07984bb09a6256a7c5cc5907be29cc0074da7823206aa20ac3d307be09046d38311053226bc20a4ef384820c441a588690d4e39ac7278a9d01260b3c5ef82ad05563bca672cce5173d13be26d84d9025213ba7c4c1df00b216c405f82828ccb199437842df94121cac60d8bb50e8e1a442b6853d06be0b7c1ad4f359df23cd27c3c4f71e650a7e03a8657053d32560fb8c949e870d9c5d3872b00da28246c6874708ae15b42f08ecd8a721bc2284c63f020e142455f823504463d0c1e18c2b1d992b262e88ac893b301d428e834f0e4204e46bd89ff13b205ca797cd451e5e15545714e3d8cb238f2579c54715e53e1622e80c9092a1e142dd8e230a8e072c00b818c9b6301b439886f089db0c0418387a4896312c409984ec948736bc6d8466b9ec20094521835b0ec619ac10480dd1849331e0ac80e5198d3e0e3828e609da70f541e68ed28d931cf43644f819d7219646548a6d04760ec24a9c36712a5277611989dc8493092410788b69eff0f4c79186049efb171431685e69ef70c6c10c4f79888e00640078017075e0ecc26647e18dee39823e5c25b078e1f843e54f778dfa1cec39c84d3123a003c1f14cd58e26335259bc70509322cdc1a24f758d7a095c30b4f7380ba3dc618382809edf089413e44e189c20fca69fc05b1a7d3db633e8e4e97871a4c1b9874c8ff31f7c3fc4af58af6137a408c67d0d46354457a881083730de41ad81b90ec9107e5e1841e9ed70afc3704f1d9a8a1d342b08ae28d6b1ad478e4f6984663d9e1b183229ecb37ac3024f638c7e39c27b0c37706b20b843b14f5f8d521a8400b4d0d8eb21d5439d8d0c9ebb10e422286ae9eb714646814f3786063cda7acc7610ece0b6c67f4f579a8a34ca6b4c73b031934d61318d349763134c6b48bb10e0d3d560e081429ea7083c109834090471b84371866310451c3e38783e90c721852704c1b11c113d4606f86f09d971a847654f4f8dfe1df25e2c31d17893d36104853d0fa53d2e2b984de960f2c1c6854f4984760a6a7a3c6f709a538c61d483a711fe38c448d4e9f95c61ca46994e55864a03d42104d55846a355268fc55b0a9e12ec74f42f39a3e0bcc3ba4d1f810e395468f42f3810e347c17982cc9e8b13c442e40c5835203140d24f43820e1fd46c44d139a2617a27a0c6eb10293cfe1e28996881713c420583f49e7b2374497896b04662b72768c55b1da1283e50786a514293cee3198612956b2ad43ab4f398d86398622380171cc13cde321822904f934162368d04971b06c45c64f358aaa265a487c93d121d34162358d0512793cce3878d04921f243c42d89cc9e5f159c7974f318e362a92797c69b0e9910d62b384348aab1ca42aa4f2d816e2c62795cc7d0e4a253274fcc7b0bd5316e74f8c5b0e161924113876487c311841f04f2988423c9e0868ed584620caa210c99b044229fa20dc0110012211203bc93f099a0f3476a402d87a6108420d80cf00ee00bc0168cba9e4b29ec4b94f2384360caa790c69b0d121fda78fcdab09a53c762e586109e3718d431b88b89e332ed47254f1784a2372a785cf0b099d3c5608e81aa9e27012402184029e23045408e801a9e1f14f42b64f0d9b561352785c4cd127e04541d74f098a6e128426c4eb987a619645008eb919753c1e133833e9d47046c7514f0587be046c26a4f038d7618d43084f01807a0eba032c11b00c93bfe68687569dfb012402386149dd71f344144ee392ce04e44474ea7874e0eb475389169cc3003c00c8c9289870f0c34684c2950f099438f834f0df61bfc54388b68123126c0484e5b8e3e3982729c72b1ca525fe38f897e8cdf1a0c3374b5989ea396a528c71b16b1215632b8a5090a308f442846e98e6e2152048c6e90121375674f8dd49ccf1adc7334c9d8e1e3baa010c043004119263928c9c87b719241ed42c58e320b12748c34f1dc51dfe290877e9cc30d2c7484e2584e639823f9ce250fe533763888cdc9a0f1c446834c7b875a31ea656c71f1959130625484c09c6b0d3471a497f8caa25fa49dc3931275388638a8e208cdf1ccc337400784e6001a5acc34f16b13a6e38f8e9a9cef1be473b4a518a4629424a3c5d1128d04ee18e813a8f4701243d14cf38a5233ca57dc71515f532fe28d8cbe8283) (ReplayFast.packedGroup 6 0x16944b247d780da1cc46448c8f17ce142465081df1e5916960f9835100ea148c0bb40af857225cc4c081db12f2065c45585a300da00a44a48867020e03f4086888d03e606940bc860d015e2de468f84bd078631ec2f48ca50de102be0bc8973064208cc73f88e1118e0fec1ba80ae83b715743458b3503b5168e2d1897a83b715747924197857226044b98d7712f2065c4ad81db12f61e047cb8ab88a131e5467889cc83b7141c085855f00da12fc24c8ad912662ba44b284c318c22c3c4a4891b10ce076c44685230a12075c0ee8fa51a4a169437087630db60b6c48245098b5615cc47c872116e1076e283810b0abe01b45878c2b03b62afc2848d5518ba1adc6b08762832f065c627888c85e73444539419786ca00a47ab896505e614a40cb8932890712042a98e730af6158c2d7848303ae34947ac86e0832f0ae44b984fb090235dc4bc8dc712f639cc2bd85af032e0c92179c2b9130200a44b98d7712f213545ff89e5076e2c8c2f6823311c21d5c35186ab1d910ae615c897905e62cac45542f3857225e4179895b0bba00a44a4891b0fae0f4c2698499104b01b450483670e563b042b0855118361bc4219820b0b9d1f5e15c897905e617740148949123621a4433893316d61204288885914120d9c39585610aa2306c69987f70fde1f7c3f487d71b8610141ff83ef104a0b5c5ef81a502f23a0a412c82506ce306c61f86e10d8a2a041bc875f1a921e8261fc0b7061209ec76048598d261b8c36d82ff06de3ba460d8a4b0e9a15843f788588f37090461f42b980520bcc4ad8e8d0ffa23843cd88ab1b8e25ec62c8b231db63e2c7648e6d14e605e41e9893316d60d8c398848106460d7c15c86e29f0b35bc0b189f6995314a4654479b80520bcc4ad8e8d0ffa23841b68f85118e17744a4891b10d2219c6278323064a223410d8025044203e47c8879713362cf44998b6b0fc61e6c24085111f261b8c17f83050f2a01840eb8405131a0f2a7c9c949123619f434186950ea22b8c3c0855312f53e1601482f312b63a3454787fd11c13a3637e8e8d1a9d3bce54788e09363316473587fd1dae360a179c9b1118e2b044558029151e23841798c590d4e39ac3fe87591d921bfc379808b035606a41c88395152e0d0c47c49b191f226c456088ab06c626644708ef312f126c64d88f3f974e22325b6c10d064926c601484b5158222ac2cf835116da26c447c4ccb834a0e640e389ea96db2b0445581f30052141c029807500d201bc4998b6b090210141db83bf03562db44bc8ccb1a9e1ff40464ccb8d4a3b6c51c86fb052e17f25b6c5071292246c43488670aba2d2461588e106de28ee2108f2e936326c40f9886902da05dc09a852d13d619645b649b190d21c8409c8e4113fe27dc6b78c5702da01a4416482380ea0d441514029805219344638f9d130209047c2895b0c56332c179c99912f100a67ce8f8512b603cc01482f3118e2c3419389791cfe125c3fe42f381e63e4c014897b1f0a256c28380f305e6259424d8b1112f2168e24b8e8485e700a44bd8f851f3a168c4ad831112f61c640798b0d064e25e410d8781092e1d6471182f30d56048476485930965168e0798b0d12f20c443c087ec80533e144ad850701e631847ce82b71f463e842bd89650b463b3c51d80290b62157c455882312e60c9c73f88f9118e01b40798c611292246c433834b191226c444681570fea328454ec0b7132126c609c8111022e1c844d8482392f20adc4a4891b0bba1ff435388231a9e0bf45668a9c80533e14036895b0a0e3e8c2d18ecf1f4203cc63089491236219c24084870b4213146158c89184e1e543ef8cf1079200a41934cf19aaa318a51dc99912b5168e7d08fa31f0a256c28380f318c23e7448d886910ce07542d28f3f03be168c53b8a3b19e1168e79f81df02923e144ad850700da03cc7d085a3098a16940ea8fa318c23e7415b89491236219c02a8c891322328437084531ccd3cfe7c2895b0a0e01b40798fa10b4613141db8c2b0b4a3e8c6308f9d1292246c433888d1f4e22ac08b8111105a32245048205173225e405d885119421b844b9866308a63cfa7d3c0f314b13e867d18f8500da256c28380f318c23e7415b89491236219c4098fa103aa3e940ef8487174222342d4855d1046329c463806d0e621d941ba8bfa9f4b34943b08f59161e169c3704fa19f0a256c283806d10263e8c0798c611292246c43385ab0b5e157424389791f42349433e8e1b0ec13e8e0368c8e9f43204c7cfcd251eb21b727cec8e11f3703cc5534b518aba2d425a3c55d168d3e661a588f896af148c5ab4f978eaa1d646a786ab06c623827cac30119d53e160798f85111a04647c9ca5911553e462948eb89f0b03cc192836506ce0d8c455897911c20c9c08e8115105a3e144638e7f18b239ac76b88509f0b1454193821b064a0d8c470836712f20d9445588f9062221a4779825d069628ac14d80530cb6055c03981d516be0e625fcc36d17f12db67a482a304862db44164dd980d237627a4c25d1e913d5e2548f358a3a133a76cc06d1db139567ab8e551dab040c76a4f258d16364a774c7290aa21d12744c8e119630da46584aad92da1e145568dd38eaa353e39d87391d9132562b48dcc86e70dcc5254b318e820152585c3a3073a0df44f54a358ad22ba250cc72b1431))) (q (q (ReplayFast.packedGroup 6 0xd8c40c806d0716083402882c687171d543ac8e230e761aac22340518ae601440278013001201340088785071a006c1a4857b0e0a3d12025c7310082210c025820d069620ec009800900220c940798323151e08b440c89b110c90836028804f009a0d1419f87030dfe0dd4106875717a61db43148868841b013402783450dfe1d52025c843009a004c0088009106e02ec025820d10660c94079810b02da07cc415420d802600440048ba7106d02ee009834d174e106a020c86d0176210c027804d071620b419f837506fe21c41b3885d0e56012c0098009009a0044020888d02da05d40798a8110c2149c41b849b0aaa1d242b3836700da1cac42388531b620d647b0820d0cda29243a382bb0f3122360098009002207fc540801a90cf012c02684f309f605d40ff886080830d9c036872b108e0104009841b064a2d1407f810301ea0d641ad81b91e9a3b02416c70506ce210c05480a7013e211c429804100260d2c1a6883b08360c9407980ff0206041c4e98ec1151e34b4116821d10ca134c1e985310b3e0b7a1c5c86d06ce1cac421804f002600240268011069237cc1ba838b069a106c19280f301fe271441540bb90da01b44218051009e01344168833069a0d1419f870506ea0dfc05d84f0905b004c0088009105a2e9441b482d86ce210c02880130012013400889c71af612a427985190a36106c278801b109a15cc5798d75064a20ac0798db503491f5e1b78e548f1f077c2d742c780a2013c0268c690eca1d8443483750d661c7c3148703069102ee4388573167d02be00c82b4814b039c5794029805203cc3c7832480530b1c014834d11f100a6057802912da1e1416381ff017605dc05281708da72ffc3aa40af91f225e405788c70f1e00a44b682c703fe0d345f0897b1ace25cc4a4895b12f200a44b682c7069a07fc5f0897b0e4a1e3c05d806d1236219c4b2867d0d261f5c470831b047a1b4c5cf8325064634b41e9866b01e61bdc32e83751d2102be47c80a11292256c3c780bb005225b416381ff10d20d345af81351b5e05c4089882d13e60c6c5218e490dee02bc4464949929225e2463c86913d62b2c4638b4b11c125963c7899292931cac744878f005225b416381ff1292246c43488671692231c455c96504560c8a3c7cb7d005225b43c28f96817702ec3c780bb005225b43c28b7c81770b1c014896d0a4e256c4c089790f0a0c94079810b017622aa4c0c2c7005225b4293895b16da07fc4a4891b10d2219c4c088e11692259446349819df228ea4b2c72b1d821d1c10e84b68d8b3bac3624933864a043407e8a3a90b3156460d88588faf0b1c014896d0a4e3c144da882c882b1cac65842c7858e1f5c4ad84151f32231a446c98312e51f5e44681070fae2592163c88d058e256c083893312cb2c344bc4933858e256c3ebc02912da1e143eb490586e232aa163c2c7118e105620a89791de600a455644158e822df45a5841490b33aa461a8ae2882b2234395832501fe040c25a802900da252448d88671d821d1c3a48c1b0d2215b429c86f104160b7a163c2c7082a1e3e7cb8b7c882b0b1c4468869064a03fc4558bf311f10b1e446802912da1e145be82c7100e22aa163c78f005225b43c2897916fa1e0c4bd8d6712e61c9443481f90e8e19f434988e104820c4404982c71c9e0b3c08a8849105a10545cf478f805225b4434895b0f1e1e143c1897912f62f3c45581f916922384414c36f1bbd1e3e4ad878f12f21f5e7cb8f3e8f1f2e9444645a580ea04e45ab89f71add130e38d873706fe1e043bb442989f62f6a15cc34d07320bf4565813502da2c1419f41b38e6219aa0cbc487060e1b8a05dcab71ba502be2ee88c71cfe0c8a014c029015e13cc27d850712ca289c4ad40af832e02ec4bc80af12b619f451b84c2832f02bc4ad80bb12f20ae44c089730052065c2f683b714e6241c26986f70dfa168c7b488e0832f02ec4bc80af12b601b415c8981032e22ac4b980291292246c433821b046639fc11a822311c2231c6e3831112f62bc46a787570d463b2429a8a73076e10a42f387311912323c23f86ef036632846ad899081770ae44b980bb1d820c843958a7a81772c344bc80bb1b8e25ea05dc0af12b602ec15c8981032e22ac4b980290eb6130c21483b714e6241c26986f70dfa168c4708233064d168e79c86a30ead130e0cb88ab057225cc014859f0cfa1a3c4708bb30eae1bfc37e86f31a9e1cec269808b079a06ac0d483f503e6079c0c68a97148e14c2214c06d1292246c4338d510bda32142f388c7046608d411186eb0dde23840d98481080a1b8c36d80b705ba30cc6858c79132106ce036891b10ce24cc58f89650af6288c277837507f6223205dc0af12b601b415c898112e600a44a48867089211fc34686e30db60b7405d85611b2e11444bc82331cfe353c47087570d463b244f28dc712f6323c4c880b7174210142bd89330a36259205dc2b912e61a344c0847f0dc61b6c16e8429015e256c014894910ce16a42d881b301761e9c41486c50af6259460484a9144e134c28d83b707fe24ca057c2b9130225cc05785a30ab6130a2d1c2b912e626040ed89790b4602bc1938223046a31844a4891b10ce16946c48c9b0f1d16960cb88ab057225cc73f88c7130200a44a4891b10ce0ef42f285e3126636c43eb849b111a) (ReplayFast.packedGroup 6 0x25ac353822b043a086c03681490a1e089c35d80bb169218140de87bb0f0d2bf65b188f5151e23744b7822d12d61a9c10d832506ca229c4d78a0d0c9a2da444482270d762bf41dc8edc844f2e24444832506ca01b464487310c9a217c4a087610ec60de40108f71044d2d8e47a8a8f11ba25bc116896b0d4e086c1928365114e26bc506806d19121cc4326885f04a209d413b8b6306f22bf43b086e116d222245c48b19017a089a5b4c34d1abe0cfc09a8a1495fb1acc35d85d101760ee457e4b6397a61d8c2e880bb07721acc57ec41b0c0a24bc5cd83e715f92d7e086810b01fa309460683609693193452288dd020e2a544978abf043608b44b586a7077129161818f6e858725bc55189571186291444488f5174e0656444806d1712041c161815102a6065405a8c7900da217c4a08c4f19121ee2161c34b00da041c42f812513ee313c6448363037a229c46e8a3b06220e641ba8a0d0166316a0cac91312821bb40ca8648857b0b0c15e86dc948b23d44b78aa310920d444ab806d148a25844c3849b166a24bc03a89a3167e0a8432c896b0b8a36c259fc351071e27ac509c135067d268e0368351148a258459a892f00ea126c35d863312de09441308dcb0c26337453b896b0b861bac2e5865917a6284c1ba88dd167e327c1b689a2967f0d44079810b02da229c09a89eb1abd268e194821b13452cd635d863307d234742864a4586a2169409c809f0e62311c63483750ae62b4419b833e9093255c42488f506a2050418d831d04ca21c400d886900d2175c14c823f166921265a48b3f00da21244b58a4511e92cd64b588dd0d1e3cf2522c35112ae217c48987090ba221c4059806f068a0a640928139043625844c38c8918c62dec5d18a4490930d4405d861f166a2d244248c070476006c47a813110992d2613288f4966b187c59a4b3f8c56192c4978b3580ea214c47a4b15869e246a585c13501612c165b4834081a30e7417481c101a202c23bdc3170ef52bbe1fc87a295d317441a44adf89521884383400980122c2a2d2c0090b490ae600482b8959700247c24ac98012332a33ac0090ce92ade0048ed2955b00247804a9180123e02543c00916912a160048f0a9507002475c489b8012226a0e2c009038921c6004887094ef00246b74a7180123532373c0090dcd0b1600482c490c3002443048538012214a426c009109924ee004893a905b002441649eb801227aa049c00901250d1e004834694d300246164a5780122fca523c00917d928ee0048bde946f002465e4a278012337a384c0090e1128760048c92942f00245b14a1580122b2a1d7c009075d0ed600483b48883002422049f9801227e2221c00908850ece00483b2886f002421b49a78012269a507c00914ed28360048b5e9417002450e49df8012285a4e8c00913a102c600480b093a72d3409c834d1b5d271e12f83f693830d8c39587471412394c29e8f208f5b01143d649938afe31e42d549818a36139a4bfc3030db917e63908adf027214842fc450d87d218e435d8e21024a1434683497b801221141d783b309e6143c26688368faf1c943eb46098c123102014cd3500510926124802892f32b24014429f853e00a24b9c6091899102e304840a92db18247184965941e00a24adce07005125265438028928f3274014491b95de00a247cce13005123be5b9802891c33ac401448c7941a00a245bcd530051223665f802889c7138c0144089811200a2438ce9b005121b64e080288283050401448699cee00a2433cea100511b9e3738028899313240144865995a00a2430ce35005121765ba802890ab215401448539cb600a2426c97f005121264a38028908f22dc014415d82ba00a2421c60914ad20ee5c98028906723bc014482d93be00a2313c62700511e666de80288edb36840144769962a00a238fca1500511c7668780288e2f3144014470994d200a2367ccaf00511b365c7802887730ee401446cb98d600a2363cc05005119b65ce80288c031804014465d94e200a232dca830051195e54880288cab2a140144653941600a2135c26b0051098e13180288c3b1874014461b8c3600a212fc25f005109a6134802887e30fc401446298d9600a2312c6c7005117662ec802884cb099401446238e2e00a2310c71d0051187e32a80288baf195c01445d18e3e00a22b3c65300511176304884884df182413744478c121b3a138c60904e1106e314802887ef188c01443f58c4200a21c6c62500510e2e30f8028858f1824366420d8bae00a205dc5d1005102a630483f6814f182432d409f8c120fd2028c6090cb9013e1cf839d06220d4a026c45d0925012e13e80b704fd010631f86e08027040c6674011984e077c2d840099086010438d88710e621c7c014804f009a0024639833e8013012c42180410e3621c4028886d0e621c8442e871f00521c2437b80a9014e027c009800900220d2c1a6883b08360d9c31d80bb064a0c8c0dc8f61176a274c0798103045a08742698bfd10ca0edc1e9884d07d21da2025c84300821c84009800900222fdc1a6804a80a3210c020871b10e21cc4390885d0e12004c0048011041a1e14028420d80821bcc3aa4051803615ec163404b90860104390885d00260024008886717ed010602580130012004440f8dc70081012e02088430026002400887310096)) (q (ReplayFast.packedGroup 6 0x29ba3e2cced079506664818425109e11b4235846900da216437785c50b9a22ac00d88dd124e18e442f8511127a0ffc20180230f8a229c1e587db0fbe2cf4402842b084a11b423485a9190615c40cc8d568f8b008c1db8511084a11b423485a90aba24e41e584a91a061f8c269851d0f8a03cc4408325064e017c1b7823691bb237449c88a79156006c28388a712a211bc23486330e861b6c2ae867d1227253463f89c891bb229c4a888590b8a25142e1846f08d20f4c31986e10db619f470c86051176086c18188d51b36230e760894c915718cc453895110b217144a285cd08de11ac234806d0f0622ac440861711da0dfc46188d51b36253437082fd131e35d444f48c39206026c427836313560c8c5da8231157522ae47681ff114e25443c1837f1771229e42c86eb08da11bc444c06d0ec12166036863310b1217e27f8d5c90b311ac23786108e8b1d5c3618b428a032e346e7436b87a614a44e841678d163d043a2401b82ce0d9c00d42df8a021eba00dc36b1186059c4a0891310be21641b588c302ce3b0410e821b161a009407988ab0e5629ec4b5806d096a237415b89411226217c45387470cfa1a4434082df0e9222243d4856d0a6e07cc06c80db01be3d5c78a801b12c22e7c26d83d31315255e2b981d29157059c4ab836b11862504489885f0ff30d9c455431386260c2c05843fb94ee098455989f686d7059c1fd88a706d61cac13988dd056e250448987470d161a4434087490ab22b8c3e1836b0e563b04586810903261fe411b4afd83260d6a4e2c62107e2342216fc3670e561d1c19286910d02041c0818ec114120b7c57e856c87f7059c5e8816706ce1cac1fd888911ba063c1888941122619f45b18107138a25ac12082cf054a0d7c3a486910d023c3a5b1cb0d02cd2716345816687f723740b381f307f63aac0b383670e560dd44e24b4984363b0259cc31d1d392bf629e87f984120d7a244c44b078e1fe42444a918e56397214fc25f053d2a0e0fd8eec94c70aec1af469986de1a6252fc5d7148f01d44294a2b8dfe392246ec167082a2372499c36f126527ce1e98075150632a411d8243015227e4254811309a125c61a88b38898f0f4c65d84c709a525be05d870691eb0dc42b4874c8ca704d452142818e06106a0cac3f1096105ae28d865282cf25bc0ca816b13e61cec3ab88dd06c60a0446188f5087211143578a2b09561cec0368167064a03cc4f28a730a620f7c2f98721125f28dc38341678696219449781670cd60f7c2f9897112c128ae1e98af714e527ce0b5819512de23741b18f69064a25ac0798c591b663b6c60c49a3955a37e24b8c98b146e1c1c38d8b3512e1250e34f8a5e925301bc0ba492193d60e62178ca0d13bd059e1a884cd09a614a40b38113023604640af8491011e006c4f9877b1419089e2948a90831729dc0ba416b92de065411388c3062224a4490835112861bec37f86fd0e763064355818b09a6133474b811302d614a421b8a2b143608e412f8605014d062e1a8831108c20b4416a899f04722ab405582f1136a044c1cc83fb02c6062a4a1c227118624a43ab87fd0d5630642558943047e08e400d89b5022614a47024943844e230c47a84ab0eae1aac33e87fd06a20c444a18a73099a044c08d84190035250e4b583b71efa099414f829900d20f8a490c8891242250c45341b58d4e28e40da87fc9287313c444492192de06544908929044e230c1888af118321cec2558e6b0eae25ac33e863f1286179c1db8a73099a3c4447a84198696097414c829b0832029c4c3c5d9130d250e4b781951252089c461831112422bc460c8e6b12d61cec25585c30b8a23d41a582650ba2261c14c829b0e0e3c4454284191286241a4c3c5d106361c1a4b9c0f314e524860ca896f1252089c46183110436090411f823912d6006c31f84ad189e229c78884d3076e17b433e87570e763064490808b056a06a447a8a9713ed24a63518c708cd7276404f8d7a844f089c638866a909308b43f6c365064519ae13987570eb21cec60c866b06460c9c1b280f3114e36cc04581ab03520e5c0f38af11b5235a2335c7570e76086c116896b1dae28e2113c64d0cfa1a9c35186ab12d630640dec22d1aa20edc6b88a72832b089c4ab8107064e06544618957044e041c4b7822d044a25ac46e8d9b037a25c2140ca8f11b9065647a822712ae041c0a48281032a0dfc33587ec832b25c40ca83248fdb0d2c1cd466b94ae229c188892911b9089e140895712de222411388c306a21fb44f5830f11ea19ac438837d026a0cfc42489a312e1212639b89fd12e627223f6c8f506a21fb4453836512ae042c4c383a106ea0dfc4b88c471091261e1a88a7713ee09840b08f23053119ae1a889870b4a2e6a113c95712de19ac116822512d623746cd822712e11e1e50587768cd722241408957151e0c9c46e88f502160d3445382c3948e285a140c95712de2a8c161864d151e237447a8227064e03cc083810b1112229c0f982b903e22832113c8f5151e2374398864d00da217c489822701e6041c190810b111219ac45381f306ea0ae2113c96f151e2374116896b0d4e086c47a864d04e60c941b288a7135e28345b18afd037a22240f9834d1abe0ae417e8a1514c60a0409a85d510a209a402981750bfe104c02841bd96c625bc54788dd045a) (q (ReplayFast.packedGroup 6 0xf3c57381b515521cdc39d87390e461bcc37e86ff0e821d643c280510646033427285490a96018a2a4c395072215242a5c70916b915260798da50a8606a454b834316b9139605184e50b7e28ec2a2cda50a87228c5d3887289cb0c8c03184e5069a2d72272c0a107320dd45cb8a2309ca230454788da89cb3bd430d85f8819b0e5c1c9838f1cf2018c27280cd02ee14b45688b5c89cb01ec18c817702da0ba429684e50835128e37d86a50bfe18141ee83cf15ce06d439b87390de61d043ac82d505a60c4450a8315072e0e4c73c8a9900a201ec031841b07e604dc535411f831e047a0dac5430e721cec76b86fb0946151430281b50d4a31b45478c208a8b1ce439d8ed70dfa2b3c26944a38e721cec76b86fb0f36128c6c388950d4a0d8c533860489471ce439d8ed70dfa134c37d879b01e6151430286a50945151608a811d01e608ec55388188a871ce439d8ed70dfa3aec52c44a3954e3082237c0191cdd11b644286bb11e20d345e98cb706ea2b444aa446b9ae2134a234c73b0e721fb44fa442d891e1072215c5430a8910962a4854b0e0d108e2a5818c83331af417f86e08137141c2ae8be2813314845d7401b891e080400d40578332015c36f40958b221de202bc90300ae22ec216842b084a026c04c809508d6216448740578b662544216809501360264212842b08462204235890f07e2188402b89390a1e159c2d9894d08de11a4363864d09461b6c28f858d0cfa139c72184af079e1dfa235c057109e24e2211c057127211b423584231f0e24f2211c0571272159c1f8865501761da417b883b0e86148c2c780b11232123c21147438b6625342ae87429077148c1f885b3129a015c49c846d08d220ec09b80b11232108c247855d0a0e16a202bc0570dbf1b7c4a2405780ae249c0cc865d043616cc46149519316254236fc5b3129a11bc234868b0dbd27460ff8170939712a466249c98ace02ec51f498b929a11b42378725111126061f8898081a716ec06985b69207015c493484f88da11ac7c347c580ee1d522d9c9030856109404c8095109e11b403685b31176262c63f864d0f8a2c8c2c3498f8a5607fc2e0498b8b6622ec23784690c9a27bc36d45878b0e3e7a25bc367096d25ae3888ee48f571c443d549618e222cd24a0c72b06b5244e3988f6083731cc40dc43db80ae0f6a42fc71510bd23be0238aba87f70d441fd48ed8a5227ca46ec7151ab923560f98da6915718dc7ba464f8c9e3dca389c71315e9144e2898d3e914f1c44781489f86a22a0a0cac52303291dee0fd877a8b4b0d342d240098696002203bc52500ed16fe0518a768b3f14a4751452d8b3e14b2299c59f0a65080e2cf82028a63167c29844958b3e1252248c59f0921166e2cf859a8b33167c2cc401b8b7e006a2dcc5b9003516f62de801a8b7716ec00d45b78b6e006a2e0c5c1003507f60fe801a8403080400d41e983d2006a0f6c1ed003507be0f7801a8b13162400d41ff83fe006a28cc51900351486290801a8a3f147c00d452b8a56006a246c48d003516d62da801a891f123c00d458f8b1e006a2c8c5910035162e2c5801a8b1b163400d448b8916006a0fbc1f70035149e293801a8f071e0c00d41f983f2006a3c2c78500351496292801a901b1a7c51f47c588da11bc39187370ec22542366c6a50d991d0e28387428eff006400b800f101916ce2d9806d00ae249c3bf81990f8a216641688ec8f8b13cc00d846d08de11ac49e84d91b8e1bb465b89508eff23b42d9801b0332015c49385d708da11ac03685d104ca291c1a5882d1102272c4c4893d1e6624e459b8c4f150a227a2d9c7850b6622044768a57189e227a36fc63f0db516ce0cc8057124e175c52388ec80ef1bf439c873b00ed115631083f10719015e22a801b00ae22ec36f88810f8a253450188d50b6624e4285864b033211ac234877f0cfa1a3c4a2861f07fe0edc38f47c588aa006c36f888103fe16cc49c805711761dfc543869311a91b7e2d98939020e1b7c586894c8dbf06642d989390a1611a4235864b07fe0ef44a280bb076e041c02b88bb0f3623bc46a821b06c60caa2d9c5b30cfa1dfa2d9c64b08aa006c02b88bb0332161c36f89450c3e137c38f88d50d2625343c285b30ea11b7e3458f8f1299137e120897888ab01b422a877f0cfa3cac70d8c7c88ab1444235846909be0edc22a44df80ae22ec0cc86df09be25123bfc64b0b0d1b7e4a8846f08d2191436d867d0d16244a26fc61f017611bc23485fd0cfa192c36d44a38aba1d0a02bc3f90ca201b4234846b10b2220446e840307fe0edc0298057094624e468283bd128a137c00d846d08de16a425d8ceb04f60c9a26fc06d09be1b7c3988c7c8dbf06643108951092e16345178c4505f2229c3bf44df929a3b040cc821b04f602ec23784690c0a19f436f44a380da0edc4818425109e11b423584b5128225444b0801b0a4e22ac26c84df094604944b5822d043a1f124b5c32701e6278a4b0c06d08da11ac4b0893d09b2126423684690b52320c74c889f0232134a4b0c51d1a052506236846b08d201b44a0801b18fa16a464186ed1d32136444f8a2912792506236846b0a4e3d6c49e8c4309992376234846b10b22204279851109fe142c00d893d127212a464b8db71f4e227a455c93d095216344d388a7827223b242cc6510a2e) (ReplayFast.packedGroup 6 0x99464486b71baa3024613862719fa22724ecc5070a2a144427d88a310e622744ec88a482fb0d2c3c2800902fa07bc4f5839a816b054405a8152958f15146074abb84ea1b8a559c36f174d08be1178c22956301647b848f590de1e963458d6b044608d431f83710e8e1bac3938729064a179c3a688f501f211443d28d26955301d449b4a9d8cb2280254cc721141a2dbc5344a8d85d209c2318c3e90b8a0ef43088ccd0c6116fe5ab81390b7e070a178ca6b05e12a0e77c8f2894df045c088881e94d70c6c18e881e948f1aec67d8d071b32185a51fc27d04a20fd2463c7ff0de121364268131118d28c631c8cee812b182404a89ea945f1a4c36e41f783ee02c21b9c69306e5280e041875493e71a4c3268303169d1eae0418e16891313fc2bd87aa82fb2834100800882f705ec0be87f687fb18fc347822906060a0c2f686e30172008c1fe848893df0fcc1c549e38b1a139a168cedf05a11ab621c84450d5927360f78201016120062b88655100127060fc839e935b1c642c68776933b01b46aa85e10de2037c192499780da173c19243cf8ba20f3a2e7c4330fee173c7a849918a0625524c5c3d31b75194e0508652930304e41a681ff02ea274c0388a0d15a125462a3859a929b12ac4c149458106316476d8016927b0f4c4068a73002d139615b8a31064910fe28a84e5087e0c9a49cc62109522602272c23311ed10fe0a480f31082239c6e388fd09ca08cc11088f71d16020c76d8c590fd61d5c625867d14e627941db83d311d614c432584811a42135c21f44e5856e1392499c3c7124f1f7c0da45df8d46177a487c6b3071502d605a86de80af015c74f47f980ae1fe2486c0571265120e02b8482904b015c41244b780ae12da481c05713811f5e02b87d68a13015c284455780ae155a474c0571e3913b602b84ec9187015c79748bb80ae31ba440c0571e85216602b8f588adf015c2b7484f80ae347a41dc0571e411fde02b89968c93015c324412f80ae04ba010c05700411fd602b8cfe8fdf015c63d47c180ae2e62048c05701211ee602b87f48f4f015c4c847a580ae37fa3d0c0571a011e6e02b8d328f2b015c695479380ae2a323c5c05713391dfe02b89ac8e6b015c39a474380ae328236fc0570f711b1e02b89cc8d7b015c648456d80ae15b232bc05711d110ce02b84328cab015c3c5454580ae1e4a282c0570fdd11b602b87f688d3015c3d3446180ae1e92123c0570f41027602b809c836b015c571413380ae1e52066c0570f81031602b890c810b015c5894083819a086c0da873b0e721bcc37f813304e6020c123810508de18ec55f87cf064e1fb40798d8703e6312c04282b9152e03145064247826606d428280cd0436118412383271b4a21cc08388a2848f086c39d86f30dfe2cc4193875907220e5413980f308d222847a9861b152e091c01a81a888d323c4083887888c314140e68aa9010604cc0da80cd0e461bfc0a4846908c211b2234c083026609cc06686f30dfe021409c8505039a2aa40418133019a086c39d86f30dfe15142bd84688a8b2a3c3f6832711b62294079861a88d32aa43918c68810b0d341a28e4906f60a52041c50508d2151409981b5019a086c39d87390de61bfc041832306c60d9446c88a31ae2186a041c7ed151e0c9c0798107010a225443b870903e6020a042c61b10e61c240518085062a267a30dc75901160f72234c545026609cc0da80cd04361cec39c86ff020a005c00c800f08de11a419380f3020e21140f887088a8b1cec39c8c4b026606d406688f108c3086c19380f3020e042c5478897119a2ac443c4295841e09ba099c133052911660058015048d102e47c826515ca0fca1e7c26510d90a5628280cd15521cec39c87230de61bfc37d8017003231b455685fd0c3e0a2414a8bd306ea0d0473a41338a8a0334120821b036a04cc7b388d8826714140e68aa9019a090c11d84370482086c39186f30dfa1bfc37d865501e6041c08581330bfa11841e784590816139651883228817139468b8873147606aa099c61f0cb20a5430d8c690ae63ab443c81330815195656680cc8c37187c1448c73068115260858a248a8b033410d81b5117e15242a245b38c9622e22a5ca0d1c91152619387ed064603cc449836303e62b1c4584545957e21d2282c0cd0e761ce43528017001e00640da81050d4e30843a78363048e151473a41cd8f0a1d62066c057036a2aa438587370e721bec3a080cd0a921a9457386050bfe0edc1e7862b0eb21e140e6836506c6236441e88d30a0a12046478c8907fe10142a580510d7609cc54e86e08a97015c41e861f1162017c02e8c091732382a160c4810d76348416086e0839b18ac37986ff0df60b5416982fd0622285418a8397072639e454c805100c6073420d83f3026e290c27986f30df623ac24086568a931cec39c86fb002e006400783af06c618143538c20819b06d439d87390df6033408280170032003c1d786050d4e1d3c6108c4b0a8b1cec39c8325021627d452b8a8f18d913963bd84a2819b033419243dd835206ac54b88a0819b03cc37d86a50c0a11641e78ae7036a2aa439b873b019a25e404f83dd0eb206a40d58a3b03ce1e1454b81f30b3614cc4fb84e91d590f762a2877b07ba128e37986ff05e10f7644b810b11e1033607984a30df61a942ff860507ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35e2147c32901d205941308a7702f60d3c14785f9069e28cc5548174851f0ca4014870d01d2059413085ef14ee0974128817b069e0fe431c84ff0be2049451981751b5e01bc147881f141a277c089895f1c7218c44bb45f189fe0fa431c870d19010ca60b282610c5a0ca21a3c33907310ca63ad802901d2059413085ef14ee0974128817b069e05d46d7807500de0a3c50689df068e205c0898e3906510d1e1a783470052056e386863902b50d1e1a380e902ca098453b817b069e18d40ba8d650be118d61a7807500de2a6449643478eb600a4074816504c217bc53b825d04a205ec1a783f90c6a05d46d7806f051e283454c89df105e1bd40898c07068d18d60b282610c5b29dc1a785f9826a17c619c89208bdf29dc1a7889f161605c220fc06f071f28341cc4165869e2cfc0b282988203040449a8785066b13ec146c57b19a9040627f829709121e12074cacb09e600a41a780e90a421e0c29585270f0a04041cc8375141a01bc14c82a304ba0ce4315816d01e60a5c145828d049224ac4b0895e851b375c5374249946a092468388ae8517311c4b44249946a2692080c0e90f0a149c29587830a422b2c279817b00520d3c4f58317167e0e3c09a89df04a20a34145816d04921bd40798101155638e2080c02906520d1c4e7833512ed03a6565817b00520d3c08080e913d60c5c59f813514a22a6412e828b02da14b408d830e81d300a40808acb02f60d3c1cc8a0d06fe01bc5e682990546097419c833b014e05b4041841f143a03a438385ef0be228e220fc03b0066019c248845b14710c3e04f8d7b061d040601485a5015214a403a8acb09e605ec1a785f905fa27ac18b8b3f026a2944128825d051a05b4079862d12d2255408086330d76229420f855f158518b6014848d8c6612322fcc5290b4a01d40148acb069e0e644118299141a0dfc19c862b0cb2094412e8e41068e12361a2846792be29bc2334347868e25a2233c9f1115d0d1e6e58962868b15ec66e433580520d3c4b043338f0a0922187c113061d0ca64988dcb126d0c3e41788170912207a162cb431135092656884f314660cfc5e682510a4e257c4ae892b12aa1c944b58bd282f70d3c124817b05320fec1998398852f25f449a896112cd05ee124831b063a1bfc37c870300520d3c4f5834703d60df409a828d1aca05b40bd82c50c060a5a162c03b146d0a5e188830f052e046c162430f822e0b1640c8df7104d0a5e091803b061e27ac18882fd052e237c4ac8363058a1e0c3c08bcb12e90b1631982c4852f37dc31684f311b20a5c162c2c50eee1dd405485910d66107c29642978f061e040ed88e282f727ac0f58249069e04d40b680f31aca1be41a3828d06221c0c0148297003a046c08b803b0c060bc4388817a85e32ccc4bb417b8df20d1c128831105fa0bc44ac88a911be0d8c3988863122e00a435d832904420cd449886350dba1a5434182bb02f60d7a19ac5a50a5627c44b142f197d200a214bc6f9068e0a34128831706360c743818029146e0bc4301806d0d76371441342498df20924145834684930d3c0b2c06f141a0fec1cc415b87d213fc5234029869e297c2e8826510e2092414c83fb00d201bc3848a0d0e061c1418e831b10ce110c2208437024a04d409c815b02ca119c24980b1099e00a441b82f10b3a183c2dc424990e20d3c124806f052e21a4384424994f207ec051884d043609942e8834f066a2c5477a837506fe0d1411c85d904921acc36886710cee12343ab85f890a729244ba45f9801201b41a78bcd0a4e05dc0798ad3149225f2246ca5f00da214a1a2c265069e0cd477a8b1506fe01b42e8834502620dd453c81fb0146213410d887114be2ab42fc8039006a08fc0338177091a1acc368843b0922149c429c85315a625da429c06d15a624dc4af8c2911c912360fd834f02ee213413285d114be252442385c3041a123435784910a4e16d43a8806d10a618ac426814915b2253e4a7897d1dc62574398849b0de11236380848d09a614b22fcc443076a1b44423433594f207ec050834f0e0a0c7418d83350272219c0b6837f00720f0422085f8866b0c6c18e870314f207ec05182650ba20d3c4238b6906fe0cd4368816d0072110a5b4ca7903f621c45b1c34f073129e610d88710ba20d3c3848a0d0e061c1418e831b10ce2ab409a8139016200a453c839895b325d420a88de94f304e409288530c56213452f81ff03e6056456584d100da3a9c53c8c17115d29e653c8ad910ae228c495848312a92b6630788a5125a2b644b1414789aa389c05080cf02ee05bc4da8f57069a051a5a7c9730655278e28c84a90e32278a263c659098d2d0e12183df1ec92cde229844f07fd07b60fe81ed01612a0e25683b291872a0c4614ab5956a398259ac48f01612cc625683d507651f9e2ec825f08a91d761b3888e8da714ac5d646698f0a1b4a305c60b07da32dc3f3872d0a09182e3ae86f10c1619a2591c57b09f6192c2408e57159d101e1f38c43080d19a633483ed16271fa40da4af5861e29da05ec0bd0b552b9e05d85fe959f15ec4a584d7140e120c5674a2d8af613ec5668a2c8c1715ec37784d90dd6182c65b4ae380ea14a40bb40bd817a16a21fbc6b307ed2b3e3e08d0a959b15ec5d049d98e621c2c4ec8a23114a1d942bb87630d66323c41a889917a6) (ReplayFast.packedGroup 6 0x83e3c189cd074107f638286f7095a12a47aa834283b719642928eb51d9625346618cba831707d46f2403d807a37e20b2c34b06fa28344f58b4082c306e4099415f884a1532080c0b1123207f4216817507ce37ea074cc9b109d02a617288ee80d31c3c57d85cd0f11019e1858b26806b01a46f6402981d200a4148834f050e058420f402981d200a41a78067061e00d42d281390e423bd4572809f07f6062c19f89ff0e0a13c401c852106fe11042cd403580ce0d3c18789eb020203a401a818b024a04c40af850702ca02a40798039088220bc24d860f1622207c43e87810c6902a60b2810102be00d40c58131069e03a40bb81f30152090c41789f1105502a601a889f069e05dc0f981d50bde03a40c5813102ca2ab4080815f0a0e00a40548067061e27ac15080a7083a11e424a8439087610dc11f81db0c6a1e042d8855f0aba22b20edc37b058e0acc17d416582be00d401480a900ce0d3c18789eb020212d4074800d0422084c11d816503b617bc44f837b1be20bec163843b07ca125420e41db80ce0d3c18789eb01d208ec11c8035031600a40ac839906ea0dfc4b58c4716650596074823b00ce0d3c18789eb0bf20a820afc03502be05940ff800882cb0404033834f061e27ac15080e903fe05dc0c584b5047603cc31580290e1a086c0a487850f06214c2e2894e82bf03a401a834f03fe05dc01c818b026200a40548067061e27ac080821b155a20bc0af88271c76205c20e848f071d057e08084f701d200e4098812500ce0d3c18789eb054200a4386865916aa205a01ac067069e0c3c4f582a10c56040401480e909e6057c01a831d02622ce41fd833f14661bcc079811106ea059429580a70bee05ec14b8249051505ee3c2875082cb019c1a7815f006a04c419f837507f60c745198101096a00a41458a5508cd057e074823b04722b2c033834f061e27ac1508029014e14ac1cc837506fe25ac1458a55166500d65658067069e0c3c4f582a1005203a40af838f048600d420b80a682bf20bc56584f300ce0d3c18789eb054218ac08080290e1a03a40b2812502be2d4c1f488170cb21b4c126882703b6183c43e881f0f02285a0b2c029069e0cfc1ba837f188e207a033c0e9069e09841428a77068e059201ac03500cd059612e825100520fec079816506ea0dfc107817b14dd083e1ba8251005205ec1bf80e904362894457417b8e1a0a3a0b2c34f01d2098453b8e1c82030d3c14489ed14ee083c080817b106e0c7409883fb02ea28cc1498165067d0a4e4af802906ea311a0b2c0e9050a09441a78a3300522b441d08955091a0594199417b851204044f68a7701d200a41a78243007200d41fd85ef026a04e44f580b10542019c19c8a7d0b6a167c2964101841e27b453b80e900520d3c335862d05262ab40bd8243007200d411f83fb0df2049409a89eb01620a84033825106720cf453e8101092210e421d8599088e360c3be41018202219c4b141018be2234c49889370d320402107c0e9069e083c50d89eb061f0df4509417b866a149c149862d005219ac0748443105e0c3c18b82850c12128c59f89fd02f50c3e14983350a4e27b453b834f054209444fd862d005219ac41784410886205c1a785990be204941fd830f06fe1c6c51984471e9d0cd6149862d005219ac4f68a77069e062c6b2812513d6286c1508817105e09442f84293805219ac054862d13da29dc1a7852914b635944fc89eb14350a2601480e9069e18ac149850d0b4a1964054859f0c6214a46be8289083a11e40c58125109a103c4388929105e0cd440f492981d2086c014823912520dd44a4896b0d1e311c472496b988e25da4a4cb85147a25da494c1fb16c521c65068495086e2c84552484d805216940548529083a0d3c6be848f091628345908aa5088611047bc418b869e062a207c34f06fe1c6c5528443088210dc7bc4289869e35f429486590b4a03a41448293076e2ab420783cd042208e4426887106fe3cc2438c5a5005203a410d887103f629dc50682fb0d66279c4bb896312431cc465b4871869e2b8c08c808f0ef60e3a433cdf711b52136014834f03fe1be46b281190b8216e404787830b3a1dec2228a0d01620b1c17d4631805203a428685a50cb2167c144895512b218c4074821b00520d3c5c28dd10d1e257446c8239106e270c098895f1c2a0cfa318c34f005203a428686590b3e07fc0b28131106e08e4318459f847e167c318c9591bee2362286c0e9051200a42868631109a03a40148871106d18c6014834f063a04c419f8a3306ea311c4af450d8052027c074828905260d3c6bd862d10ce14343188441103e0dfc053833f048204d440c86350f02105443e46358e360dfc1a78b5b074216640ff450d90ce18b4014809f1af618d4074850d10e220ba286c02901d20a241a784ff0a1921c611d80a690cf00a4074884d8486029a26ec4a109b91be60ff852702ed18d6074892b0c5a18c440b82430bf118c6074823b0bf118b6098811307f517e60538028831727dc0c543fb869e27dc53b816c850f03a41a7828700de283419f428f8c660a3a194c113023620ba147c6bb17a61bac309416580ea14ac0ba40e981d20594004417b94c2207a0b2caf507f503a60bd80e902ca098453b862d06520a3c2fc89688c5b0d3c09c8929153117e61a78a5106fe)) (q (ReplayFast.packedGroup 6 0x185c2b988db13d60f9c19b8bb6851b12d4003802103aa2c62107c1c511ca01b4467883d0052357c0f988b105fa0e743c28c8f19121934107833f04a234a472285350eae19f43a1420f805e049409c89e0812b00bc467883d06ce1cac192810d020e21dc0148ec117a222c410e84b6805f236404a802f051a234c472837505ca1cc4506806d17a61d942b983090f0a034c2938877189e2254501875514ae2d84107430986ea1cc43b186b70ba21d94644864b141a02cc467883d0a22288c6478c3308f615dc46d8c09013a0ffc2548b370faa11441dd87430f22237c18481d5010625bc60a832d0c3221da146c8e50e620dd41468bd305ca0f945b0820f064e03cc3aa8b1f067a1e121f2c06d0ec61acc041856701760cd43b4833d9446236a172c06d119e20f44718de305673b040d98b0c851b239413bc73106ea2f4c0b2c2650bae059212ec453089e101201bcf191d8100be01b88e3005e398c46f41538a4a1464062c65f13dd00be04a88e5006e238c39288d9018a00bc37b85d10e421aec63488db196e16040a942498dba1b6c16d80bf817e1e9a0a9c8e311b2233c6f18a0917a2306c69684570ada149c17240c58e0a0c7418d881907be378c57c402f82a601b447280c5005e1aec12e825117b2185c30985c30e0e12a446d83e90491097635d80c506820d241a68bd10cfa0974254813d07ba20641ef82c684bb21dc09288db0a063884124c8d307a60b1a017c5dd11ca233c41e80bb0e0e2b7c24c84ad11b600bc1a5834d116221dc2818249069204940a1894701561b443308db11d822c341058e8b0ffd092625680bb04a209a45ec881907be1814721821b0ace09fc02f88d2805f02ec56f88db0e0e12b424c806d06820d0c48d825104d20494458881907be10a45ec86051c86086c01c802f0ace09fc37c88d300be21da0a9c64d0c6622c42e88265069605041a0403791b2025447280c5006e054c255825d0ead054e47280c5066a0cf4159821b00da0f74146881907be054c381860504ba0924539811d1129054e1ee806d051a206400e88cf107a1c1c4b785c30c661aec3098251040e0d041a4834b069a0494458887704ee095c28a815502a638fc0ec83210f290a3618e870712de170c31986bb0c2609441a08349069a049409e88db13120a321eec31b1d6d0d3e2698f8b0be624ba1a3c8d50232357c0638f8b011909264728731043601b4467883d189e0d9443b8325069a00a407c88b117d608743e3891303720924123865d04b6193c46942b3818a0acc19ec5d10e421aec46d8731196e0cd63c2875483771aec31987570eaa19f43c28a3d0dba26142bd8a55196e02fc23f82db19aa06ec3fa42b3818a0acc2ee87571db63914255832701e6134c7c585f3146e1094736403791b2025447280c500da233c41e88df0c7e00dc4588b610566063c3aa87570f0a19f45c285e9043e17b42e186eb0dde0edc19380f3004e241c26a8adf09e6236c2bd8a2d09b62ddc06d878b0f510ace3f68894806f237c31f806d00520d2c43b80370ba21c8435d88db0566140c19f812519aa15ec0be4037805221dc1a588df018a2a941628705063a20646278895023a1d5c483891d006e1abc0d581a9088a0cce0f3818c818b1bfc37980c50106237c1078b6106960b1648d8f170681083e39c873b18421bcc37e86ff01061fb4193889501e60a4448e84d30eb236ac1ee40c58e461bf437d806d119e20f447180c5116232246f18e631d263b045048bd11a5a306c46f83d3043608ac10e867d0d2217fc02889970aa214f4293835f10ee2ed461240c58de61bfc062409591b202541a5871b06fe083c0e288e2841f0d2c552874106ce1cac062831d103229ec19288df01e63962062c8e30e56378c1a58aa5005221dc139806d119e20f448d83410c661d1c12883250cfa1a2c079810301ea237c760821b0f12082c16284c70c2a2f1446983e911b5025604a80c511b103361b88ea905f50316458871b119e0314222873d1b8e238c6f1872b1cc61d1c46f867d0ba60c2c76083d307be086c51b85ff124a014424c84c9104a1e0a062cc210e7e3a1425585350e3601b4467883d11c6378c39589a1064a1d1c46f80f30d221a0418581b51d820f7c7258a3701be30445d8409591b210e421d80c50e6e238c19980c50dfe10ec1bf834b019a37c448d8783012a083a062c8d9018a10ec21c80cd06663a14471433386ce3b045b08ed70615033646c84490e360dfc467883d04e600a41a58877154a371c4718de30e561d247608b0d17a22ed460d8a7b0aa2086c01280f30cfa03340da88df098e0b14103820b1db2234c387840a818b10ec21c8783018a237c7628ed711c6378c185c72b0e8e19f416342fb86e2156461a8c1b036903163c189fd0d660dfc467883d0c7e0bec471868b0dba0bf44e0889506e235ac0628d571aa90bee3c1875485cb313c43b42c79d822c3410d80f31ec90ace1288be504c90a5e308861505ca0962149cbb51a8e23ba054cafb015228c2148c6fd0e721cec55b84d2851f2cc426a428b8bae1f9a144c5d515390a1e2bb872f17062ddc05e89930f810a1627b850b10ee236c4c088d284bb1a7c778424991ca1aec0e88cb711b5084e24d84f50af61c5a0e8c1390a3a35ec39084a9013e33dc27583c115a23bd42df82f503a22462108c52713a1) (ReplayFast.packedGroup 6 0x88c20c895f09361bc439a83550f2e04a40714419869607144bb831115e2295c23d867d0e9e179c3a283b7095613345398419023a045440f447b8eae393c37e8a1f05223812179c0f3020e0c844af89b112ee2e146c089e6815301b44918325174e0c8c5da80f30206257c01189b112ee171411180a9126e0a443ab87450cfa0bca231c029069607146278890887f0e9c49383ca887314644dc4423884616c2218c57719e9108e29b85ae87fb153c25e43b3897a127c24e87f686b30b8c12c424d91d21084118832283ef07a40fb41bb82e238dc0b9402380460054017824d109623fc6e3893706b2020c62c8edb1f360ecc7c58ed71cda12ac0c3889b11d6261c1ee8721037624b21accf6912610ac601488b8849b008c20e82b1004600bc1ac84c905221d5c35782910eae19c4339867d1b8e093437b8b1f00da371c7b4897711ee258c398836309f615ec2038c691356106c13288c4872f0c14527424d85222c7c26984cf076e0f54294824d146e1c1c2e889dd12ee0e261a3896286b30f4c7cd83b2869f08ec14442b18562008a1a3c6bb12410ac601783cd087610e47cd84d3120e1bdc37e84ad156a1d5c0f38463031a06a2011c015005e0ac41a3802314ae23c2011c02f1406256445f8023140a257c32183030d1e23c436e86b313f9008e4ac802f0c860c0c347802307f90d1e5018df712b10ac61588f6912b1008e1148f37043e1b7437182830bda1afc23f80230f950ac6495833305620d3c3598346869f0f3c47843478f02257c3c2892112aa20b447842b191e21e143c0895f0d76248431982730e16215c4858029110a0d8c5538c890646040c14982210c2e3a2c5c54015805e0054158833286770c0c4f44333951e22fa158c857121601b4478802902fa0d2c0e288850a22257c325848106c626a419283230206088474587e31912323c3ca830500b6380437186951b850a9e4b0842904ca34c2136c00d134506de21882a70e660d7c1ac81b70fa5093621f8878818f134c23d84d4802b371c24a83f9099213ac06387570dfa1bcc041873b17fe134c27983b71b5606ac0d488d503ce28ec0fa8395072e0ba454b8531084613c4005801507ce027c03c824d04da098c14c426d890213d2063c3f909d61d3c199826d18b23e2c73683b31dae17ec25581871136031c51488d5011a028c158833b18023904017836316ba0c8a19dc34706360f7419d8bc6818f0fe4275833304da3e2c7368c5907663b5c0c3889b13ca061425585fb0bea1d3c0178531069e06ac04680a3018e030c1c483e38e420f721c4c67d1b8e0e241cc8353053a097c69088fc869f31641fc84eb06660ecc76b89e50a623e2c25585fb0bea1d3c0fa8395072e01e415183e3069e0d8c4d588b287c719f439086210c720f8a1d9cf8b18b229cc269894500320eca199c45f08c6247426a88d508f509b61fc8f5d0d5e0ccc26984d50dee12a425684e10a6223540f981a504da0234050818c84db07cc0d286730ce23d7433e800d0056063454b816d01560d341a8826d083618e401783e38902302c459433387f236ac1f181ab0352002c19944f58c820ffa275ca030eb23ddc3aa44c99f3600ba24ac495005d12e624286e289473da401744958f0a07e419a8a030dfa1ce439d84951ed234ea24ac75915d6247423185bd022a2bcc0d3448d8a2e1ee40838e5088f712a4298446780b61e9a228c32101ea344c2f485610fdd112613189708887147c2c689ad0036282a21bcd250b0e168436d442d8a8e072c2cc441f939a16ec2e08591166910763c287c4881f1c9452586850d2e0c8c5a2899d0bc23b340da43fb8d1618fc697874687cb12a428c84ce868b14944a6433d876e241a03bc6fd00ee020c78f432d895214744d342e983962542172c6db05ba1e9a146c1d90af10a164df89a6841f19f42fa85f3121e1b6a017c02f1199071e39381218e5206d205fc4b90de100ce36e80bf0db500be019802f096a0d2c458834d1c4a00bc019834d10ee041c1a588b102422e1c1934121805e00cc1a68877020e280c19e41018ca23262070c08312dd035632b8246812b24645ab4033812a00ca068c49b0a56028c038810101c205da04ac02f09e6143c2838284806700cc04a8a0d03f621dc0fa8c4f1129025604a803306fe2834059837511ca1cc4385802f119e20f45e987650ec6322464785770d66349409984610ab63b3c3de8c2b16760c9c7688e4b11be0f3c458409580660dfc4728375012a1e14172409580660dfc47287310e1628341ba83a301aa1d942b985bc806700bc019831d012a1bcc1a180d10262238c5d28876812b00bc04a88950216241447180d10e421d5446d89f10f0903460e288e5063a00bc5e283410686236c09280d10c1e1e12019c02f041e0a3437f86f306820d0c196839905d200bc25a8251006622c41a280f30356069406381c7016100ce1cc8029159227ac090803318cd0d1617e864d04e609f45b08083067b2c34471432d805e04940ea820f03e621dc083815081a303441cd4309838202c2146c02f012a083e5608894812b025447181c511ca00bc25a820f10ee041c146833f024a05440ea806307320e740be893b13c10a36146839b073a0ba451d428d84a200bc0368877020e0c9c0e288e50f0a323c644828d116209841328a3b0c661aec66e83450732))) (q (q (ReplayFast.packedGroup 6 0x230445c81d1111902f624e85770e5e109c38587610d7e18344c984e118c20ff414080bd02661f7401380dd190e266a1aac49d0aee1cbc38587610d7e18344c98c6107fa02f4099802701ba1062140c5111b0908ce32a881d0d39080e3968a8a82eb05d4072817682f7259c4b18473010605ea0f0c70119e60daa0d0cce5005d066e4b3893505d62572074c95912c628a445440d58f823b3a015c5d1003b128c418887b00da07844428ebd04060d2c01582330502066c44887311912323c1e7888b003a0dd45068ec30166035200ec06d06960f3c4458831154a246c2a9831d10fe21141de81a1003a03a456a419b83c22214101802b0f02295c0cd4233840602a425181e1110a18cc0158203069601b4418887b0e62322464786bb068e311c6348431110e0dd45e28aa5108a08cc29e8c270aa21b8434a8305186508ce418835d03371524439402b84060d2c13984a303c2221475e806d106221ec10d82330c660d546448c8f0d760d1c6238431110e0dd45e28aa5108a12f40178033062219f41ae83991d2e0b5443981d50056157c0858365033512f6319853d07b7309c7b5855086ab128c75e8885015208ce1a584a304660714448423385021cc411942818696192c31f887f0282222a119c26504360d2c03683cf111608cc017831105360a642eb805310fe0ef4584420390ea080c5d48083044a118a101c87504060a0219dc30319d10a1e0868c3a8503222c0f0888500da128c75e8efb18c621d43a0883110f60f6c3f683271d4a03f45bc884f097a0f0c1408891098615cc2d581d500c50a0625e8731050e1af20f0c4b50502008c439802f03c221d41b689aa85030d54140888a858b0c74383428183c20a042ee8efb10ea2ea419380f305220b12140c87f0502222c0f088750ca2128c24084eb067600ba275c87f0502222c0f088750ca22ea43f6832710e603cc27582c50dfe1cec3e7874f0c350b1636188110ead0a060f088750407020c547846283c30d2c0f0820305f2128c0f0820310fe01b4325851101060d2c6e388910e621aec2fb8bd31a4212a41ba867d07ba2f1442283df048618142e187030f65080e041834b096a128c0a089430ffa0bac0118887068e22443c089fd06fe111c30483a1014602ac10141e18946222c2fd889103c221fc1628731141a0a042a9c34b00da0994416891b110e1c0c2bd88470d661d82162c1e110fe0d2c18b8073058a09942eb82a0858b17ec0f0887f11221cc4251888b05030d2c35d806d17a61d841ba857b058a221c382851b1775078603685fb1122128c44586450a22323c25a883110f6322430582810cfa1a3433f81e1016618520f0c48108c230cc36387bd1a16154c0f046158696283416286118dfe1d5a140c481069609cc69080330dc6099435987a7016602e45068403058a0f9c140460b89461204418887b056e1a3c0118d210db61b8c43986b7060a120c2a98c0908d233f423645fb86960712251c785094517e6506839a828305940a045f7910e21fc1f9896111f1128e3ac8a030eaa222c3e786ab094517ce2928982851312a42568a8307e61db414442dd8dc60b7436d45ef8e1a2c02120c6590482208a28fc6370d761204243847f0862179c66e87670ec2095c37586ed0e5a1fd430885050a3e33422f3c6370d761204243847f0af615fc3bf85cb1866332445545e5823a045441345bf8806352c1ff423d847a00ba2dac019001e005c1d8401b8f061cfc2c5801a8b4b17641da45a19256157449a459f8106276a2ccc241005d09c650d82708b0f09ac058457996ca22ca2a8cc270db514f62e5866e8283050448d43cf879e174413281411609147e2be8c368a2715ec65b84310ece1bb430584d88a1b1a3433f864d0e16120402f84050bca30bc36b8e69060e342c3b381b110b113f62a88e651dd113d62b089d689c32ddc05e82468993173412a8d7e892b3834017440b942e00ba17cc40b04ca20ca00dc01b0f0d0bd617c82f507e90bc645482f1115a1a2c395847b92a61d1a178c8a905e2225a20cc91113350bc6014887306963da40178311038a05f4457873108f60e6424a82f1083112561a5802904ca174448d833f154a0c740e0882b15c2080a23dc63f06ea283405989d88833372c35d8d1518d2094465b83e70ae60a6c6f788a51c0608e441542f185e21964041817d01521c443988bd7191e1aec6448cb70832118e3fe802e88330adc1b18aa706462ed45d381030442008c3d68835113a144c3ca42f18c5605f40548711191e1cc41a582f110c622a435d8c47191232dc1ba89630e422a945e2882706ba0adc231435d84e600bc01983111ed90bc605383f90c5605f405487110e622f5c1398f690e22171477e8c8f0e621aec6448d15086232dc01983eb0fd222ea054c34b038a00a444880a9189e22ba054c0a909ae0d2c0e2806d124621bc014889102fa09cc28a863308f625dc17885c50026125417983270436088c20c895f18c2123476880910de21cd439987cd036a0d7414b44958696071423d802911222e9c191895f0436106223dc02911220d5401784638046038e1b18ba681530d2c0e28029112209cc4b48463115e18cc0548363005e038c1aac0830ff9038e1a581c504e6118c4578029112205f44b484fd0c6602a41b1802f05e60c9c10d806d124621bc4bb85c50026) (ReplayFast.packedGroup 6 0x96a025c06911523da416388ad03a2371c02588ae83a30cd43c28d870aa61d62025c1d110e6012c4518069046e240444988a90c7e226441a85150082093445282f1113a197c0808c150902143412883e707ee1b6a178c4a90a3635ca126c835113208dc449806911520744439851500822404036863f145a0934376872f152610a4346850d02563494289424d80d222a431f82371126240451681d110e6318c44c883500da15ec5bb8d91191e004c099899b043e244434684a10d8d074616388ad0096228c44b834d13861c5c45787850e620bc40e8824c85e301a411b890111520b1c4568897064e03cc38b806d138622bc6448785191e052402588a3112618fc17883b71aa219f47ab8757114a0a44591889c85e3052403488a90c7e012c45189071eae135438488a509e614a40598acf11390b1e034823712023b0211bc06905e1083e3d386e283b71c2c1b3840e810b0edc61c820e80d301a445681db010a020c44c8835066a280c3ab87810cfa1a9445789f50e16323c6448535058e08dc181864d0e850b1e31986bb0a7a154211bc8930096228c0ed8069115a020c3ab86a513ea12ac432889683b701a462c88ac810b01a439388ac80d31054042806d00d2012c451889906ce076c103cc1b06163b045e88a0907a6086c348856d00a214d43428ed683b7105444b83671836021403680690096228c44c8599005221cc0ed8b0d17a2282444e80f30d2215b428b83e50a6e14e446e88a481bf0dd46eb40db9d8228244818e53046208842b6817f0f2d02161b3806d00d2012c45185dd113220d43958b0d1d822f4450480f3004a086c33e84570cba25e41f2889d1126229427f8c1b043a15b43c985370de2136c06d8bc080d31d0439580690cfa11ea034c735058e227420a85dd1126137c31c872b0096226441a8367161a3b045e88a091a6e009422b8237010a1e24378820700d2184c06f86630a8908de0128bd10e56001406e8237093e1f0c3cd4735858e227420a85dd113220d41b38b0d0e563b045e88d370e52009427a8681090210cc3fb85cf0fa203745ee82a906bd0b1e02588a307a62f6416341c7976a3b540e3465789021444202444d9e1215b42268bf48c5f1c2c644416b895205aa017c311005d155618a83988517175c03a828b032a27e221ac3931485012e21a887300962e944564435886a224c0148896886b012c4568899106a1fe21aacef90aaa10d460d8809036909e66048c150f81012e025878514060bc444988a91342012c13c8d87039a0d8c2a94279866a012e13c88970ba2012c449834b00520bc40a082f88097371c44b88af009622a4041862f08c5012e38585070c9a323c6448731113220d411683550cae012a1aac54f06a9012e13c88350f8e091c025825b191a0c9a399c0f3193d1ca610e832281a30344058454383b21b1a25bc75b179909e613c88ad096a254c3958543179207fc3948b0d021a3b043958899106a2f4425884b7043a224a394c953115a226441a88c284f309e4317889684f309e4393c08308c518be1b184b50a8626ac014889284f322a42e2862f0e1a226441a82790f021e1445785070d7610c4178873111262f9c28f84c919f2266c45d8a3c84f309e4178889284f3225c454827910e62b5c38bc34d081629dc1bd830d073509e61398901157d0106317870d0d76372c28f843104ae010451e830704f219fc34687a11c121b1a210c3271bce3542126cddd1149082e10587ef0f11068611e81a0838f09346a28421038e1e6a333c02911e518f631e8cee84e309c415044bf93360764099449f8cce0d7a22fc831108200a441c40df81be1e7a1d9c8910052232a07dc49f01f612fa15bcc630bda2b542f5868d109e17241d9428f851e133a120c45f099900be120802e8317062c0174035806a00ba011c2b70045005615b801480cf019c01742f385e600ba0edc1db005d177e2ef802e85a30b44017470f9c5600ba361c745005d0c4e189802e85870b0c017461b8c3600ba237c2b708dd116615b845889bf137c01746b190ba00ba300c601005d1abe470802e8d5726c401745a38b4600ba027c04f005d1aa678a802e85730ae401746a795e200ba33ac675005d1a8e7af802e8d433bfc01744bd897a00ba34ccd0d005d1a16765802e8cdf393c017466b9d0e00ba330c851005d195675a802e8c9f34f401742af855e00ba322cae1005d190654f802e8127024c0174637965e00ba31aca27005d18c63f9802e8c5b26bc017461997f600ba30aca15005d1836609802e8c17283c01741f183e200ba040c081005d0ab6156802e85570aac01742cb859600ba186c30d005d023e15b808e8bf70adc35842c9859200ba2fbc6a3005d176e350802e810f021c0174311862200ba046c2b701190c6615b83188b57267c01742d385a600ba045c08b005d167e354802e8aa71aac01742cf859e00ba16ac2d5005d13ae353802e847f08fc0174239847200ba122c245005d0c5618a802e89870aec54841c78d3610840e344bd8bb62efa1b4c36906462a9c48182210462220a258ca87005d07ae2cf802e81570d4405581eb14e1029e14c829b00ea029a239c65911d9106628388f109f623cc28888eb0a2a21e451488971f4e2c7a1b5c1131a7212c2166c2cd005d0d76310819507e201d42eb828b14b627e2140c029117e)) (q (ReplayFast.packedGroup 6 0xcea24ec71109910ff624e83fc89f313ec56644f38e4a1d8a26dc51713a901ee11e807a82830d2c0a0436b8a3a0daa259c52b130112862e9880c87c7174c1f1430f869a0c3a0cac6210329127e1218e3c81931c845e2401b8a2e006a026c0c90099033e0f080ce8377044c0dd41f783ee012a24cc6910ad906ae0d58a088213162c01b40f9821203e43fb44978f0a339a159c36700da0aca24acf271df23784191447d8b9a3cea23dc7911255118e6ba8884889f138c41b44438896113c2f6435d80da1cac5eb420f8086011c13f41c58b1a00da0d5cbd108ae15b20d2c52906b9062e01488f6819700a4462836716562f2c02580cb12b1024e49884811116145c036827310c60d2c0e28c4f006e06946448c8f009603fc1938a570622086c35380930cfa1d3c690820f0356261c4ac85e50315024e188834b012619bc3168a3b05d301e403342a78dfe2c5a107c1f1041d06ae38284990dee1bf4153875712c617dc2578d3a83170d2c0e2818a834b222c4988b2d01fe313c025834b0a2e03cc740818b83160ba40d287050dee1bf425585a2834b295c1a5848109a6133c1db8dab0a62195c1ff81ab0e42014c1f3839114762a947018aad00cd062e0c581a9034a28346d581fd09a503fe553801581fe041c00a804a817b153c05e443d8956149c26744258356012a20fc25115d10fde0d2804a87c7176c3874309827a12a4212842b01e2132c7704215842a19ea142c725196d09063a886a50d3e0fda032c5d1005200c453b81fb04d61c243818705071a297432f403182360d3403281770e1200c458d41f98b120a142a6401b803624d40a489bb15b614540fc401b803605244dd8adb0952145427989cb07ca24fc266808311d61c8451b83e3124a25ec2c484b2803713cc56d81491376006c01b8241126a12a453a83670e4a0c22120c4f315b605244dd84a90a2a09040e6434384d60fd2184ca7b1261006e28a84f30612163400d8adb13c6027c3c180d30b76282c4e686290ef1006e28a83090b1a1c643c1850f09e610f400d873d0b6e122c7bc8104861314542818149061226ec1a1841d12cd0d0e0a4850313760c2428a872b06ce0d0c1a28770868713cc28185150f060c240a489bb083e0d0c55b8eab09a90d0e1a188f2887b1e0c22143d787ae12521a1c71b070a1b22184c50f132107061a0834304d60c220a2c1c1198e0f940a2443392b6271c31083f28853274c384440f9b2a23ca206c1ff16fd0fee1de83c3078a1af21fbc5271ef10ece3708a2f07650be639282f887a30dbc52543b3890224d21c7cb4b11650d565a588be86270c4c11f82cc85f31a4c5ea42f387d232020ddc13103750bc61e9834503410b0e0b8840d02d90a2e01488fa851310cc3e841f383e6012a136c06f02ea38b2133c8b91b3e2302125c9351b3e259a114c3110745046608c804a844f012c5418a84840f1a4472641f183be02e458c415783be02e40ab40cf87a6089c08984ad19b102a629186210515008e1b68023009500de054897d019e00dc47e88cb005222445e68d7502cb295c02540a9806e232c47e81f1015225dc1a582070ba209942eb81651ed20d041888868815323f401b88cb03e20d2c054814083e307c44bb8937019e00dc46588fd124621bc1038265069600a41d98f690622313c246804b12be295c114853109522b9412586ff0e72287c39d874f1c52174430d424b91fa00dc46582650d86261c40f826d023a29ca114c6e90c9e12ac36141f183e2081e01b88cb015223f20f8c037119623f42e8813b80520d2c17c412191f2187c13280bb0ba221945368288819f048455188fd006e232c067889114ae313c0254121924621bc4be8367019e224409d8937176a306c0f8897706460fec53d8d55077604820f8c97d06ce033c44881f1174e257a0f8c97d027600dc46588fd03e223e41f981f99d560f920f8c1f1019e25f41b3813b17de306c49b864b15da12d4036892301e60f944b483e9089a28220f8c0cf112235d44be413b819e22444be83670276201c025413b92fa033c4488037027625dc46588fd03f210541a586590b320c446e0838e82770d9c49188f511020c8a067c037119600a447e407b84ce0aac5e340378452012c47e803712fa04ec54781f3019e19340f88977045a0c9c079807a83e3257c24b84628277224447e8229006e25f402580cf12be2a3c24b813b157d033e32684b51c1e008c065889103e21aac067897714760e541c8822d03fa0c8c19384d305e60edc2e8826b1aa20d0433e861083e303cc50f83270277118c57f40cf8d5229ac44882730d5606ac0d28977010208b45068323064e0bcc067871d15d2207c541824b04d604ec33a40cf8ba236fc09e8a970b4a1092065c1f3023201ee0f88a0d057100de0258741006e22441a680cb12be01ec5a58bcd0585032e1b3892310de0d5203dc1f3069a0d9c58680f304e61be4293821119b6032c09a83d10a4e1354018898b13ca01ec2ce80cf0b7100de1b38b0d04e601b4491886f176a041c081895f1696268460d89770e562f44760803714121a4410e879b036a1e5c1038539118d0b1e27c843c84530d94114884912ed0936283810b18c108a6114897d010626ac231423788fa1b8203fc303044a01fa114c92310de03320e8c1f9009501a634782291e6e322c343821f0d8a) (q (ReplayFast.packedGroup 6 0x1f4627888b01d2062c46240e982ca01f43c285b70e8201b448b88630c9a0d94647862f0fda0c9461a81b3104204cc24381dd060e1b8437186630ebe1a742b185ac80fb05943c285b7122e218c47b807d0126222c28a8363154e0c8c08182b50442258c0dc857b090e1e3a049c02901132a3c462407d91ee05943c285b701d2052428a867112b201f446283110696024c13b839903aa07d40f381fd01622884130812502a20554079805309a6133c20982a080fb19c40b287850b6e03a4317806d191e145448b88630c9a01f41938c310456087423487eb011204a41a386bb0a3e0fac37082750c2d04a6431891702ca16dc3c280e900da323c317867100fa0c9c115821d011224c428a8c310266266c06c84690fd6256447b83ed0182258c0948712818312a458f816b023a1cec4c384408113145461884690fc62a542aa8d9d0f160f2c13c84531a4101f6338895902ca1e14074814911ee16dc079807d072a0e440fa81fd09a6133c1db85551262146c1ea8963146e0d1c0e0407d81d2040c07a80f302ca193433889590f0a16dc317806d191e23dc48b88630e7e10941fb807d010e0304099899b040a127454188270ba20c740c380891a7519c60b287850b6e03a4317806d191e14540a488f70e82041c1938389118a0c441a5809304ee0e64318c1d503ea079c0a881251441024e47b81650f0a2cb40494389896a14540a48021163205760ea805481d323dc0b287850b6e222c01481f3118a19340ae895901d204646248375057105764458029118a18bc0368c8f069a07cc48b88630a0e02f406a82b9022e0444413831b02ba18c41c440d586ea283405980d51ba90ad60a480f3056a3a02189c6730ce21da20b2c76b02ca313c0c5888a82cb1dac0b288f6856b005458f8930801b003415a83128ed72314547876a82c7058c373476b8eb217dc2a98ce71a751d9e0148c4f11151d6e084868e8e9f07cc2124745816207d41cf473f8116109205ac0b518f2054239ec6330d7628ba39bc8d702a917e620581e703ea18542fc473583ea02c238dc39b073a0c344e64317862e1a9a38cc385068118b627d8cb88bf71d0c12386950d0614122bec11d07aa241a2aac05f0a050d5e2ce86130b16085420d433b8176167457385fb0c26162c1c5862d07e501a61bf834d006207ec2aa405d86fe00c40fd834d0aaa1ba401488c900d20cea018c70906360c7443e8031022e28340da857c80631c2418d831d10fa1c140a483570d7233cc018805d0a4d1ae6560895c8afb07cc01488c90dd20ae21abc70906360c7443e8705141a05240f986e703fe2184771813913e2257467983f300c90cf64f8895c865b0dfc30d83a085c31b9c1a684e305c221f4173c087022e1092170c6e7069a044418e816d084a030c38441b58052064654788c880bb223c49a84810dd2247c435836500ba075c0ee8029119230d409983010dc20b9c1708a5903220d5a02ec88f06ca24d424085110f2216bc2af857312ba0cb42be8fa7126a1e442af895d0a22263424084230dd2247c4358029119230d40da86b9026602cc02e8709067a1012196c88f12ce3b8c19646b98d723e5238ac8fb00521be6627888e8ddb00346918a8d1bb11ba632589350c9a232431f89750c66050447d46d18b261502224c44914ed06e6036891303721e52364c51903a23c3421246c38d86193a350c11913ca1a82362c7570e7216aa0e7c7390bee1d5a0d2c51b034a073a361cdab084918b60e285170c591af60e2851708711aae00785b50032005c1da841a8a172b6c285887e8d53167431246a787060e04058468f8a1a0dfc31446878b3a1bec2c6858b0b6a0e2a2ecca370e11173e28384fb12a9085e2ec821682d705ac2e789388cf70d440f983a289df12a428c8517038a13bc4d3404b8102012a013c5270232133a00fc027003e140a33ac1191ead19be08e8a828caf19f434985990bfd193e08c84d48c871a8454141cf895205ac49c89c5039e18f64f2859a8b9f073c2cd41e98d66188a0d3c06b022e05da06bc20d0c2618b420d81c507e501ce039848f0102035a069c5bb01a607a4058418f97ae173a091c18f0245023e0c7808e8313063c0c4404b834e012a0d1c1a3009506a60d4804a83d307a402541e583ca012a0f3c1e700950206040804a810f021c0254117822e012a08ec11d0095067e0cf804a83eb07d402541118222012a08ac1150095022e045804a833b06740254185830a012a0c1c1830095061e0c3804a8b371d6c2cd46398eb61b4201bc77d006d18b63b980368c531ddc01b46258eea00da311c779006d16462c880368c371e0c01b46138c4a00da2cac595006d0e0e1c1803687030e0401b4385870a00da1c3c387006d164e2c980368b2f165c01b45e78c5200da1bfc37f006d17963b580368b6f1e0401b459d8c4600da2c6c73f006d162e39e80368a2f1c6401b450d8e3600da277c51b1379108639b803684f309e436f41ed845a1082068c1ed01a113864c984e08987145c286442f929613ba048c6ef012106de21781b6816b314c05a42a989860aa228fc7110a3d0c2638885e685030c74184420b875a082a0ddc34d0501002e00581ba85e71c5417945518c9a25fa2a7c715146109060418240838317440e045458e2a18f2281c64b0cad01fe1b6807e89930e9c499433b8c86) (ReplayFast.packedGroup 6 0x108c264428d88fe365c2d84253845a318c69387f71aa21b64211409d926a247c43584b504a20274129899b060210ec22283f112cd02766318e5f0b92087c2f5868d09920f1c3ed809d051a14ec766425b845a11420d6c0f311f60dfc2868515054206b40808c2f05fa0b641cf83f503ce07d41a080b10dfe0e020d6c8fb06fe0a8407986470a2a12d449a84511c7e318c23681ad0b92087c2f5868d076e13241e384d50fb6146c3f2896707da13720d6c647123e21ac3c6899b0f8e0c0412d824704fa06b417e874488db143413585e707021bec3cc8bfe8603247c1808c8b0dc21b7423c867d117614d455b854101161192228c125029a1c7413f825115d20c742be887c84af223c03680131b2208b43238515123e21ac25a8b8513ce114c63184511a4e1e343fb8101185e120412b830708460764123445184aa11f436b827c807b0ffc209888f00ba14541ea88c9062223ec286837f06962a940d981d503ce07d40588a2103820984092831d02a2055443e80f300a600f21fac91f10d607540ef81d90e7e10941fb82470a82021c0c3878d040a21f20a5c12502962c1a106c59d041a184c1fa44458b3a162c1068613083600dc1f38f4a87e3167449c83f10bca164c20d820d0a8110860268421088a25742248715119111261168548888f0a2c4644445884211146d28a58888b1084026844507aa16dc38b822d0a9223c2222c3d5088a16dc38b88b2888b0d442db82290c6e07ec353442187aa017402683ff12ba141c209888f020e338446488fb06fe0d2c31881b2882701341ea83ff040207cc14588c9045a104c1bf8d710571104e1ff88fa88230c4433d43ff8b6e383a1e5c0750bae0f2c0bb43fd83ce1cd21f5c8bf005223c21eacf6900990e561bf83948797358c4f58448877b1a9c0f3839c87470e6c1d181f50d4d0e562db839c870f0464571431783e60d442db839d062e19ea0f2ca73120e1f84269418583ca06141fb405b8a0e18fc1de848107fa140c1ff805b07de30243f488bb05b90b967528ef90646088c6aa87f71176156c1e18cb2847f0c8c2288326807f0b94371403d810e08fc01e803e8373154c0dc41bd8c8e06f21c2c50d00390d0602f8c55020107be09c8daf169a2b440f7838501290cfe1a08df5067d0e062f386a882d7012c632842480bb05ac02e42018c7e013202ec61b00ba002410088fa86b70c441c84201840201740268a190c7e186c1c882fd062227ac2c886230d6628ba100c20104db28640264201809a362c02e83830d4e0e04100808113d6012c21280e7031a111435685aa83d3080429381e8814b020402580a5084907a61a8826c83270d9c3958b0d06b61d2c079817903260fda02ec07d032201f4464804d0c3607a4116805d0d1e16342c5854106460d940e88d710e7d017630d81e906fe01742c88615189e0e420f4c07d11f503a60f4839080fb398c026405d809a01f4074816f11f637dc02e40e980fa03a40a2cb4b10e903a630d81ff01d2051445940e9969601f630d80e900fa05bc47d81ff0a1a0dfc1a683a1062a1854186803104df04d4187826f06363922074c61b116621d4286837f069a07fc074407d8c36013403e883110f20dfc1c387a5072307441cf43878c8e186c17e86150b22188c3458c3c80fb01340a1807c856b1c242c886ff0d1d050e1168d6a80fb07fc026861b056a1c6c1cf834d0c2a0c3403e8591045a23c434581430a56034a15ac37f19ae350a150c59d0b16184c3124279891e263a0f4c2fd0c2a1b742c881e884eb186c0ff8145869a0dfc1ce40938a32024a074c32d0c2a164409a8a2b0d1d024e0e284ef028a16ea03ec1d10c3601f41a9804f01260e8a03ec1d10c36149c08c80e90c9e17041fb841100f908262c5844683fb0d342fc41ef870e2eda0e0c50d038107760f980e883170dc40c541c184c21c620c5c18b1ad6088c2ac8d8d01f20c920dcc5f718d9062e2b586970e9905ae210816a82df128c447416b95461d5206bc59d0b16035a0a1cadd11d501f62dd816f038a3002026c04d11ee1d9c03e40898c360026004837f0c360d2c014850d03de273413089f706820a9c18e868f038a050a03ec8c500fa25d4026891710c60332026c8f7009a01f44ba891710c60224014836911150596286861b03a20dfc1a583a113d6164431486230dfe162c304891a8113022402640db95221a6c34480da82530874065cc1b0fed0136026807d12ea245c43180cb03e6222c3958367161a3b0427a8d37176a306c08187f708da08243db8b94819701f44ba8b0d009a01f44ba891710c603cc39583670196222c19180f502061d2469b856107ee05e460d835f04121fda065c07d12ea062c462864d019623da049c3830c290136026807d12ea074430d83670126222c0b28377025205aa0d9c31106960e620b5c07d12ea0d9c392891710c60c9452580f502061a041af8b1d0645059603e897506ce2504094c17915ee0fda049c09312b20744075834d11ed03ae29381190c9e03a40bb817107ee10440758af30b71024e0e88092809b01f44ba81d106ce024c4ac8129073e1854186832501e60fdc21281cb0b7a034c292804c8253074403e897506ce23dc506808115ee1092074c52702321b0a049c07d12ea245c43184b10ff22312030c0610a0501f603e80e9189e222c04988f681d3))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3402c40d5807a012c07b83d501f60352086c0810b5503de03e804b009a03dc32381ac81ef035408680f71071043602681db007903de01e804b07aa05e206ac8fb007a1c9403e804b0a2a1c2c02688410c7e1a2c53d81dd09fa13d40a783210a02055c21b40b583ce185203ec04b007a043403e80f7031600f402d81f3069a03541f5873117a60dd405a8398821b016c025803d009a01f42e880f7003a07cc1a6802901aa22fc42b8e7d00da08b43988c8f191202d4631839906ea0dec506837d18921d94059895518661f0404a8d9708f503de03e80f7021905e61a584b70bf10436447803d1062076c02640f787aa012c01e80bf896e07f203ec07d017e21e406ac3d503e6046421282e701aa36ac53984d30dfa190a06ac1190a520a44350828e817f016c478409780961204288804d0806140c1f783bb162501f6420804d007a076c47d405b8096141c25a807d02923afc07b80bf00fa00f4385804d0096141c06a80450092025c41c86e50c1e3454416805b109503ee25b88c9069617e207bc8e710820356026807d009600f438585070c7e041c76880bd02f207c455f8d890bc61cc46448c8f17ce142202cc7c7048e016418380f680fb00f4385804d0096141c31f807d0abe02b436080fb049a042c7688b0f1326035422f8c890a110356224804c80fb0434025807d007a0354447802b8056062e00e8721068e221a06ac3d5021a00f405f845f0e16013402585070c7e0d340fe81f3005212dc45a80bd1912323c06a839905fa0c5430a8743061e19f41288dcb0c221c2205fc04d0c7e08b4753820f017d043601e870b009a012c283863f031621041ea87311912323c47380bd021a086c1118879116607cc30c8375188e080c3b2805d1cf608d2086c84111ce02fe193804b0a0e013431f803d017a1cc438580fd021a02fc6318b7907f60ada05fc32101fa00f4385804d0096141c31f80bd1aaa0b9445d85c70e5a02fc642418b807a1c2c026804b0a0e18fc116828710823a9c63180bd03160adc1e18731064e32343fb418b81fa0c9a0bec0b31ba902d61ea804d05fa185412d8d2880fb012c01e87251b920132025c04b016a05f403e895c82fb012c05a83d50f0a1832075c289055102d6075803d009a02d43458bab0c8e354425d8ca681d703ac05a804d045a3a9c0be816f0c8e318c0e883d503161e140e681fd0cfa154c2fb8841043e35447528327078603cc07e87f7084a0fdc29a82cb002e06340e48390831700f407580b5009a08b40be816f0c8e07441ea870b0e620c9c0798b790de2171447d8031010210920becce1009905e628787b9009902d603e83d5016a073c46440b5807a013407581d107aa02d4014817d036605bc435891f04ee123449a40b587aa05e40b7850f007a013431f80eb0e160f544738731191223ec3c2875906b619f41ba82030eca062c65983c5020e2afc5c888031d8e02d20c5c50f01d6013429b856f0786041c6c440eb809a2124075804b04522574485885703160132114c04b01d622fc0be88f083bb00f46e6804c81d703ac0ee8211989e05ba0eec1dd01d60f540bc81ed83fe00a41a688c90f0a102a0bcc1ff116623ec1a8822880bb0c4402e40eb807a325402640778086011c74a404b809601dc293821103fe0464075834d0cd223ea0b3cae90306161a0a9c307097101de025807682870204506404b80960134323803d0e4a08b43858273096a059c34581431ce2294c7538c631b2e20541db856d0b8614dc19381ed0ec203cc3598f4702a501de0b7804d009608b432383d5007a36447538c6300ee1494108841d03a221ac398862f064e004c07984d507ee0edc0bc85eb13ce172472f8c2513362ac412b836080ef0134025822d007a05bc1ea826d0422074419380f3084a0fdc36480771b5602046df8967126a241c5068b03083e0402136c04b0422074411c807711f508e6026822d1ae1084602581dd90920132098c11302620842025c04b007a0f540e788c91d6601320e7c78505b1012e0ee804b04fa09b40e741dd809601340ee81cf0d1635b401e42298f0a08a20e7c02907aa0c44206878511f5012e03e804a80ef0f540e784250e7e01dc6d581e481cf045408e887c809705bc62781d1009623ec19a80e700ef01dc21240e787aa23ec18987850d31012e0e8803d07aa0d2c0be81b306ea28343988bd30102012c132842502f2039c322836110fa169415282391ef50c4e08a811d107d0c06398803c85b31d5439d81b90eb108d664d803d0e620f540268b5f1da22b5411a87f6851b0c6c40d427d86a209f20d2cb67083502a645988f1034a23ca01dc35110aa148c054803b079509fe3b4831308aa0bdc31c40c18a361b3c060427d83e60e1a12dc251061d095e1bc813284a7145c2c685930c5100fe0ec81df0b4e00fa11fc4610f3d06b61168ce10d16059c7b18c63029e3ba42b0804900023054264414f8d163ba431f8327020608fa04ec3a3062a0ef430a403d80fa013401e884907fe232438a803c80bb175c411403d809a10841ff806d07aa0174209888f007a09cc1168d9111f614341bf8013064e03cc12b81ad013a0fe40808555182a197c12883b707ce37ac1c6409d845a191c0368c63064e004c47d8d910a2a247c43584b5126a096c71f809d04fa09fc0a7828d04a6172410f85eb0db2) (ReplayFast.packedGroup 6 0x53e00883c8828f167c002413b8d4a0012096c3d9000904361ef800481f717f400240d78bfe001206ac6050009031630380048183175400240b98ba60012054c3d30009029e32c8004812f072c2cd407d897a18e420d40778c3616343ad405b87ca07441fb84251b7e021c0408a0d0e3a226c18e816680b300142e881410275013600280bb0c0a2b9c76b83571b5a035a025c1ff0a4e04641fb89b515e6051c2dc4043800a02ec4e4856704fd01062c681090956057a015c005017600aa01ec005017619742b3821b147d00ae30183d9067500462ee80058022001402d804d005600f442483ea807b0104015804b007a0134002802900860164424805d868e230202cc00500b6013426b8d7b013e21241fc81ba808700ac02080290292012c01e870b009a0014424845f0016080446084fb0af631241bb837909063abc01e804b0af61e8c0998713025a1362005c029069a147444681390016138c2604041809a0014424802b009600f402683d511660c441a880411b96345412883e7014e086c33589e7022612b41db8cd906d63ab2020c04b007a1c2c20c83d504022104002804111d6120c47984a91f4e3cd2020c3510a5201741e581130cd500fe6d188fa80570104021804b007a00fc0154043800a00f40258da30df1010643c803f989e0012009c017074900160028011875a0eac6d8803c800b01f402d804b007a013428a803f10ae0014020803d0e1601f4026804b000a191c02d803f10ae004410f8197191e18bc02c401180b600fc02680050c8e01f442b8042800b016c01f8857009600f4385804d07aa18fc647862f002217146e586bb068e36c4218803311761f24253800504b1004606a803d00b600fc00888bf0e16012c3178c8f10ae01dc008803f00b622fc132803d0e16013403e804b0a2a18fc3178c8f07aa0d2c42b81490066043435987a70e861b8c2138481002624ac31380a880ef09941a5804d0cfa1a3400982a70ead00fe03e804b0a2a00f40268201007e01dc020804d040200f4385807d009600fc03b8c8f012e087c317819700b301642ab822f1b221e3204bc04d040201f401f80770087013433f868d007a1c2c02585150c5e323c39880590a0a399429c80fa807f00f4385804d00fa012c06a83d504021d0402d87310c5e323c01f85c50d7617bc6348efd086200cc346867f199230cc40081df157900fe01e870b00fa012c28a80d507aa0804647862f0e6200440a4804309ae15ec6248cb712960dd43598097007e02a40dc85350e8613e43d340a98ba20c441a5826501ed00fe00885d101aa0f543ab86fb0dfe1bf439c873b007e31b4062808b079a0a4423284cd023a045420b86cb1035025e06a803d0e62012c385804d00fa14540218cb70d6e1acc62483750af6252c26b80110ba2323c317874100b619f434686d50eae399c2d786fb0dfe20040ef803f0aea2bbc0624043807a1c2c02580d507aa0804647862f002202a433e8043107206e446080330a6a030435b874311721e9c05c8096808703541ea80a90bee154c33e80110ba200f4385807d009614541008c8f0c5e0d2c132810d1812053c021885b01822a24425414f80960f5401e80330f4e1acc3a185350d55043605981df0172283439b40a981aa00441ea87570dfe1ce40548311007e0dec0868a0c815303541ea87570e761ce437f8759002231b4460808b1536197c0548315061a0e4c53440a98eae1ce437d85d105a20d0c362403f8696246a009c04b007a1c2c1ba8a0d1d8605f2008c05b11e20134008864701aa0f5400981bd047235441db84d3120e1bdc37e85a28027035401e807d009a012c008867d0eae21042618239052223aa008c05b11e200f4385804d00fa012c06a863f07aa00fc42080110e6218bc647801300661aec35b814f044602a40ef82470f4e1e343a1817f094a1022054c04b157a02a20a7c04d07aa0c9c2f680f3076e29cc26985df1421004601e870b009a01f402585151082035433e868d0cfe39943ab8723132618bc00886c6807f00f4385804d00fa012c28a863f07aa053c420803f0e6218bc647801300661aec35b8179044602a42408d0b08461b8c2bd81568153012c28a803d0e16016c47580a90af611c43c9842e82f3013401e870b0096145431f801300b60c9c6cb85e90bda03d448a85c91a16349a0abc467012d053e06a803d0e16013403e804b0a2a1d0402d867d08ae19fc3ab88010e4615dc29c843116ee1b5421181df03b2210409980130de217242f08d8e81ef0e640f3833e81ab01f4025803d009a145407b886b01aa0104025804d01aa191c03e80f70a2a00f4116814f10d61c2c0bc81570e5e15dc2188b770b5203ec37786d50bd105e6026864700b625740258515007a110c2d4862d0ae6259c49c893500be0eec20241578096013406a864700fa03dc02d8515007a08b40a78f891b2221ac38583011326055c2e385e90cc61d8c65b8db106ee08fa0abc505009601343238515007a3e24435805b12ba1c2c4c984e10d8e15cc2bd8c8b12ce1d8c49c82db185e24d20a7c0f701aa00f4025807d02ae1cbc2bb8c69029d055e026803d009608b43238d971b22016c2b88801100a171c39685e90cc632dc76c414f809a00f4025807d01ee0354323886b0e161cbc2bb853916ee03ee0268d91009600f464789110026)) (q (ReplayFast.packedGroup 6 0x9141dd802c802f00540158a4d002e223c43f805910ea1c94418806d09fa0bea00bc02b149a005425a8059002e00040c1c8c90093300c49a40018fae0f441b78049000220e442586890d3634dc16d8040802f005402c802b002e232449a8aaf0ca2060c33e814702fe15042aa8481182a12ac1db86db07ce031c26686b301ce14c4134827c830724d400a8059119202ec2aa83b701aa08f408ec0e7018d025e18e84a9030604f4701809701e1005e5ec8016822b043408e80c6802f35d4015801501760d5c00b853107e608142568115099d081605d826b00fb2d242e880bb01aa0ebc03d826900f9005e00a802b149a2d2400b41838882045414080c6802f01640f380bb06ae09ac56f8d750e4a174406a83b7025a005c1d7820500f609a425e80190c7214d413e83e709ea38bc42588b906ce3b0460d822b055d005e06a812d0952045409e828101e2005c0c186790c2a0b3a135ca3700872d2406a402b802a1744172867d0056223c1e8823b047e0b9405d8043028e05fc11e8245110e0eec48782848057005401582e50cfa05042e883d1119200f6374803c8057145411d823f00da00542e880bb008608f412284b7150600ac4b3887d0af60c743838c4f04d6039c203402b8476091411e8a8305ca05fc0a3823f0ba202ec6d183bb0bf209ac1c6832f0e0d0056473801507fe00aa143c4b5004602a411f823b050e0a3c10d8b4f08dd0a9e2db81ea805700ac47d41a984ee02ec0d4403d860630f401e4015804e0054049c08306690056013801501260c4c10d8341054e21e2189c2e502fa0a1c054821b068211bc4b984b500460caa049c879002a08ec01381e7068202ec45988eb0902155418183b701250a9e4598ce311d5024e60f80d4802b009c1a08093054e21e410d84b511d6008c00a832a854f21e414382770176080c1538c4f0229024e43c802704760d0425a802311d60054192408581061d5a015c8e700550106328840080571d04020802b06de299a020c02b010a009c0bd8353108222cc066861b013900ae0428027008200ac1c740419082024c020829d819a22ca015c61b047609dc0154215819a21d2020c61b0b3a02ec13b82ad0b1a12ac02081090c5215341c180ef0311024e30d823b0b3a02ec04e809306a60fcc13b818b06760a741c6825f075d0216013884110f2071c5a48084838f0dbc69b81c6810b08ec475841910f2167405d864b090202144598555076e2f6406a408586c2021419d420d848a08f40bd859d017622dc1d8822901f6077c2c58613042a0832165c0d509a224240bf8f82804f009c47d40878a4e046411c804a804f021c18982cb105221040bd823d048a22cc54180cd004d0b2e11d884100960dc406682cb11650c4e04384b710522d2411d88eb0832368c03684fd10821c9420888b305f70d9c17ac4f518361ca4157801f06490b2e05d8277075a292a156c179043e077a043c08711f50a4660188c88353096c0428178810f20a447d8b49077a02ec1e181a9010e0a443158bd91082081406a83b710f223ac5f8857906ce2c34159862f06f2101408184850f290a46148867d06ce292a0f3c64d0b6506a61b88841168a15ac17d88b2830f3e3406a4087877a0f0c1a981a9010e04340b383af01b204540f381d107ee10940c381830102077c30a80b1055a0b3a0f3c72509ea21041b38ec11836015c72588b2810f0ef404384ad0771021e0f381d10626226c043842483cf0c4c06341a98176087c148817903be04341d78187022a0fdc0d489e503a2079c0fa82cb0a6212dc058862105ea0e6a1e1c0bb04ee062c1b083110676087c33e83c3075e35b414e43c384ee10cc3578d410c710a7608a833b04ee087c0ef83110176062c0c383f703ce07d403c80b104c60a721dec0a90476086c11e8245150611aa1ddca83015216d41d882b71b460ee608a84d284d7174405d838d071609ac33b8638800b1bb400243ad8cae00121d5ca75000909061208004874b0f8c00243a387ae00121c9ce590009021604280048243048400240cf819e0012178c2f1000901ee03d8004848b0914002417b8b3200120a0c141000900be0178004802300440bd41e183c200121c3c63500090e06275800483d707ac002437d802216fa1b5c60100090d8626f800486af1c3c002434f8caa0012119c011046508f611e80048337066c00243458be600121a0c72700090cfe719800486771ac4002430b879e0012180c3dd00090bae1a7800481c3038400242e59392001216dc011087d0b663d5800485a30c2c00240838106001215bc34500090abe00889968553131c002418f8022063a153c93d00090a465738004851f1284002428988e60012143c6cd000909f6336800484ef187c002426d90da001212dc979000902ee05d800484af1c7c002424d92ca0012123c3b90009090e0088dc2847f159c002423b8cba001211cc475000908d632d8004845f3d2400241a183420012116c49f000908a6351800484473dfc002421f8d0a0012016c02d0009080e73a80048403301c00241f18cc200120efced700090776501800483b70bac00241cf855e00120e5c641000906f670f80048373280400241ad9bb600120cbcc59000906362c18004831729b4002417f8bb600120bec69f000905e6301800482cf17d4002415f847600120abc2430009) (q (ReplayFast.packedGroup 6 0xc441ad80730d4d033e005802d03a2033c47888fb10f22acc25840e191e22104473890d11f5033e0e8827706a214ac03a8175034e27e40af829e815720a4258402d805a0ffc05540b1844a1522055c00b11e2023e4cc88fa8117002c42b890b0ede1cac17a407d9d5607cc00583f7084a10b404580810d4e01f430985e7020a0614058407d8b3a1a1c01b405b8aba1b04486403b8b3a179c02d402d80fa023c28380ab0cfa04ec0be8381019e052442088e71896023429a81f3007623cc01588eb0c961204371830311660d44016403b8a0e1c2c2bd8b590c1e204c01d864b0902342c1cb82dd035e1f0201dc51307da1adc589402d8c4200ec25788eb01c2192c24081a902ae080c088802c819f01f40558381011e21e4061c10709c902ae042807c811f002c4784013801605ec188801306d502361b68ab880fb002c478806591f6010e1b38e10805702ec11f827e802f21040e388fa80270f8416a400f9b46257444787f11191002e00580170026003c25a80430e0a0c6c18e802b075e008c57c40438016005c2e880430ba2020c00784ab130e038418e802b0881010e0418757032e04ec730402d81de03b40d1816d01860232015c11b0725005e005800f002e16dc015852703fe01f4120402b8016004c00b859d005a01942db8083096a02ec011808f07e600ac09d817d194612ac57c8167071a085c021408f80260a1c0054065801616dc2ce80130106003c05d80cf04ee062c18b83f3049a0e34047838b09220bdc3bd86130d4e02c465185950c5100b600580170b6e1674041800f0a3a00ac09d817d1946164c12989b50cea23441c181888057002c0418752802f002c04183350016004c25a80171166006601189aa802f1c2c0058013001e052425a80cf004600ac33e813b02fa005c42088e711e61064475857b0e621204325888918921afc1bc85af072e120c3e0401784ee003c04180bb0a3a188456f801719460c7c4f2815f003100ae533825a802f003c089851d0c42005a00cc95b04be18e41768168802f1ec4055863c80270d04005c02b0026003c13a802b002e002c0c88415001700ac009800f00d200ac009836706fe03a4007800b07e600b40328d2d0e0a0062016c37f01d2005c0f3800f02c600b45958119057103a6007834d0a520b9411d823d048a0b245418399067e0564373405b84c609b2026c415032100ae47d8415005500f60a3817f0a8100ae47d8013001e00ac01e805b0c36013404340af90820d74066407d821216ea026c371001e1cac192874701e619f421e87ed0436013202dc36700b601b44208d3706460c94115821d1836081c66b818e80b700ac459404381760e3465a838a807b167400780bb0a5208fc11d820d116e08f412284ab0762044c19f402b8b3a003c05d835104ee062c0bd8311055a0a8c14d84ab0b1a01bc131825f0e0e1a9c0588a77088203bc076859503a5005e014800e8027003c0098029002e23245478013001e00a400b88c9006202cc48f886b0e1618bc01381fd096e021a013c365186a058200bc829002e19f4009800f004e35b40434027896e35b40fe40178026003c00582e507e602ec1ab834d04d60054098807c802b12dc6d181fc8027239c013400f802a005c0078385010604842e8837f0b6e0a9c31286b3010a19f409d80130aa2016a009c017001e16dc00a837f05420a9c04181210476339c237400f802a003c48f8059116a2d2c007887b002a005c02c88b5008208ec17280af05e2051c0bf824500ee004a007c015001e223c0158059028900ae007888f17b2005c0158014801f003c00b801506fe016401e80770c360a8420a88c901d2010c02440e980b223241728048808708ec292845908de08e422d8039023e07442e0403d802a016400785d100862324112803d19c624d2021c1c7169620e2007c017002a0dfc02c80af00ee186c15081df0342010c33e8147045231b400785410c9a1f6406680e88087077c0d085d101760b941ab80d50436010c464893510fa040418e8de91649010e0ef8042815f005402c8017005a02bc33e814702fe03fc5e889350a822abc2aa84ab0b1a0edc4c3811c81ff05fc0a385d1017602a411d823d048a2a0c069854110fa163416240d386ce0b42057c059005a02ec1728357005624d42aa83b701aa2abc11e80e71506134a015c0bb06ae1744015402d8ba202ec4648bd906ae00ae13580190e0e162c2c681df1d2500662558a83039609a411e84bd0031005e00a801710f600ac0418341024222d414380408057005c43d8015123e016445a802b00822d2c0164041874e0ea447f801b008100ae00b801510f6016445a83a7075200ac28a804111fd005e00a80170ba200741a084b50046020c09080850cfa2ed414381e700b60894394820f0656040c5228c770aa1016e07f88b8802f005400b805b111e016443a8b4b00b221d441880cd0409016e00a85d100b620a402c88c9015e24d401ec2e50cfa00f2057c0590521016e00b806d002a09f4435805911921ba4057867d028e05fc2a082b7003624d40a98c4f1912016c07984db10061b7a057cc4f05ca24d402c88c90ba202ec02d80f301ce2a540e5831b04d208f410c807b097a049406a80af18be132c21580d284fb005c00a8c4f040b3aac02d402d81520b9411f823b0a4a0bc419d814702fe) (ReplayFast.packedGroup 6 0xae05485290232078419f89091a721cfc4f28705095a39841c382ca80430084015805b01c6223a02dc02b0042141c559883100b50086003806d00fa00ac1fc8507133221ac48f888f119218ec55f822b043a022c0108b910122334c229844b1575008610e822b020e141c25a855b00c6053c0ea83fd0fb62c640a882d7167a049c010408b800e041c2628ac50ab6024203ec0a7062205ec1a5829b1b82098450683fd036501b6047802b8056257444288571216071c478876f1d822c345048bd11a6e2ed410d80250ac219f40368129117d01b60538311069608b40de822f059e370414d883705de315a01dc7fb0dc100ae01d806d00562324547800701520fe404581a10956066c1a3807c811702a4073805880fb14342c6830080ef001c28f8a3c80db00ac47d40698df61c0c05c8e6080b3134c37b84d3120e1c0437e84ab15060d5c1d281471cc100ee175802b01ce002a015c0a901a500361a582eb014e0c440bd81ad053606e46e083b504c21bd462b400b85d602a415484d302ae2a0a003c02b0016001c0068341006f0db455c89ab07d500c66448c8f0bf50036003800d00560d34014800b012607cc1ca8031006e00640f38a8f0a0e1c2c45a8839154e02f439883631912323c07e849506461ed4099818114c60e5a01bc341000d00c6049834d03e60e54005803100322a3c036823f0052174405d88b510721cc41b18c89191e12541098133118202cc2918428803300641f54031847e02ec1c08257048e0e8c2ec823d155a0204088874e8057003400385d1003a0d04071805900160cca007c5691b2606346554007800e002c0068029001e00ac018895d119202c403440318052002c018803704e900c61b8834d0052002c067810b0136186c0ff832d062a0ad430a402b801e001c006800b0d721c941b88029001626cc067400f801a001c015800f0c3607f420a81b4801f001c0068029001e00ac0058031036a00de1b78b4706a900c6006837f03e60d3401485d100160e6418a86150e120c3c32986ff0a5a165c01b861d066d00ae007800703e600341a685d101761c2c0158031036a0b8418a813907321cc41f9837506720692015c8290e1607cc1a680290ba2002c0f3802b0116182c173830d062a1c2462b831b1c8e1f643fc402b9216215c1f5876f0055003e003800d0052003c01d88c9151e01a201dc23f007607cc1a6802900ee186c19681fd04f20c6203bc34d03e601dc11f807d012a2d2c17380ca812b08fc1a681f300ee01f45a8808b83e60b9c045407d8052002c1aa807c80ef148c0f7400f847e001c0f9800d069a002c385800f12ba00c405180a1012a259c27b80d1001625742e880bb0e62084a007c23f000e07cc006834d001e14ac0d3807701562d2c065c0bb0c160c542ec80fb059205e2055c82901170d3401485d10c160c3418a870918ae0a3203bc1f30052002c485885707d61dbc1aa864d00570acc192837501e60ae2007c007001a003c2ae84b703fa0dbc5a2400f847e00341a68029001602ec0078139032a00ac1aa83a3089d003e0f9800d069a174400580bb12aa13ec14286b307162a041f383750e26049472482c3022e0f02003c007111e313c003800d001e223c03b80591192002c4ae8107126a057426d4077847e00ec1fe800b0282018a01dc5d10176179c1a14007801a001c02c80e0805b0dc455c8112800f0034007800b000e0164016803b01560d5201dc61b001a0dfc2e8800b07220c3418a80a5007614bc34786231dee1bfc37e83490c3a13c2016c9990016016449588bf0ede34dc0454007801a003c1bf800b028200b44cc80770c360a8400380ab86de03a2003c1d10c3600ec2de848b000e31b2016c141001622fc016804383a2001a016c00b028222fc036888510ae1dbc3958b0d1a6e1ca41038c1b0206063a007c02d001e00341088bcf00b2002c067402d801e002c00681d1005a0164031402d801600b40558012805b1c94385800b000e047445f4013800e2e9443a400f80160034065801300b2003a009c70b019600b40908043111e041c6478aa7064e00f400988c90c5e0e22090c70b001600344ae811b0e4a04761a5830a805b1c2c006802d0086223c0838c8f154e0c9c25b85f90c5e0d2c1c488c8805b003429a800b1216215c4ae8885005a0da4132834b02f60c4411a40cb801600340a0811b1332032a08dc95d0ede34dc016411388c62572065c23f0e1600342e880bb111e232408387310426323c4b3832707121da41bb8b66805b242c42b895d117e22143b78323064a2d14012821d01ea1584065400d805a00343c2849702260b646254113810604ec3a8410982ea048a082c78503d5003600688fb001603fe5c088f081df08cc396866481c3002c06dcb81019f242c42b80cd117d02960e8861b0b7600ee0e8861b0b22029430a86a7072100d6290858f026e10d42dd400d801a23ec00588f11082239c3fc88b2801b00b401a800b0c3600340708410801b00b401a80cf0016003406d895d01c605ba006c02d0c3600ec0fb800b009e004c1c186a702fe0204006816a806b033c07788fb10520d4413b800b01760c440bd8035040103be067802d11f60744005872501de036e1b780e901b503be00584b100261dbc4db40ed905223ea074cba710f620c448640db9216215c06d40738c36)))) (q (q (ReplayFast.packedGroup 6 0x212c01183408003003400e800112ba22fc0158a8f002900ae00e811b000300740068001000e001404f8d7b0496099c5a58030800300740068001000e1c4435d80051e363b9c5268051006e21ac49a888f0496232403b8aaf0cfa00bc0154037800e1c4435d80051e363b9c39282851bfa13d401b8267125a216c6758e690d02348201bc0070e221aec6fe8573096e00146d185f91bae0dd404f84a90e4213c4198813f0c2a0e7c1fe807b005500c60038005069a027c6bd80bf1b4624d42448966800300740028a4d03222a3c43a88b5000100ae002802b01e62c34073402f818208f406b402b800e1c84254809f022a031c44d812d146e025c09e8e0300d2151c078401d800e00140068029149a0d2c38886bb0c6612dc7738431001e17e400c83b30902348417f83051e261a4c34a8683186620046c24019926a21fc47f884b038d00360068007000a021433e8d2111d5003601f8019001a23ec00380051e36239c42081f30e4a1aec6eb8c69096e0dd401d800709020c2445c4019801a00640028da3126a223c55788c88033001c25b835311f603b46eb8375009e02d41cd400d91e2003c00684b703e604641a8867b073a27ac0e483f6801b0034007cda30e29003625b80ed11f6001c0bd83110e221aec21886331dce21040028a4d04e61c946eb8dfd09ea0dd42bf804f07fa0b5c019867d0d020b3c16a8c2718660aac0cf86e100b202dc1db8e0111d50016017800507fe003c006801d003200dc0188ac1005500c600281eb0702148c03881390e42228438183a316990066003801d0c6600a4386800503e601c42e78a0706820064372803900ba001a015c007068e255200ec3f9096a02a4294864f003a00ac00386bb0c661c347738431148a12745fc807f0aa2011c34180f88057001c1a381ba803b001c00281db03c202a41c081f107462a0c66c8347065100360078005001a0ffc018801d005500c6003802b0d7618cc386803111e2141c4208ee7116600e600386bb007900c6003835100ea029c0f98a4104e20bf401586bb0c661c3477384310dc2121c4208030801b003c00280a90a520784532864f001a0a9c01c80f306da088c09d817d189500e60548db8801f003c017c0930009007604688f0801f00141ff801d001e001c015834712aa038c443401d805e0014390801d001e001c35d8005005600e4016c007020e18cc0164039800e1c4435d86331dce215c011c023007100f628f83030dc100e600387110d7610c43198c8f0c5e14f41ed8322805f003c43c802b018623c2016cabf057a0c92015c3410009003e00280a901060d04042819702763e6c0f2400d83b6001c1a388f28017313c4434005800a002c35c8007000a00e40368005801e00b4015800d04ea00bc0058005019e15a42074005800e00340ff852b0016029c1a88004805f003430d81ff0a5607142dd402b801a09d400580af005500b6007800b005a00ba002c0750da60014084402f86e600bc06d402d83c202a4006800b06e60bc41b88187048a2a0c1a2400f801e002c5c08462804315a4231400f801a002c292802104710036016800f12ce002c19e8007005a003401cc28911922a3c0f080a9001629643f680f30436336406a84ab007900b6006800b005a00e41b880291572033a01cc1e106e202a42b2874d0cfa035410d8d6a805b002c057800d001600ac045800b005a0032015c007051222ca007c00d001e002c47d834d00e21c8409c8a7703f6070c1bd8f0706ca0c742608ab912b9003e006800b0056148c005807d01fe0d340388721027207ec0e18703169a01ac0b980f30072033c283800e81172e0445f407d801600b62b28bc3005d003600586f9001600346ba887b10620852006c00b005a002c2b2801317860032036c88f189e002a015cb1f004303cc5de40139aea21e2005c01300420644009828b00150086010800b0056186c0fe88fa8057001c005802f119218ec010806d12ba074447d84b3002213dc24d8731188e31a46d883750b961ccc15c40138042002c0098b4b005501ce181873c80db14ac08c82388057001c010800b002618ec295802b03fa186c392800703fa186c1a681d10d762f4c1ba8c69073215cc17e86e108f216e2015c00b00560084009884111ce01563fc88f080271054003852b03a200bc01588bf0c160c3418a8615014a0d9c3958a4b116619f41a68a0d061e04d4421829502e20b4c634819d12ad002e00980550016064202ac0130042015202dc61b06fe0e4418686150b221a3c104862280ab002c464805b03a20152005c88f00da002c071895c8017002c17580e680db01f447d40138042004c5a5805b0085004e0108415002601f402d805390ea2e9445f4013882a074402d80530962004a029c05b00a622fa02dc0a90a4a0bc426a866f0999014e003884103a218cc38680730e4a1aec6eb8761037e014c33e824880a705ec05380c5015223c2010c02100a601b45a881b500b60082038c34d0e4204e45ab852300e2274c2a5406d804201b402dc05b11f501b60038021005e07cc1a681fd096e14341bf806387320c34137861480b72664029c00703e6016c4ae82890a520464464863b00560894181828300a623ec1a68176805707cc015405b882a001c0f9802f005622fc31d805b0ede0c94079842502860ae202dc1f311e2) (ReplayFast.packedGroup 6 0xfa466088a71a0e1ad430b85cd06ea0d641d087c705fa08dc282400b8002000c00c882903fe041400f8007000a002c010c8b909fe22cc1a689608033000c00080190042024c4644021800a135c4dd8093000e001449a88fb0696258200cc829000e001400184d713761c3400081050d7618cc7738019119222e441c887509e60fa46608e210a9e1ad430b812b0b9a0b8c12c80330f8e1a442824019800e001400184d713761c3400081050c661aec00c893507d238846838617024a0dd412888bd11f50066001800100320dc40108007000a135c4dd834b12c2313c43f4021900e21e200cc007000a1c9463485810d761c3431984f306ea3b9c0e884b1036623ac1f486b50355000e00080030032199c4604019803220a404984468033041400f801906e2008445a8014804307fc0054015800e1c9435d870d09e631a42ac8c1b1d52005200cc1050032007e0f688fa8033021c0ff8005001622fc3058315006a1852005c00701be1862001c0010032216c00580030126259a005c00b000e00446eb8375118207440d988f28033000400c8093003e001c35d8829111e00b44ae401f8a3212a47cd84ce803300640008105003e1be439280208047006c285888480430dc40108748803f006400081050df2001c0008005013e001c39284a90a321aec444857309d20f9449f80e5023d00660038001020a1aec00c88c90e4a22242b98053002f074400285190952005c1d585b9062a124a00cc00703a204140028311002e006448f888f12ba006c083864917a60dd40d988fa8033001c18881d10e4a182c5e98375036623c200bc007013e146425483ab127e089c0e78f790b1210e474786f303f100560df8ac68007001c34987250e7a2f4c6348bab05fe0c140df853708d21612000c00107fe001c00a8001000a027c00b800300320074288896d000e18cc28884811e262cac46487ed06ca296455c8d57004a08744ae8b3d1af61f6c4b383e9058e1ebc1be827b18390076002893511fe212c06688b8803314341bf804d000e07cc1a680628007001c00b8005149a25b4001801d004600dc44788310199000e0038005149a25b400b8051002a00040138003003205144474019800e18cc2408f131806071c4644003800e009c240800512da143404f8003111e1d7401c88751d82081c60d8d370e522f740754003800e12040018107157e2c344648bdd15420e22001c0070c661204789801f0aaa30545ee83b707d2000c00c895d12ce12a4017802b152a0c9c092821b09e2087c1a786d0805f2be44ae401986ce006200fc0070c66120478988c9117e0d9c3958b0d1d82034c1038c1b1a6e2ed402b801f04160edc018402b800e017c07a83210296040471f815504aa12fa00cc0070aaa18cc2408f13040e0062013c007000a25b449a887f109622e41b38b0d040e306c69b8bb50e52040c3fb40038006007c26d8a95186207640974019800e12045ee8c1b1a6e009c00f82da802f005c5958714802f001400a8029149a0004286837f06962a9413980170032001c2408633149a06644b6841506c62a9c447801f052600bc5d3896700562572017c00705be05342f8402b8192045443e4019800e0d2c014850d06fe001404f817b06220e640ea81f507fa342c0e0826100ce15cc38280f700f2139c08a8532802f00540148005069600041bf8935003205ec1888a09073216840fa83fd022a0ba200ac00107fe001c0008005002e05240158051002a14444b688fb007600bc4f9803c8077001c4b68841053900be00380050a2225b4420814911661fe41b38b0d17a223c439482d1003e19f43d4810d005e036441f402b800a0054420803b000e00ac00a8511000a25b4139814911f600f6003863306de1a4c5a88207183634dc1cb850500ae1e743ef8a7f048608c4030403b800e1444386896d090218cc38a83710aca081c60d8d37165202b42d886eb03ae1b1c6ac8d18802f0014526801710f100de557801c802f005c00a88fb116615541db899901a623c200bc03b006e21e4003800512da005a01dc0130e2900de003800512da005401b888f17b20c440bd82cf054a00e6447875d0e562c3460d8bcb0f360d7c00f80dd021d00de47d800704e600144b6884119ae13d41b38b0d1d822e9c60d8d37176a1e6c00f82db041600c61638ed88057001c188817b06a207cc30c86a700de020414c845d0599009e26d8c310a85008e49a8d7510fd0076464800f9aea21d2000c007001e000438880050a0e1aec3198ee7003a0d04011884b002a00e41584023800e1c4435d84310902348478986e103321a5434183050f421b1c61981b11a15007600380010d7618cc00e8027090234841608022804f0014071887e80471b8415f8322803b0d04007c001003a003c17c81b511f5003e00387110d7618cc77384b7003a0014011886b126a1204370800f11f623240fe8bdd060e009a007c00f0821008e4cc8000803b001c00080050d7618cc00e801905822d441d98d21111e0afc127401d800e000400e84b70a0e1c4435d86331dce10c401580231a42266444788c9020e017c2aa849d15422a5412e83bf0f7603ba015c34b001e17e2011c4b5000a24d42d08a08803b01940004015800a23aa006c00711ba1bbc2a240018002001c0068d210cfa0212006c0070e221aec3198ee7000a)) (q (ReplayFast.packedGroup 4 0x46003800511720dbc43a800d0e1a3c6c00888c107d22ed445a88390e562c347608ba7020608843cb878d036e1f1c22682970e961bbc41d82bb10be14fc1af4011800e001404f86bd08ed0036003809f13761af401140038002000c0068015151e001c35d870d000a027c082893511f60d34398815b0ec200442b98098802b001c0068003000201cc00386bb0e8218ec139870d000a375c1ba8ee700320dc400e80cd002a13fc0104019800e07fc31d8087002e3aac15c401790820152006c007000618ec0008005003205bc35d800d06061b7433e81cd00910036003800502de006c31d870d020a21ac49a800d189e005a006c00700be1aec77383e905be003468d86b511563bba00bc731000e00440b78005020a24d402f886b003618ec35d870d0ec631a47048573002e25740838b1918ea202c40784ed0f7e1b8424281e28033001c001863b000a002c00c84d713760084066801e8043001c022804705e6212a00fc007000a000c00580190e4a31a42c08001008612d41b387250e92306c24c8a4a8033001c002800300161c940008dd718d206fc00c83710029006641485730e82010c00b899514122f4460d85370d222b1a005c04110f5000e0038001000a000c00c800b0042001c1a880290c661aec0ff870d000a3b9c47d878511d6) (q (ReplayFast.packedGroup 3 0x9d400080030c3600140ee88fa800b00040048003000e0e3c420800703fe0014005837507060d7430a860b001a03340258016801b22fc04383670e562c3457e8a088017210400388e71166033400c4007882a001c1a8827303fe186c002809f09620c441d086a707d61af40f4400980060004002800902de002c044800d0126060a006cc4f0029002e0008009012623ea004c0010006186c0098009000e18cc002800100060034008809f1702118c35e800f00160334010885a8023004c001800102ca00545a58010802b016c00340138026105400081d10006186c04e8353009e0c440bd83750d4e020416a867d0325) (ReplayFast.packedGroup 0 0x80030012)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  intro h26 h27 h28 h29 h32 h56 h58 h60 h64 h93 h94 h96 h110 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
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
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2425682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3742,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u96 Z804 96),(R Z1842 u164 164),Z2590⟩,⟨⟨Z287,Z3949,Z287,Z287⟩,(R (R Z995 u28 28) u148 148),(R u56 Z2028 56),(R u56 Z2755 56)⟩,⟨⟨Z453,Z4080,Z453,Z453⟩,(R u56 Z1189 56),Z2232,(R u121 Z2942 121)⟩,⟨(R Z621 u5 5),(R u96 Z1588 96),Z2394,(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z869 26),Z1868,Z2642⟩,⟨⟨(R u71 Z320 71),Z3970,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1021,(R u57 Z2076 57),Z2786⟩,⟨⟨(R Z490 u90 90),Z4100,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u26 Z1305 26),Z2256,(R u121 Z3041 121)⟩,⟨(R Z699 u94 94),(R u96 Z1657 96),Z2437,Z3384⟩⟩,⟨⟨⟨Z88,(R Z3905 u27 27),Z88,Z88⟩,Z903,(R u101 Z1898 101),(R u56 Z2659 56)⟩,⟨⟨(R Z360 u136 136),Z3991,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1091,(R (R Z2141 u58 58) u170 170),Z2821⟩,⟨⟨Z540,Z4118,Z540,Z540⟩,Z1389,(R Z2299 u173 173),Z3158⟩,⟨(R u71 Z736 71),Z1728,(R Z2487 u110 110),Z3488⟩⟩,⟨⟨⟨Z162,Z3926,Z162,Z162⟩,Z948,(R u101 Z1938 101),Z2700⟩,⟨⟨(R u1 Z402 1),Z4012,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1145 7),Z2198,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨Z577,Z4140,Z577,Z577⟩,(R (R u29 (R Z1473 u25 25) 29) u157 157),Z2343,(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z779 u32 32),Z1760,Z2548,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z817 1),Z1847,Z2594⟩,⟨⟨Z291,Z3953,Z291,Z291⟩,Z1000,Z2033,Z2762⟩,⟨⟨(R u26 Z457 26),Z4084,(R u26 Z457 26),(R u26 Z457 26)⟩,(R Z1203 u32 32),Z2236,Z2999⟩,⟨(R (R Z646 u69 69) u93 93),(R Z1605 u93 93),Z2409,Z3317⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,Z877,(R u37 Z1876 37),Z2646⟩,⟨⟨(R u71 Z328 71),Z3974,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1046 u5 5),(R u121 Z2093 121),Z2798⟩,⟨⟨Z497,Z4104,Z497,Z497⟩,(R (R (R u26 (R Z1313 u25 25) 26) u58 58) u154 154),Z2264,(R u57 Z3111 57)⟩,⟨(R (R Z703 u94 94) u110 110),(R u37 (R u1 Z1672 1) 37),(R (R Z2456 u64 64) u176 176),Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z912 u90 90),Z1905,Z2663⟩,⟨⟨(R u71 Z364 71),Z3997,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1115,Z2147,Z2847⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,Z1393,(R u101 Z2320 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z745 71),Z1735,(R u57 Z2497 57),Z3501⟩⟩,⟨⟨⟨Z181,Z3930,Z181,Z181⟩,Z958,(R u37 (R u7 Z1962 7) 37),(R u37 Z2712 37)⟩,⟨⟨(R u65 Z422 65),(R Z4037 u27 27),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1161 71),Z2218,(R u57 Z2921 57)⟩,⟨⟨Z586,Z4146,Z586,Z586⟩,(R u29 Z1509 29),Z2348,(R (R Z3236 u64 64) u191 191)⟩,⟨Z788,Z1773,(R (R Z2563 u58 58) u178 178),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z843 65),Z1857,(R Z2615 u179 179)⟩,⟨⟨(R u7 Z304 7),Z3959,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1008,(R Z2058 u120 120),(R u56 Z2767 56)⟩,⟨⟨Z467,Z4088,Z467,Z467⟩,(R u96 Z1219 96),(R u60 Z2240 60),(R u57 Z3010 57)⟩,⟨Z653,(R u96 Z1642 96),Z2418,Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3895,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u26 Z881 26),(R u37 Z1885 37),Z2650⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3980,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1073 u69 69) u93 93),(R u121 Z2106 121),(R Z2803 u120 120)⟩,⟨⟨Z522,Z4108,Z522,Z522⟩,Z1370,(R Z2274 u124 124),(R u57 (R u29 Z3118 29) 57)⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1698 65) 101),(R (R Z2461 u64 64) u176 176),Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3918,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z917,(R u37 Z1910 37),(R u60 Z2667 60)⟩,⟨⟨(R u71 Z368 71),Z4004,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1126 u94 94),(R Z2167 u122 122),(R Z2856 u120 120)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4130,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R u96 Z1437 96),Z2332,(R (R Z3205 u110 110) u122 122)⟩,⟨(R u71 Z751 71),Z1751,(R u121 Z2516 121),Z3524⟩⟩,⟨⟨⟨Z185,Z3938,Z185,Z185⟩,Z969,(R u101 (R u71 Z1988 71) 101),(R u101 Z2729 101)⟩,⟨⟨Z436,(R Z4041 u27 27),Z436,Z436⟩,(R u71 Z1169 71),Z2222,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185)⟩,⟨⟨Z595,Z4152,Z595,Z595⟩,(R u26 Z1519 26),Z2354,Z3253⟩,⟨Z795,Z1799,Z2570,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3773,(R u65 Z33 65),(R u65 Z33 65)⟩,Z859,Z1864,Z2627⟩,⟨⟨(R u7 Z315 7),Z3966,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1017,Z2064,Z2771⟩,⟨⟨Z479,Z4092,Z479,Z479⟩,(R Z1231 u120 120),Z2250,(R u121 Z3037 121)⟩,⟨Z668,(R u96 (R Z1653 u94 94) 96),Z2430,Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3899,(R u65 Z69 65),(R u65 Z69 65)⟩,Z891,(R u101 Z1891 101),(R u60 Z2655 60)⟩,⟨⟨(R u7 Z341 7),Z3987,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1077,Z2126,(R u56 Z2810 56)⟩,⟨⟨Z529,Z4114,Z529,Z529⟩,Z1384,(R u37 Z2281 37),(R u121 Z3136 121)⟩,⟨(R u7 Z720 7),Z1723,(R Z2483 u110 110),Z3469⟩⟩,⟨⟨⟨Z158,Z3922,Z158,Z158⟩,(R Z938 u27 27),(R u101 Z1932 101),Z2689⟩,⟨⟨Z387,Z4008,Z387,Z387⟩,(R u7 Z1135 7),(R Z2191 u171 171),(R u56 Z2875 56)⟩,⟨⟨Z573,Z4134,Z573,Z573⟩,(R (R u29 (R Z1469 u25 25) 29) u157 157),Z2339,(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨Z765,Z1755,(R u121 Z2529 121),Z3613⟩⟩,⟨⟨⟨Z189,(R Z3943 u27 27),Z189,Z189⟩,Z976,Z2011,(R u101 Z2746 101)⟩,⟨⟨(R u26 Z446 26),(R Z4045 u27 27),(R u26 Z446 26),(R u26 Z446 26)⟩,(R u71 Z1175 71),Z2228,(R u121 Z2938 121)⟩,⟨⟨Z599,Z4160,Z599,Z599⟩,(R u29 Z1569 29),Z2386,Z3261⟩,⟨(R u96 Z800 96),Z1818,Z2583,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3743,(R u1 Z5 1),(R u1 Z5 1)⟩,Z806,(R Z1843 u164 164),(R Z2591 u122 122)⟩,⟨⟨Z288,Z3950,Z288,Z288⟩,(R (R Z996 u28 28) u148 148),Z2029,(R u56 Z2757 56)⟩,⟨⟨(R u26 Z454 26),Z4081,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u56 Z1195 56),(R u60 Z2233 60),(R u121 Z2943 121)⟩,⟨Z626,(R u96 Z1589 96),Z2401,(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z873 26),Z1869,Z2643⟩,⟨⟨(R u71 Z321 71),Z3971,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1022,(R u57 Z2080 57),Z2788⟩,⟨⟨(R Z491 u90 90),Z4101,(R Z491 u90 90),(R Z491 u90 90)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58) u154 154),Z2258,Z3105⟩,⟨(R Z700 u110 110),(R u96 (R Z1658 u94 94) 96),Z2439,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3906 u27 27),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z906,(R u101 Z1899 101),(R u56 Z2660 56)⟩,⟨⟨(R u71 Z361 71),Z3992,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1094,(R (R Z2142 u58 58) u170 170),Z2824⟩,⟨⟨Z541,Z4119,Z541,Z541⟩,Z1390,(R u101 Z2313 101),Z3178⟩,⟨(R u71 Z739 71),Z1729,Z2488,Z3491⟩⟩,⟨⟨⟨Z164,Z3927,Z164,Z164⟩,Z950,(R u101 Z1941 101),(R u37 Z2703 37)⟩,⟨⟨(R (R Z410 u25 25) u137 137),Z4015,(R (R Z410 u25 25) u137 137),(R (R Z410 u25 25) u137 137)⟩,(R u7 Z1146 7),Z2203,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨Z579,Z4141,Z579,Z579⟩,(R u29 (R u26 Z1505 26) 29),Z2344,(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z782 u32 32),Z1761,Z2551,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z821 1),Z1852,Z2606⟩,⟨⟨Z293,Z3954,Z293,Z293⟩,Z1002,Z2048,(R u56 Z2764 56)⟩,⟨⟨(R u26 Z459 26),Z4085,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1209,(R u60 Z2237 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R Z649 u69 69) u93 93),(R u96 Z1638 96),Z2411,Z3318⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u26 Z878 26),(R u37 Z1879 37),Z2647⟩,⟨⟨(R u71 Z330 71),Z3975,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1050,(R u121 Z2096 121),Z2799⟩,⟨⟨Z500,Z4105,Z500,Z500⟩,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2267,(R u57 (R u29 Z3112 29) 57)⟩,⟨(R (R Z704 u94 94) u110 110),(R u37 (R u1 Z1677 1) 37),(R (R Z2458 u64 64) u176 176),Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3915,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z914 u90 90),(R u37 Z1906 37),(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨(R u71 Z365 71),Z3998,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1118,Z2158,Z2850⟩,⟨⟨Z547,Z4123,Z547,Z547⟩,(R u96 Z1425 96),(R u101 Z2322 101),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u71 Z746 71),Z1737,(R u57 Z2499 57),Z3505⟩⟩,⟨⟨⟨Z182,Z3935,Z182,Z182⟩,Z961,(R u37 (R u7 Z1971 7) 37),(R u37 Z2716 37)⟩,⟨⟨(R u65 Z424 65),(R Z4038 u27 27),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1163 71),Z2219,(R u57 Z2923 57)⟩,⟨⟨Z587,Z4147,Z587,Z587⟩,(R u29 Z1510 29),Z2349,Z3245⟩,⟨(R u96 Z790 96),Z1787,(R (R Z2565 u58 58) u178 178),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z845 65),Z1858,(R Z2616 u179 179)⟩,⟨⟨(R u7 Z305 7),Z3960,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1009,(R Z2060 u120 120),(R u56 Z2768 56)⟩,⟨⟨Z470,Z4089,Z470,Z470⟩,Z1220,Z2241,(R u57 Z3011 57)⟩,⟨Z659,(R u96 Z1650 96),Z2420,Z3324⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3896,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u26 Z882 26),(R u37 (R Z1888 u5 5) 37),(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨Z334,(R Z3982 u27 27),Z334,Z334⟩,(R (R Z1074 u69 69) u93 93),(R u121 Z2109 121),Z2806⟩,⟨⟨Z523,Z4109,Z523,Z523⟩,Z1378,(R Z2275 u124 124),(R u57 (R u29 Z3123 29) 57)⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1703 65) 101),Z2468,Z3443⟩⟩,⟨⟨⟨Z141,Z3919,Z141,Z141⟩,Z918,(R u37 Z1911 37),Z2676⟩,⟨⟨(R u71 Z369 71),Z4005,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1127 u94 94),(R (R Z2168 u110 110) u122 122),(R Z2857 u120 120)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4131,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R (R Z1444 u90 90) u124 124),Z2333,(R (R Z3206 u94 94) u122 122)⟩,⟨Z754,Z1752,(R u121 Z2519 121),Z3525⟩⟩,⟨⟨⟨Z186,Z3939,Z186,Z186⟩,Z970,(R u101 (R u71 Z1997 71) 101),(R u101 Z2732 101)⟩,⟨⟨Z440,(R Z4042 u27 27),Z440,Z440⟩,(R u71 Z1171 71),Z2223,(R u121 Z2935 121)⟩,⟨⟨Z596,Z4153,Z596,Z596⟩,Z1520,Z2382,Z3258⟩,⟨(R u96 Z796 96),Z1813,Z2573,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3774,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z864,Z1865,Z2630⟩,⟨⟨(R u7 Z316 7),Z3967,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1018,(R u57 Z2067 57),Z2773⟩,⟨⟨Z481,Z4093,Z481,Z481⟩,(R u121 Z1276 121),Z2251,(R u121 Z3038 121)⟩,⟨(R Z678 u142 142),(R u96 (R Z1654 u94 94) 96),Z2432,Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3900,(R u65 Z70 65),(R u65 Z70 65)⟩,Z894,(R u101 Z1892 101),(R u60 Z2656 60)⟩,⟨⟨(R u7 Z342 7),Z3988,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1083,Z2135,(R u56 Z2811 56)⟩,⟨⟨Z531,Z4115,Z531,Z531⟩,Z1385,(R u37 Z2284 37),(R u121 Z3137 121)⟩,⟨(R u7 Z722 7),Z1724,(R Z2484 u110 110),Z3471⟩⟩,⟨⟨⟨Z159,Z3923,Z159,Z159⟩,(R Z943 u27 27),(R u101 Z1934 101),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u1 Z389 1),Z4009,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1137 7),(R Z2193 u171 171),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨Z574,Z4135,Z574,Z574⟩,(R (R u29 (R Z1470 u25 25) 29) u157 157),Z2340,Z3211⟩,⟨Z771,Z1756,(R u121 Z2532 121),Z3632⟩⟩,⟨⟨⟨Z190,Z3946,Z190,Z190⟩,Z982,Z2022,Z2748⟩,⟨⟨Z447,(R Z4048 u27 27),Z447,Z447⟩,Z1177,(R u60 Z2229 60),(R u121 Z2939 121)⟩,⟨⟨(R u29 Z605 29),Z4161,(R u29 Z605 29),(R u29 Z605 29)⟩,(R u96 Z1584 96),Z2388,Z3262⟩,⟨(R u96 Z801 96),Z1822,Z2586,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3745,(R u1 Z15 1),(R u1 Z15 1)⟩,Z811,(R Z1844 u164 164),(R Z2592 u122 122)⟩,⟨⟨Z289,Z3951,Z289,Z289⟩,Z997,(R u56 Z2030 56),Z2758⟩,⟨⟨Z455,Z4082,Z455,Z455⟩,(R u56 Z1198 56),Z2234,(R u121 Z2944 121)⟩,⟨Z629,Z1597,Z2404,(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3820,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u26 Z875 26),(R u37 Z1873 37),Z2644⟩,⟨⟨(R u71 Z322 71),Z3972,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1023,(R u57 Z2083 57),Z2796⟩,⟨⟨Z493,Z4102,Z493,Z493⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58) u154 154),Z2260,(R u57 Z3106 57)⟩,⟨(R (R Z701 u94 94) u110 110),Z1659,Z2444,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3912,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z909,(R u101 Z1901 101),(R u60 Z2661 60)⟩,⟨⟨(R u71 Z362 71),Z3993,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1102 u150 150),(R (R Z2143 u58 58) u170 170),Z2832⟩,⟨⟨Z544,Z4120,Z544,Z544⟩,Z1391,(R u101 Z2316 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z740 71),Z1732,(R u57 Z2490 57),Z3496⟩⟩,⟨⟨⟨Z178,Z3928,Z178,Z178⟩,Z952,(R Z1957 u110 110),(R u37 Z2706 37)⟩,⟨⟨(R u65 Z415 65),Z4016,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1148 7),Z2205,(R u57 Z2919 57)⟩,⟨⟨Z581,Z4142,Z581,Z581⟩,(R u29 (R u26 Z1506 26) 29),Z2345,(R (R Z3234 u64 64) u191 191)⟩,⟨Z785,Z1763,Z2560,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z830 1),Z1853,Z2607⟩,⟨⟨(R Z296 u69 69),Z3955,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1003,Z2052,(R u56 Z2765 56)⟩,⟨⟨(R u26 Z460 26),Z4086,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u96 Z1210 96),Z2238,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z651 u69 69) u93 93),(R u96 Z1639 96),Z2414,Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 Z879 26),(R u37 Z1880 37),(R u56 Z2648 56)⟩,⟨⟨(R u71 Z331 71),Z3978,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1053,(R u121 Z2100 121),(R Z2800 u120 120)⟩,⟨⟨(R Z514 u27 27),Z4106,(R Z514 u27 27),(R Z514 u27 27)⟩,Z1368,(R Z2270 u124 124),(R u57 Z3116 57)⟩,⟨Z705,(R u37 (R u1 Z1678 1) 37),(R (R Z2459 u64 64) u176 176),Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3916,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z915 u90 90),(R u37 Z1907 37),(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨(R u71 Z366 71),(R Z4000 u27 27),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1123 u94 94),(R (R Z2164 u110 110) u122 122),(R Z2853 u120 120)⟩,⟨⟨Z548,Z4128,Z548,Z548⟩,(R u96 Z1426 96),(R Z2325 u110 110),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z748 71),Z1749,(R u57 Z2503 57),Z3506⟩⟩,⟨⟨⟨Z183,Z3936,Z183,Z183⟩,Z964,(R u37 (R u7 Z1973 7) 37),(R u37 Z2719 37)⟩,⟨⟨(R u65 Z427 65),(R Z4039 u27 27),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1165 71),Z2220,(R u57 Z2924 57)⟩,⟨⟨Z593,Z4148,Z593,Z593⟩,(R u26 Z1517 26),Z2351,Z3246⟩,⟨Z791,Z1788,(R (R Z2567 u58 58) u178 178),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3769,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z849 65),Z1860,(R Z2618 u179 179)⟩,⟨⟨(R u7 Z306 7),Z3961,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1011,(R Z2061 u120 120),(R u56 Z2769 56)⟩,⟨⟨Z473,Z4090,Z473,Z473⟩,(R u96 Z1222 96),(R u60 Z2242 60),(R u57 Z3013 57)⟩,⟨Z664,(R u96 Z1651 96),Z2424,Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3897,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u26 Z884 26),(R u101 Z1889 101),(R u56 Z2653 56)⟩,⟨⟨(R u7 Z339 7),Z3985,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1075 u69 69) u93 93),Z2117,(R u56 Z2807 56)⟩,⟨⟨Z525,Z4112,Z525,Z525⟩,Z1379,Z2276,(R u57 (R u29 Z3124 29) 57)⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1704 65) 101),Z2478,Z3445⟩⟩,⟨⟨⟨Z155,Z3920,Z155,Z155⟩,Z921,(R u37 Z1912 37),Z2677⟩,⟨⟨(R u71 Z370 71),Z4006,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1128 u94 94),(R (R Z2169 u110 110) u122 122),(R u56 Z2862 56)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4132,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R u29 Z1457 29),Z2335,(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨Z758,Z1753,(R u121 Z2523 121),Z3545⟩⟩,⟨⟨⟨Z187,Z3940,Z187,Z187⟩,Z971,(R u101 (R u71 Z1999 71) 101),(R u101 Z2736 101)⟩,⟨⟨(R u26 Z443 26),(R Z4043 u27 27),(R u26 Z443 26),(R u26 Z443 26)⟩,(R u71 Z1172 71),Z2224,(R u121 Z2936 121)⟩,⟨⟨Z597,Z4156,Z597,Z597⟩,Z1553,Z2383,Z3259⟩,⟨(R u96 Z798 96),Z1814,Z2579,Z3668⟩⟩⟩,⟨⟨⟨⟨Z35,Z3810,Z35,Z35⟩,(R u26 Z866 26),Z1866,Z2639⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3968,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1019,(R u57 Z2070 57),Z2778⟩,⟨⟨Z484,Z4094,Z484,Z484⟩,(R u121 Z1277 121),Z2253,(R u121 Z3039 121)⟩,⟨Z683,(R u96 (R Z1655 u94 94) 96),Z2434,Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3901,(R u65 Z71 65),(R u65 Z71 65)⟩,Z897,(R u101 Z1895 101),Z2657⟩,⟨⟨(R u7 Z343 7),Z3989,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1087,(R (R Z2138 u58 58) u170 170),(R u56 Z2813 56)⟩,⟨⟨Z535,Z4116,Z535,Z535⟩,Z1387,(R u37 Z2285 37),(R u121 Z3142 121)⟩,⟨(R u7 Z723 7),Z1726,(R Z2485 u110 110),Z3472⟩⟩,⟨⟨⟨Z160,Z3924,Z160,Z160⟩,Z945,(R u101 Z1935 101),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u1 Z392 1),Z4010,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1139 7),(R Z2194 u171 171),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z575,Z4138,Z575,Z575⟩,(R (R u29 Z1471 29) u157 157),Z2341,Z3226⟩,⟨Z773,Z1757,Z2541,Z3633⟩⟩,⟨⟨⟨Z247,Z3947,Z247,Z247⟩,(R (R Z992 u28 28) u148 148),(R u56 Z2023 56),Z2753⟩,⟨⟨(R u26 Z450 26),(R Z4049 u27 27),(R u26 Z450 26),(R u26 Z450 26)⟩,Z1182,Z2230,(R u121 Z2940 121)⟩,⟨⟨(R u29 Z609 29),Z4167,(R u29 Z609 29),(R u29 Z609 29)⟩,(R u96 Z1585 96),Z2389,Z3263⟩,⟨Z802,Z1831,(R Z2588 u122 122),Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z814 1),Z1846,(R Z2593 u122 122)⟩,⟨⟨Z290,Z3952,Z290,Z290⟩,Z999,(R u56 Z2031 56),Z2760⟩,⟨⟨(R u26 Z456 26),Z4083,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u56 Z1201 56),(R u60 Z2235 60),(R (R u121 Z2945 121) u122 122)⟩,⟨Z632,Z1598,Z2408,(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,Z876,(R u37 Z1875 37),Z2645⟩,⟨⟨(R u71 Z327 71),Z3973,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u29 Z1032 29),Z2086,Z2797⟩,⟨⟨Z494,Z4103,Z494,Z494⟩,(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),Z2262,(R u57 Z3110 57)⟩,⟨(R (R Z702 u94 94) u110 110),(R u37 (R u1 Z1666 1) 37),Z2450,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3913,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z911 u90 90),(R u101 (R Z1904 u69 69) 101),(R u60 Z2662 60)⟩,⟨⟨(R u71 Z363 71),Z3994,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1105,Z2145,Z2843⟩,⟨⟨Z545,Z4121,Z545,Z545⟩,Z1392,(R u101 Z2317 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z742 71),Z1734,(R u57 Z2493 57),Z3500⟩⟩,⟨⟨⟨Z179,Z3929,Z179,Z179⟩,Z954,Z1958,(R u37 Z2710 37)⟩,⟨⟨(R u65 Z418 65),(R Z4036 u27 27),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1149 7),Z2217,(R u57 Z2920 57)⟩,⟨⟨Z585,Z4145,Z585,Z585⟩,(R u29 (R u26 Z1507 26) 29),Z2346,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u96 Z787 96),Z1765,(R (R Z2562 u58 58) u178 178),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z840 65),Z1856,Z2610⟩,⟨⟨(R Z298 u69 69),Z3958,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1006,Z2055,(R u56 Z2766 56)⟩,⟨⟨Z462,Z4087,Z462,Z462⟩,(R u96 Z1213 96),(R u60 Z2239 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z652,(R u96 Z1641 96),Z2415,Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,Z880,(R u37 Z1883 37),(R u60 Z2649 60)⟩,⟨⟨(R u71 Z332 71),Z3979,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1056,(R u121 Z2102 121),(R Z2802 u120 120)⟩,⟨⟨(R Z519 u27 27),Z4107,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1369,(R Z2273 u124 124),(R u57 Z3117 57)⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1692 65) 101),(R (R Z2460 u64 64) u176 176),Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3917,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z916 u90 90),(R u37 Z1908 37),(R u56 Z2666 56)⟩,⟨⟨(R u71 Z367 71),Z4003,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1124 u94 94),(R (R Z2166 u110 110) u122 122),(R Z2855 u120 120)⟩,⟨⟨Z557,Z4129,Z557,Z557⟩,Z1428,Z2330,Z3186⟩,⟨(R u71 Z749 71),Z1750,Z2511,Z3519⟩⟩,⟨⟨⟨Z184,Z3937,Z184,Z184⟩,Z966,(R u37 (R u7 Z1974 7) 37),(R Z2722 u181 181)⟩,⟨⟨(R u65 Z430 65),(R Z4040 u27 27),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1167 71),Z2221,(R u57 Z2926 57)⟩,⟨⟨Z594,Z4151,Z594,Z594⟩,(R u26 Z1518 26),Z2353,Z3251⟩,⟨(R u96 Z794 96),Z1791,Z2568,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3771,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z851 65),Z1861,(R Z2619 u179 179)⟩,⟨⟨(R u7 Z311 7),(R Z3963 u27 27),(R u7 Z311 7),(R u7 Z311 7)⟩,Z1012,(R Z2062 u120 120),Z2770⟩,⟨⟨Z477,Z4091,Z477,Z477⟩,(R u96 Z1225 96),(R u60 Z2243 60),(R u121 Z3036 121)⟩,⟨Z665,(R u96 Z1652 96),Z2427,Z3327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3898,(R u65 Z68 65),(R u65 Z68 65)⟩,Z887,(R u101 Z1890 101),(R u56 Z2654 56)⟩,⟨⟨(R u7 Z340 7),Z3986,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1076,Z2124,(R u56 Z2808 56)⟩,⟨⟨Z526,Z4113,Z526,Z526⟩,Z1381,(R u37 Z2278 37),(R u121 Z3132 121)⟩,⟨(R u7 Z719 7),Z1712,(R Z2482 u110 110),Z3449⟩⟩,⟨⟨⟨Z157,Z3921,Z157,Z157⟩,Z924,(R u37 Z1913 37),Z2683⟩,⟨⟨Z386,Z4007,Z386,Z386⟩,Z1129,Z2170,(R u56 Z2863 56)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4133,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R (R u29 (R Z1468 u25 25) 29) u157 157),Z2336,(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨Z762,Z1754,(R u121 Z2525 121),Z3551⟩⟩,⟨⟨⟨Z188,Z3941,Z188,Z188⟩,Z973,(R u101 (R u71 Z2000 71) 101),(R u101 Z2740 101)⟩,⟨⟨Z444,(R Z4044 u27 27),Z444,Z444⟩,(R u71 Z1174 71),(R u60 Z2226 60),(R u121 Z2937 121)⟩,⟨⟨Z598,Z4157,Z598,Z598⟩,(R u29 Z1568 29),Z2385,Z3260⟩,⟨Z799,Z1817,Z2580,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3811,(R u1 Z37 1),(R u1 Z37 1)⟩,Z868,Z1867,Z2641⟩,⟨⟨(R u71 Z319 71),Z3969,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1020,(R u57 Z2074 57),Z2784⟩,⟨⟨(R Z487 u90 90),Z4099,(R Z487 u90 90),(R Z487 u90 90)⟩,(R (R Z1282 u90 90) u93 93),Z2254,(R u121 Z3040 121)⟩,⟨Z689,(R u96 (R Z1656 u94 94) 96),Z2435,Z3382⟩⟩,⟨⟨⟨Z87,Z3902,Z87,Z87⟩,Z902,(R u101 Z1896 101),(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨(R u7 Z344 7),Z3990,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1089,(R (R Z2140 u58 58) u170 170),(R u56 Z2815 56)⟩,⟨⟨Z538,Z4117,Z538,Z538⟩,Z1388,(R u37 Z2291 37),(R u121 Z3143 121)⟩,⟨(R u7 Z725 7),Z1727,Z2486,Z3475⟩⟩,⟨⟨⟨Z161,Z3925,Z161,Z161⟩,Z947,(R u101 Z1937 101),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u1 Z396 1),Z4011,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1143 7),(R Z2195 u171 171),(R (R u56 Z2882 56) u184 184)⟩,⟨⟨Z576,Z4139,Z576,Z576⟩,(R (R u29 (R Z1472 u25 25) 29) u157 157),Z2342,Z3231⟩,⟨Z776,Z1758,Z2547,Z3635⟩⟩,⟨⟨⟨Z267,Z3948,Z267,Z267⟩,(R (R Z994 u28 28) u148 148),(R u56 Z2025 56),(R u56 Z2754 56)⟩,⟨⟨(R u26 Z452 26),Z4079,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u56 Z1186 56),(R u60 Z2231 60),(R u121 Z2941 121)⟩,⟨(R u29 Z618 29),(R u96 Z1586 96),Z2392,Z3293⟩,⟨(R u96 Z803 96),(R Z1839 u164 164),(R Z2589 u122 122),Z3703⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425682 ok2425682)
