import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2477102 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138550008840236) (lf 155653) (lf 155653)) (lf 128105521225897) (lf 123709085556881) (lf 1144045712428351662)) (node (node (lf 112710479093893) (lf 16912449615) (lf 112710479093893) (lf 112710479093893)) (lf 3288670225) (lf 53332555817045) (lf 3260675)) (node (lf 84023517438318590189256710) (lf 1153027620231119024) (lf 53332689952801) (lf 3195211)) (node (lf 2080595991) (lf 119310502109321) (lf 7047258153) (lf 16912449543))) (node (node (node (lf 4630585349) (lf 1597632) (lf 4630585349) (lf 4630585349)) (lf 129205167038635) (lf 5704925252) (lf 1876181)) (node (node (lf 1433735) (lf 126458870415456) (lf 1433735) (lf 1433735)) (lf 106115288604825) (lf 105181121517887267174711324) (lf 3326223)) (node (lf 101715094462613) (lf 46734143692805) (lf 6913040483) (lf 3277151)) (node (lf 53328528777241) (lf 1695949) (lf 8255283307) (lf 123155503644696))) (node (node (node (lf 1630343) (lf 14227767363) (lf 1630343) (lf 1630343)) (lf 96768634470540) (lf 122609976533143) (lf 141304224653533)) (node (lf 14026940557) (lf 1024059) (lf 139103053652125) (lf 3227943)) (node (lf 87421711769747) (lf 125908377182341) (lf 1892455) (lf 3187075)) (node (lf 368681) (lf 7315628109) (lf 7315693645) (lf 123155772080156))) (node (node (node (lf 110511187370117) (lf 116561655005256) (lf 110511187370117) (lf 110511187370117)) (lf 11879702699) (lf 123709622395033) (lf 1153061708313116862)) (node (lf 117108525703317) (lf 11732696719070832476190) (lf 123710025195735) (lf 3211583)) (node (lf 6241361933) (lf 40136939708425) (lf 130857387475110) (lf 1597575)) (node (lf 6912598055) (lf 778319) (lf 1957999) (lf 125355600674856)))) (node (node (node (node (lf 1106053) (lf 13087752250) (lf 1106053) (lf 1106053)) (lf 1044931881915957384) (lf 1008921229322190992) (lf 7315529777)) (node (node (lf 253969) (lf 117661971955796) (lf 253969) (lf 253969)) (lf 106114751783081) (lf 51133398294557) (lf 3350935)) (node (lf 118208171532435) (lf 1597507) (lf 53332622835744) (lf 3342667)) (node (lf 3468267126628559306774) (lf 8560262142083443769540) (lf 7047028777) (lf 85772107743256))) (node (node (node (lf 10000375941) (lf 14228652116) (lf 10000375941) (lf 10000375941)) (lf 1053937981860438178) (lf 121510599237781) (lf 8389615707)) (node (node (lf 927837191354318982) (lf 138553766936676) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228341803) (lf 139103053766869) (lf 3326231)) (node (lf 119309428007061) (lf 55531042021381) (lf 6913024035) (lf 3228003)) (node (lf 10625756950164884652056) (lf 1794255) (lf 7449960491) (lf 139648178307096))) (node (node (node (lf 40134925950981) (lf 15033172035) (lf 40134925950981) (lf 40134925950981)) (lf 129753983303820) (lf 118761685827734) (lf 69827243663423)) (node (lf 936845489248239752) (lf 1024045) (lf 9298154428528259072156) (lf 3244331)) (node (lf 120407060603027) (lf 8412670172895966150788) (lf 61029808136231) (lf 10469212167)) (node (lf 827433) (lf 15906513101) (lf 7315497005) (lf 139648446742556))) (node (node (node (lf 110512261177481) (lf 138551887888456) (lf 110512261177481) (lf 110512261177481)) (lf 11745452199) (lf 1008925627905540248) (lf 141304358772929)) (node (lf 954846693886673028) (lf 140200686117039) (lf 123710025162911) (lf 3326271)) (node (lf 121506572230797) (lf 44535120437257) (lf 57731273498697) (lf 1105999)) (node (lf 127005338443943) (lf 1827023) (lf 8523735143) (lf 102266124582956)))) (node (node (node (node (lf 1204359) (lf 116560715481146) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 6107619411) (lf 60480119504944)) (node (node (lf 647199) (lf 138552693194836) (lf 647199) (lf 647199)) (lf 106114751733905) (lf 68725987057741) (lf 3326217)) (node (lf 963857191810515078) (lf 811075) (lf 123709890961617) (lf 3277139)) (node (lf 12819095703) (lf 8560262142083443769480) (lf 128108474212521) (lf 12886147096))) (node (node (node (lf 1105927) (lf 15436611686) (lf 1105927) (lf 1105927)) (lf 401453) (lf 52232641470535) (lf 8523833403)) (node (node (lf 2214731785) (lf 139654889193596) (lf 2214731785) (lf 2214731785)) (lf 105015911211163) (lf 139103322218709) (lf 3277083)) (node (lf 972878684850667656) (lf 117111747322053) (lf 59930162520133) (lf 3195245)) (node (lf 811043) (lf 1925339) (lf 16040943787) (lf 12886179868))) (node (node (node (lf 40134926082057) (lf 15435874371) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 119311441764553) (lf 69827176415294)) (node (lf 45081721749523) (lf 1564735) (lf 69825498701915) (lf 3260721)) (node (lf 120409073868947) (lf 98531217785703672605851654) (lf 495453140528185382) (lf 11543085063)) (node (lf 827397) (lf 13758931085) (lf 130307900350637) (lf 11274838056))) (node (node (node (lf 1155085) (lf 14362001487) (lf 1155085) (lf 1155085)) (lf 16040452263) (lf 6376087635) (lf 141304291655872)) (node (lf 17044108140563) (lf 864796144299262110) (lf 140202699612319) (lf 3227973)) (node (lf 120956816408716) (lf 468418346611163144) (lf 7047274537) (lf 14362001415)) (node (lf 1035923583015338118) (lf 5436448841) (lf 69826438324271) (lf 109962706092076)))) (node (node (node (node (lf 1597603) (lf 126456320278586) (lf 1597603) (lf 1597603)) (lf 102816082665643) (lf 1744981) (lf 811091)) (node (node (lf 1302673) (lf 126458199326806) (lf 1302673) (lf 1302673)) (lf 507942) (lf 51132995575837) (lf 3211535)) (node (lf 2147688470) (lf 46734412161093) (lf 1153045214564942040) (lf 3277149)) (node (lf 18144022470681) (lf 745551) (lf 128108407095464) (lf 10201194520))) (node (node (node (lf 581639) (lf 13423370312) (lf 581639) (lf 581639)) (lf 97318390292621) (lf 51682885648454) (lf 8389615709)) (node (lf 5436088337) (lf 104466155389082) (lf 139103322218653) (lf 3277089)) (node (lf 10404224882845128286226) (lf 117111478853765) (lf 486445941139456068) (lf 3244399)) (node (lf 335907) (lf 6241787981) (lf 8389501035) (lf 10469629980))) (node (node (node (lf 79791760605869319544422404) (lf 17046683715) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 4228243495) (lf 119311441666201) (lf 140754603065566)) (node (lf 84672462880915) (lf 69823216705583) (lf 69825364451415) (lf 3244349)) (node (lf 1286173) (lf 8486430125394151096454) (lf 130857454854310) (lf 1572871)) (node (lf 3154452519) (lf 8707854109071898083468) (lf 139104127393965) (lf 13892911144))) (node (node (node (lf 95118293082253) (lf 15301640271) (lf 95118293082253) (lf 95118293082253)) (lf 3288719405) (lf 14832853147) (lf 3195139)) (node (lf 5838675991) (lf 141300197744825) (lf 9371950412022486253726) (lf 3260743)) (node (lf 2214846491) (lf 114912455614601) (lf 860261) (lf 15301640199)) (node (lf 3288670217) (lf 5436416017) (lf 140203773485231) (lf 117659287601196))))) (node (node (node (node (node (lf 286725) (lf 139649520484396) (lf 286725) (lf 286725)) (lf 128105521160329) (lf 123709085524113) (lf 7449976913)) (node (node (lf 112711552966797) (lf 16913129596) (lf 112711552966797) (lf 112711552966797)) (lf 11215841098488869093392) (lf 68725987057755) (lf 3285391)) (node (lf 87421443301523) (lf 140750441922744) (lf 53332555735073) (lf 3244363)) (node (lf 4228112407) (lf 128107668971721) (lf 860233) (lf 16912539772))) (node (node (node (lf 565253) (lf 13423345736) (lf 565253) (lf 565253)) (lf 102816082649251) (lf 50583239802948) (lf 16913301716)) (node (node (lf 1433759) (lf 138553498501216) (lf 1433759) (lf 1433759)) (lf 12886417560) (lf 123709890978005) (lf 3211543)) (node (lf 101715094462601) (lf 55530236715013) (lf 7181475939) (lf 3293535)) (node (lf 53328528777233) (lf 1679555) (lf 7315742763) (lf 125354526933016))) (node (node (node (lf 1122313) (lf 14228676692) (lf 1122313) (lf 1122313)) (lf 129754184655018) (lf 122060287959238) (lf 16980484317)) (node (lf 11879456905) (lf 3959791645) (lf 9298167940976811344076) (lf 3309863)) (node (lf 102815008792731) (lf 8412670172896167502018) (lf 61029942616135) (lf 3219847)) (node (lf 3020234757) (lf 3984911095072614285324) (lf 7315693613) (lf 125354795368476))) (node (node (node (lf 110512261111941) (lf 123158724870216) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 1008925627905638600) (lf 140203706269886)) (node (lf 117108257235077) (lf 106115691405487) (lf 140202833862875) (lf 3244351)) (node (lf 414348759850500108) (lf 57729796874311) (lf 1908841) (lf 13422362631)) (node (lf 88859811084653856798556166) (lf 909391) (lf 7449960551) (lf 126455112319016)))) (node (node (node (node (lf 1204357) (lf 109963645616186) (lf 1204357) (lf 1204357)) (lf 1044936279962468488) (lf 5839167571) (lf 60480388137040)) (node (node (lf 385041) (lf 123159530176596) (lf 385041) (lf 385041)) (lf 106114751766697) (lf 53332555767885) (lf 3178761)) (node (lf 711652314142883974) (lf 565315) (lf 53332488618016) (lf 3178833)) (node (lf 10671579287) (lf 7969930299079227113608) (lf 128108608659657) (lf 92369177608216))) (node (node (node (lf 13221601413) (lf 14362869846) (lf 13221601413) (lf 13221601413)) (lf 1053944579064422562) (lf 14564368533) (lf 8389615675)) (node (node (lf 1187857) (lf 139653278580836) (lf 1187857) (lf 1187857)) (lf 8254906427) (lf 121510733455517) (lf 3162395)) (node (lf 828746454143238280) (lf 97926090784102505085681668) (lf 7181459491) (lf 3260771)) (node (lf 10625756950164884652048) (lf 1925327) (lf 4501501009324950700074) (lf 92369446043676))) (node (node (node (lf 22541666230281) (lf 15033983072) (lf 22541666230281) (lf 22541666230281)) (lf 129754184654988) (lf 999917878962077846) (lf 69826438225983)) (node (lf 1204243) (lf 1024029) (lf 9298167940976408625308) (lf 3309867)) (node (lf 120409073885339) (lf 1630279) (lf 495453140528414790) (lf 10470088732)) (node (lf 6778331141) (lf 14027432077) (lf 68726792429645) (lf 94569274638376))) (node (node (node (lf 110512261243017) (lf 139651399532616) (lf 110512261243017) (lf 110512261243017)) (lf 12819226795) (lf 1008925627771322520) (lf 141304224555201)) (node (lf 954848892909928580) (lf 140200686117023) (lf 140202833862815) (lf 3350935)) (node (lf 121506572181645) (lf 468418346611163204) (lf 57731273498665) (lf 1695879)) (node (lf 127005338427555) (lf 1958095) (lf 7449927727) (lf 12886310956)))) (node (node (node (node (lf 1335431) (lf 117660227125306) (lf 1335431) (lf 1335431)) (lf 10994520702001000833058) (lf 5839151123) (lf 59380607877168)) (node (node (lf 647215) (lf 139652204838996) (lf 647215) (lf 647215)) (lf 797232803100295312) (lf 53332555702301) (lf 3244301)) (node (lf 1253401) (lf 1614019) (lf 141302345474265) (lf 3342675)) (node (lf 14966579351) (lf 8560262142083443753096) (lf 128108541542600) (lf 10201096216))) (node (node (node (lf 73735) (lf 16913006716) (lf 73735) (lf 73735)) (lf 7315267629) (lf 52232641470487) (lf 8255266875)) (node (lf 3288473609) (lf 104466155389082) (lf 123709890928797) (lf 3326235)) (node (lf 972878684850651272) (lf 125907840344261) (lf 6778806341) (lf 3309933)) (node (lf 2886000675) (lf 1053962173398220994) (lf 130857723322538) (lf 10469531676))) (node (node (node (lf 79790579942186610048679940) (lf 15436636262) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228259887) (lf 119311441764505) (lf 69826371108926)) (node (lf 10134659219) (lf 4228341807) (lf 69825498701911) (lf 3326257)) (node (lf 981871590655615122) (lf 98531217821735768159698950) (lf 131407277777095) (lf 11543830572)) (node (lf 10773348923201055637508) (lf 15906611405) (lf 139104127639725) (lf 13087604776))) (node (node (node (lf 9887797121271134789636) (lf 14362992726) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040583343) (lf 6376087579) (lf 141304157438144)) (node (lf 1677910035) (lf 1144019871287591070) (lf 140202699579551) (lf 3342661)) (node (lf 990878240020267148) (lf 468418346611146760) (lf 7047274569) (lf 14362402902)) (node (lf 1384489) (lf 6510223437) (lf 69826438291503) (lf 11543371820)))) (node (node (node (node (lf 873787397950718084) (lf 138550948364346) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361732267) (lf 51132995625029) (lf 8188084306)) (node (node (lf 1433745) (lf 138552827412566) (lf 1433745) (lf 1433745)) (lf 507926) (lf 68725718556701) (lf 3244303)) (node (lf 1677901832) (lf 55530505183301) (lf 1153045214564942032) (lf 3162463)) (node (lf 53328528793629) (lf 876623) (lf 1925227) (lf 13892780056))) (node (node (node (lf 1122439) (lf 1695811) (lf 1122439) (lf 1122439)) (lf 130304007577771) (lf 51682885648406) (lf 8389501021)) (node (lf 5436219409) (lf 12550750362) (lf 139103053717709) (lf 3326241)) (node (lf 10404368998033204142098) (lf 125907571875973) (lf 15906709733) (lf 3285391)) (node (lf 6778331171) (lf 7315529805) (lf 7315742765) (lf 13892812828))) (node (node (node (lf 84122371432581) (lf 17047249022) (lf 84122371432581) (lf 84122371432581)) (lf 7449468967) (lf 123709622493385) (lf 140754603065534)) (node (lf 86321931657363) (lf 69823216705567) (lf 69825364418591) (lf 3277117)) (node (lf 51129505521691) (lf 8486466157489704943750) (lf 1071984270166769830) (lf 1572999)) (node (lf 6912548903) (lf 1695823) (lf 1135037413930598604) (lf 116559507521576))) (node (node (node (lf 112710479126669) (lf 15302516836) (lf 112710479126669) (lf 112710479126669)) (lf 3288719401) (lf 14967070875) (lf 3219847)) (node (lf 2080563219) (lf 141300197744817) (lf 1843297) (lf 3293511)) (node (lf 2214846487) (lf 128107668906183) (lf 7047258185) (lf 15301927012)) (node (lf 468400752277372936) (lf 6510223377) (lf 140203773452463) (lf 123156845821996))))) (node (node (node (node (node (lf 286739) (lf 12886425658) (lf 286739) (lf 286739)) (lf 828759099802173576) (lf 1008921229322191048) (lf 7449976881)) (node (node (lf 918820095555379332) (lf 17046683727) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318524526761) (lf 53332555816989) (lf 3293443)) (node (lf 118207768879251) (lf 140750441922736) (lf 53332622934096) (lf 3260747)) (node (lf 6375596055) (lf 119311039013001) (lf 860201) (lf 17046683655))) (node (node (node (lf 9463472261) (lf 1572943) (lf 9463472261) (lf 9463472261)) (lf 129205167055019) (lf 6174711876) (lf 8523849851)) (node (node (lf 1695903) (lf 139653010145376) (lf 1695903) (lf 1695903)) (lf 12416516248) (lf 139103322218715) (lf 3227927)) (node (lf 101715094446217) (lf 55531042086981) (lf 6778806307) (lf 3318163)) (node (lf 53328528744465) (lf 1794253) (lf 7449960547) (lf 126454038577176))) (node (node (node (lf 22541666164741) (lf 14362001475) (lf 22541666164741) (lf 22541666164741)) (lf 1062946280693907596) (lf 999917878962077846) (lf 140754468831452)) (node (lf 14026940553) (lf 8389091357) (lf 8265136760400524181660) (lf 3326247)) (node (lf 120407194837147) (lf 7822338331541218279556) (lf 61029808365639) (lf 10200743943)) (node (lf 6778363945) (lf 14027432133) (lf 8389501005) (lf 126454307012636))) (node (node (node (lf 92919001391241) (lf 125357748158536) (lf 92919001391241) (lf 92919001391241)) (lf 12819243183) (lf 1008925627905638552) (lf 141304359002337)) (node (lf 117108525670533) (lf 106115691405471) (lf 123710025195679) (lf 3277119)) (node (lf 86322065875085) (lf 44535120453641) (lf 7047274597) (lf 13422878792)) (node (lf 96218610196643) (lf 1712335) (lf 8523735147) (lf 138549740404776)))) (node (node (node (node (lf 1335429) (lf 12482895930) (lf 1335429) (lf 1335429)) (lf 8560118009301034123400) (lf 6107603027) (lf 60480388137008)) (node (node (lf 647185) (lf 125358553464916) (lf 647185) (lf 647185)) (lf 97318390276241) (lf 68725987057749) (lf 3211529)) (node (lf 963853893275631750) (lf 581699) (lf 141302345490653) (lf 3342673)) (node (lf 12819095707) (lf 8560226109437932765320) (lf 128108608659625) (lf 94568200896536))) (node (node (node (lf 13221666949) (lf 15033958496) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 990910679573102740) (lf 8523833451)) (node (node (lf 1140957193) (lf 138553901154406) (lf 1140957193) (lf 1140957193)) (lf 8254873627) (lf 139103053766813) (lf 3195163)) (node (lf 972861642219094152) (lf 97926681079912863791333380) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 1335331) (lf 1794243) (lf 16040960235) (lf 94568469331996))) (node (node (node (lf 40133852274697) (lf 15301640259) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 122060220711062) (lf 69827176546398)) (node (lf 1812127763) (lf 8388976669) (lf 1826911) (lf 3178801)) (node (lf 102815008776339) (lf 56630687899719) (lf 495453140528414758) (lf 11274616839)) (node (lf 368645) (lf 14832738501) (lf 110016824868412175078228012) (lf 102265856147496))) (node (node (node (lf 7379382255801213173892) (lf 14227767375) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452267) (lf 1794139) (lf 141304291885280)) (node (lf 954848893111279748) (lf 140200551866543) (lf 140202699612375) (lf 3178821)) (node (lf 86321998758028) (lf 360328107062231048) (lf 860263) (lf 14227767303)) (node (lf 783718705347707014) (lf 1712209) (lf 8523735087) (lf 11543273516)))) (node (node (node (node (lf 1335443) (lf 123157785346106) (lf 1335443) (lf 1335443)) (lf 10994736874783114616866) (lf 6107586579) (lf 1007715)) (node (node (lf 9961593105864873607174) (lf 123159664394326) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 864788446912512144) (lf 68725987057693) (lf 3326221)) (node (lf 18143619768329) (lf 1630403) (lf 141302345474257) (lf 3178845)) (node (lf 14966841503) (lf 647245) (lf 128108541542568) (lf 13087473688))) (node (node (node (lf 188423) (lf 17047224446) (lf 188423) (lf 188423)) (lf 368653) (lf 47834326425623) (lf 8255135803)) (node (lf 5435957257) (lf 12752216234) (lf 139103322218701) (lf 3178785)) (node (lf 1269787) (lf 112713432342661) (lf 7047258181) (lf 3342701)) (node (lf 11476983971) (lf 1679437) (lf 1941613) (lf 13087506460))) (node (node (node (lf 79791760533807327459983364) (lf 16912449603) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449485359) (lf 123709622509769) (lf 141304358887647)) (node (lf 10403094675) (lf 4228341791) (lf 53332690001951) (lf 3178813)) (node (lf 981886983952629915) (lf 127008023060679) (lf 128108608413863) (lf 12482723847)) (node (lf 1368103) (lf 14832738445) (lf 139104127590573) (lf 109962437656616))) (node (node (node (lf 86321394720901) (lf 15033172047) (lf 86321394720901) (lf 86321394720901)) (lf 8781505959783715651750) (lf 4501428942933745877018) (lf 3162371)) (node (lf 47830433718291) (lf 1144019321196232862) (lf 8265145767599913156766) (lf 3211591)) (node (lf 120956816359564) (lf 110514274869385) (lf 7047274537) (lf 15033171975)) (node (lf 3288670247) (lf 6510223433) (lf 110621361574202983892762670) (lf 13892943916)))) (node (node (node (node (lf 1089541) (lf 139650460008506) (lf 1089541) (lf 1089541)) (lf 102815948431523) (lf 50583239802948) (lf 2072805)) (node (node (lf 1695889) (lf 139652339056726) (lf 1695889) (lf 1695889)) (lf 311318) (lf 105180088500219139439820828) (lf 3260687)) (node (lf 17593863946248) (lf 42336097181701) (lf 1153045214564909264) (lf 3211615)) (node (lf 53328528793625) (lf 876635) (lf 7449976939) (lf 116558433779736))) (node (node (node (lf 1237127) (lf 1597519) (lf 1237127) (lf 1237127)) (lf 130303739125901) (lf 47834259308566) (lf 68727664902236)) (node (lf 2951695242168969035784) (lf 483373) (lf 121510330736797) (lf 3178789)) (node (lf 10404369013426501156891) (lf 117111747289221) (lf 15906676933) (lf 3309935)) (node (lf 368675) (lf 6241755205) (lf 68726792478821) (lf 116558702215196))) (node (node (node (lf 92918464454789) (lf 13422420040) (lf 92918464454789) (lf 92918464454789)) (lf 7449600047) (lf 123709622493337) (lf 140754602934462)) (node (lf 117108525670547) (lf 8523341871) (lf 105784551419033653416149022) (lf 3309885)) (node (lf 6241361947) (lf 1646665) (lf 127558852591782) (lf 1597447)) (node (lf 3154436131) (lf 663631) (lf 1067481769849749676) (lf 117659019165736))) (node (node (node (lf 112711552868493) (lf 15435874383) (lf 112711552868493) (lf 112711552868493)) (lf 3288703017) (lf 122060556427418) (lf 3227907)) (node (lf 5838659603) (lf 141300197695665) (lf 53332690051153) (lf 3342663)) (node (lf 4228128799) (lf 119310502125705) (lf 7047258153) (lf 15435874311)) (node (lf 101716705222823) (lf 101553310987325458780586000) (lf 1076488969238724782) (lf 125355869110316))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12482797626) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044936280432255142) (lf 941365585509941392) (lf 7449747505)) (node (node (lf 918828891648401540) (lf 17047347326) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751783085) (lf 68725718605909) (lf 3326211)) (node (lf 118208171548823) (lf 140750441873584) (lf 53332622934048) (lf 3293515)) (node (lf 6375858207) (lf 128107132035209) (lf 7047028777) (lf 17046757502))) (node (node (node (lf 10000343173) (lf 1695936) (lf 10000343173) (lf 10000343173)) (lf 129205167022243) (lf 14832836821) (lf 8389615723)) (node (node (lf 1695919) (lf 126459138850916) (lf 1695919) (lf 1695919)) (lf 1531963) (lf 123709890977949) (lf 3277079)) (node (lf 119307280490633) (lf 46734412128261) (lf 7181492323) (lf 3342687)) (node (lf 10625473221738958618640) (lf 1925325) (lf 8255299691) (lf 138548666662936))) (node (node (node (lf 40133852209157) (lf 14362894422) (lf 40133852209157) (lf 40133852209157)) (lf 1062946280693907596) (lf 122060287959190) (lf 2089087)) (node (lf 14027202705) (lf 368669) (lf 9298167940976811344028) (lf 3195179)) (node (lf 102814874558611) (lf 8412634141899923931268) (lf 56631493189671) (lf 10201653272)) (node (lf 335877) (lf 14832771277) (lf 8389500973) (lf 138548935098396))) (node (node (node (lf 110511187435657) (lf 126457259802696) (lf 110511187435657) (lf 110511187435657)) (lf 16040468655) (lf 977398781112287384) (lf 141304359002305)) (node (lf 954848893111279762) (lf 140200686117051) (lf 140202833862871) (lf 3309887)) (node (lf 121506572230805) (lf 57729796874309) (lf 7047274597) (lf 1695751)) (node (lf 127004935774371) (lf 1695943) (lf 7449960495) (lf 139649252048936)))) (node (node (node (node (lf 1597573) (lf 13893058618) (lf 1597573) (lf 1597573)) (lf 1044936280432255112) (lf 5704933395) (lf 60480387940400)) (node (node (lf 385055) (lf 126458065109076) (lf 385055) (lf 385055)) (lf 106114751766673) (lf 53332555767837) (lf 3227913)) (node (lf 963857191877664902) (lf 680003) (lf 141302345490641) (lf 3227987)) (node (lf 14966579355) (lf 8560262138234951729288) (lf 128108608430249) (lf 102264782405656))) (node (node (node (lf 882786900221427845) (lf 15302393956) (lf 882786900221427845) (lf 882786900221427845)) (lf 3288703019) (lf 1761367) (lf 8523833435)) (node (node (lf 5435957261) (lf 139653412798566) (lf 5435957261) (lf 5435957261)) (lf 549473243359428634) (lf 123709890928845) (lf 3244315)) (node (lf 972878684850667668) (lf 97926681115943859833552900) (lf 1876069) (lf 3178861)) (node (lf 319523) (lf 1925315) (lf 15906726059) (lf 102265050841116))) (node (node (node (lf 40134926016521) (lf 15302418532) (lf 40134926016521) (lf 40134926016521)) (lf 3288719403) (lf 123709622509781) (lf 69827176546366)) (node (lf 5570224147) (lf 1423205655862673436) (lf 53332690034775) (lf 3211569)) (node (lf 120409073901723) (lf 98530627489893313900199942) (lf 468430992672604198) (lf 11275395112)) (node (lf 827437) (lf 15906480325) (lf 139104127639781) (lf 12886278184))) (node (node (node (lf 7379454313395251101828) (lf 14228774996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226791) (lf 6376104027) (lf 141304291885248)) (node (lf 1237015) (lf 140200551866527) (lf 122610245099679) (lf 3195205)) (node (lf 120956816408724) (lf 468414498119122952) (lf 7047274569) (lf 14228185172)) (node (lf 1035923583082487942) (lf 53331750395977) (lf 69826438324327) (lf 13087637548)))) (node (node (node (node (lf 1597587) (lf 125356808634426) (lf 1597587) (lf 1597587)) (lf 96218878664867) (lf 102157552558725185994768402) (lf 1007699)) (node (node (lf 1187975) (lf 125358687682646) (lf 1187975) (lf 1187975)) (lf 4228177943) (lf 68725718556749) (lf 3162383)) (node (lf 17593863946248) (lf 1613893) (lf 1013431976714764496) (lf 3195229)) (node (lf 999903581552459926) (lf 876621) (lf 128108541313192) (lf 109961363914776))) (node (node (node (lf 319495) (lf 13422362691) (lf 319495) (lf 319495)) (lf 892973) (lf 52232641372183) (lf 2072701)) (node (lf 3288604689) (lf 12752216218) (lf 123709890863261) (lf 3244321)) (node (lf 50031738724379) (lf 125908377215173) (lf 7315693637) (lf 3211631)) (node (lf 11409866915) (lf 5436448837) (lf 7315742821) (lf 109961632350236))) (node (node (node (lf 79791760605864921497911300) (lf 16913031292) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3154468903) (lf 123709622509721) (lf 140203773386943)) (node (lf 10403111059) (lf 8523341883) (lf 69825498701855) (lf 3195197)) (node (lf 981886983952621714) (lf 7896134315035445444742) (lf 130857454854342) (lf 12483354682)) (node (lf 2751782947) (lf 15906480269) (lf 130307497500845) (lf 11274936360))) (node (node (node (lf 95117487743109) (lf 15034081376) (lf 95117487743109) (lf 95117487743109)) (lf 1450033) (lf 14967087323) (lf 3187075)) (node (lf 2080579607) (lf 106115691389105) (lf 9371954918371161129118) (lf 3227975)) (node (lf 1302559) (lf 128107132035271) (lf 57731273269289) (lf 15033491552)) (node (lf 2751782921) (lf 53331750363153) (lf 140203773485287) (lf 116559775957036)))) (node (node (node (node (lf 73733) (lf 1572931) (lf 73733) (lf 73733)) (lf 129204227498147) (lf 6174711890) (lf 2072789)) (node (node (lf 1302663) (lf 125359358771296) (lf 1302663) (lf 1302663)) (lf 4161060886) (lf 105181121531399715726917660) (lf 3293455)) (node (lf 2147688456) (lf 55531042054213) (lf 1153045214430691536) (lf 3244383)) (node (lf 18143888220177) (lf 12175328519692063703106) (lf 7315742819) (lf 117657945423896))) (node (node (node (lf 1368199) (lf 1695939) (lf 1368199) (lf 1368199)) (lf 130304007577741) (lf 51682885550102) (lf 17249050845)) (node (lf 11879456909) (lf 483357) (lf 139103053717661) (lf 3211559)) (node (lf 10404369013426501148690) (lf 125907840311429) (lf 129757943210180) (lf 3252619)) (node (lf 827427) (lf 7315497029) (lf 8389501029) (lf 117658213859356))) (node (node (node (lf 92919001325701) (lf 13893173320) (lf 92919001325701) (lf 92919001325701)) (lf 4058562945784431853606) (lf 119311307448473) (lf 1153061708313116862)) (node (lf 86321931657349) (lf 8523341855) (lf 105785658223678075989245982) (lf 3326269)) (node (lf 6241394717) (lf 44535120453701) (lf 1071984270166769830) (lf 1105987)) (node (lf 6912532515) (lf 647239) (lf 1135037413930401964) (lf 123156577386536))) (node (node (node (lf 95118293049477) (lf 15436734566) (lf 95118293049477) (lf 95118293049477)) (lf 3288702993) (lf 1810525) (lf 3252619)) (node (lf 5838725143) (lf 106115624272048) (lf 53332690051105) (lf 3162443)) (node (lf 6375612447) (lf 114912455598217) (lf 7047258185) (lf 15436144742)) (node (lf 101716168335497) (lf 123709085556937) (lf 1144045712696787118) (lf 126455380754476))))))
set_option maxRecDepth 524288 in
private def p2477102 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29b623f816b083e185c1258a6b8b6a18f2534c1c90ff9299e16882e71302200a4a7ca11098e298406d816701be253c00d4a6194be29841e984c294cb0b043e689871031298e51a881694c329742638a5f09860f540b68941048d297e23c82b694bb0e841d484c294b7205440e84d3102529663a589190f5d295e16889f30f0e246440e4a5581920f5403c84c886930c4c1a44a5385a20c12528c2e70609293e40488e10f5d293601e803b12b21d1a525c159099129261508306948f02c446e4a41925202a41438304946328c452087ce948b102c20e4a4384420ad2520c81f0eb20d7423f8a350372071c212841f0c2e103c31e86f3800e0efc343832d0dd61bca51fc1c9105d28c623f8a310b2228d44174a3d862e14fa51dc169057528e616882b4946311fc5188a35105e28de4d1853e946b109420f85370c2e18f2519c105088d28c62da847f12e128be2da853e945b17843274a2b832202a2513c45906aa289c2618a2988ee110a513c3cd078e0e22512c3550aae112c472c5e111c92456181830703222452511c1cf03821f82510c7d311c21eaa50fc313062a0e2250ec74f0b121d9250dc3eb07d2198250cc2911229285e03280c891830e9c4604a15807604aa509c40b087928461d183ad0985283e16087cc89970fd430944c789960e942634a0d8eae02a2505c0ef099a111a504c5b10451281e03c8a05003601740648241080208841d94a05843a0902501c21d036d27fe0a3816e93f71044267843893e7189432849ed80f205d2378c82d104a207c3ac89f30b7e27b41fa83f30af227ec4ff863d090613f4378873f0e060e7c2918539037e0744195861b0dda104c500c7410cea001a378c6f70cfa1bc40df81d1000e0cac2098539087214841a849ff8c2a18a43138539073e0744381832b13fb1cfc37849fb93e220b24fcc2510c1927b64f985bf105a18dc21786730af2182c30985e104aa27b4282850908fe12542488483016e1ec431c85e10eb6209c412881f0eb20b2416087eb100a27e441a85e50ca20e7c0be88ec93f3196432d819505da02a427a807908f605c24fbc0f9023527ce4f9882c93eb0fd430849f3905e188441489f1891a26c24f7c58b0aad27b626684d30cb220d24f5c48d12e127a61c5835b0725279e079811a8d1f1cfc34748ed91da02524f2c709073d278e1fb837086fb111c1be844c93c3010c10249df81be036c00d49dd80d60e3a4edc56f064227642a7854b03be178c46249d98a4e14a446249d7891a107a4eac3550aad274e07b80f3119d26ae18f89aa93a30fd41b949cf899a11324e6c0f90535272e17282b382860aca4e4c34d0a9d271e14782870151271621b8370917f0a0c45f80949387068428549c18d3202524dfc34d137b14842a549bb85260c124dcc18f02ad26de0418248936b17644cc49b3891e107a4d8c40b083d26be1fa850a8cff001c33e867f0e0616dc1cf49ad8e060e7a4d5c5210a7126a627f8118934f123c4d2c31f0849268e18b84249343014408f499f8516092a4cec31f0a71266e13b82fe8e0b19141eb81748d070e7c34187049333020c125499783b20b4c14c499584d206d4115499380a2046a4c8c61106d617841a58560931f0884124498d8b0e262e1fa837093130d542c5855c930f076c14c49858b1a081a4c1c035006e0a724c0c625126125fe34e873b0dc925f6273835692f7041c223497989c2110a4bbc4e9088525d6271865892e7018419c838e92e318f44b7c617083d25b619686ff0e821bb233bc6770dfe0e7a4b5c61b083614e24b4c5e909a6194a4b3c3fb0c250d6e1ad858f06ad259615b847b0cc5258e2ce85a50a7125860c7847b09ed257e205843a92bb0dbc05a836a92b70b5c14d495988c204b24abc4f30151250610c894092ab17a4305495386aa11324a8c14701b1253e10e82b2929b1c041cf494b89d619724a4c143032d251e17682ef01512516273865c9277050c0b2893b0151250e15b8941828602a249fc48d084924f610e82ba92770a141204939854204c249bc39f0d131a24384491985c6246249ac21905c60ad2499c907112124c62698650925f117c496c0e1025924ae333830312530ba417580a8924f1234285492588fa0eca37cc73b0df1248e1aa8448924319ac183491f850a0794104491d8036246e1898315071d246617280a8922f0f941f38390922b0a2405442cd859a0b0c40d491385ce1972488c391071e0f141a4490f8d461ab63a186ac921b085436386be92170a2c484c5910411241e24784248d8f1d0c36349058542240e14582049087210c00d49018ede21bc05448ff8816108247ec8090eae006a47dc665105923e6230813091ef19ac28f48f5831e054a479c2d70ca123c62f585e311df02541cf88ed8d3223ae3a1870091d316342ac48e78316035c08548e5899a1932471c18d08f9238625b84a70765237e021811c91bb025402b86970e821a2a46dc143056d236603c824a91af1bf446ac0950d121a82469c2ef00f202a2081c10301b123460da81f0919f001c04a86790e861a62466c007119719fc33e48c981de0a6a463c325118b001c1cf867d11871cfc38148c18762132245fc6970e821b3245ec2b1048d22ee1d7801a8cf71a6433d867903ae001a45cc0f9087922de0f085eb0a9922d61f984930a1522ce2bc856d114d) (ReplayFast.packedGroup 6 0x1fa437981db0ffe245431288030cd20b9c4bbc5f70cb5245631e85bf0ffa2a0c52d46f3853a0a640fd80ef05a2010c542465f8fea1d4c3f7846108fe0a2414882a100d602a447c8915020e14543fc8a8913d1064616087e903221894401837d8cd229420c8c47f03221f2c16087e90c7a16fc3fe8a5b08c22a0c14e829901de0b441828a7f0a1a0df40964191854201ac47c80ef05fe0b4414d416782ce11fc23086f3051625dc147828705961d2c3d58191015216141c38a8f13621efc08384e9151611120b3c47f08c21bcc1458977051e0a1c13b819102ce118423f82c10f9a1d5c2c280a9152a207433484eb0a3a197c54bc3ed0bc2184254ac585058211844d88813020e13a4222834b06aa256440c49778fb22a3433488870c4a18f42df887b06f2245e4d8887286f30f9c1f4844501de0a740ea81db131221fa0b3c6f305160a1c147819108c2044c23f816706f10e1e334894a82cf1d840b343798152277c18a89b112ee211a0c8c46105a20bec17b8917151a24640548929032a064428e88f906f20e1c1608a65103a0a64312864f03aa17842ad4a8d87d20f9428e4917807a00ec47c46f38de6245c5464a9385962a4616087ae951b0bfc18282a10cd214542868a8c951f0b2c3e44a8d8c6e106453a88c108c211fc1658a210f921614312863d0b7e1f0c4d887bf151611140778123053a0e440ed858b0f892a2e1a583550f8a25660ed85e90aa1245e48b895882cf2934470816704420ae24acc6f305fe0a84182850d0a2a19a423f8a6d058220743e686250c7a16fc40b8959024626c41be881292b311844ac80ef053a07540ed88190b1626241c9881315130c5c52249178de60c1428a82ff054214343348a6d08c211fc54483e70fb2221c2c286250c7a16fc43d891702462a2c18b83890b1621fc0ed85e90a9a186420f4a8b87ce29142228872922f11844ac891701de162c14e81db10fd2a26230847f14e60c4c18a838b024611144d8884694e7290c4704a5985820b2c527444b86aa112a379c63708321bcc16082cb14e629d452c4a73822629cc5368a4c94eb0e841d484c894e711fc160863708321bcc168846114da298c494891914ae207426682990536189432781d501de18f42f085e912b204bc2df881905f2205c2c5851d14df0de42ad4a6385a20fa41f2851d05360be4530c0ef025d1bce230840300ce032452a807900ee11dc28e82f911f204cc06980ea84c30b24518835d08fe098437987ed0fe6107c2128617081a008c31e85370b7225b62e2896d073d1bce5138a7308fe0b0431b8419098e29741ae8a6105160a1c5318943102a201c37987cc94c71d7c3bb874f0de7107c21280230372103c4c18a350de627aa530ca2714e611fc16086370832131c17f8a6d054a29d45378a610b22298a53ac03b007e242451a877a94e718dc20c84c7051e01e45398a74944f18dc20c8a5d08fe0b444d18a7712320b9c01887690ebe1ddc3a387870532289c14d4a7785a20b043ab878f102a201c3aa880d12520a6414d881d144f1094312864f004606bc31e86030bda249c0d289d2934718dc20c84c7051e01e4536816d08f2130c1e9824a84c318dc20c8a5d098e0b24518847f13461d4c3fd82c10fd2289c53b827715122a2c3e582930b0a26c41308a350ff20ae43fe84591506059c14e81fb01de010c0964a8b8512250a544c47f0ff60b043f48a270c6e1064263806705221f2c4d88a350ff21ff422c8a83053a03bc542ca7f025929de23f82c90ff60b043f48a270c6e106426387f30ea20c1417f866d0542191c3e58585146a1ff453f8a7708b22a0c14c829d01de060c0968043150e07ea541c1d503b626243ff4a7f82ce0ada53bc2c914cf11fc52dc9b10ff1289e1688a6705ce0a643fc880303aa1894327863d0bd216fc3ff89890ff9268e5188a5b14ee289c1458287134529f64ef80a8934709dc31b841914ba2844263847f1346010c01d80a913be0b043e681c90b0a07ec4d8881703aa076c5428812934718dc20c8a5d14fe11fc53e804113621dcc22c89a3071529f623f82c10c6e106452e8a11098e02a44ef88151362204c22c8107025a059c20f81970c2e27ac26684f30a0a2074301864c93bf050c15c821d0472277c0b64a278c6e1064263847f144e00f401d8a6d14fa04b2513ca310c6e106452d82ff05420c143368a77129e2a0c021847f0c8e106431b82c10f9a161451a88171362204c544858b144d2a26160880d0f9a260c532881903b60a740fd8183150f09ec140897f85c225fc04a469d8e761a72541c637083228c452d8a77098e253c17f82a108fe29b416087cd146a205c5418459025a03bc14e81d503b62a164c48818950718dc20c894f08fe2a0616089b1102529fe1e3840894f30fec140861094b711fc53b8a7905160bdc52d803d007604c453ec45914f726c43b94a5b8c6e106452e847f123224a452d4a7994ee29e401d8a770c6e10642638a5d14f200f43bb8a6d025a11643b982c10eae0b9c3c384d314ad29e631b841914ba11fc48c89290cda0c1c1508a5b85a229941608a57053228d452d81d51312205a53bc6370832131c147806700f229d606483c7098611e40b68637083229b42634a7380d229c615282fe94df18dc20c84c708fe0b045368a61083e109430b83170c7a16d429b853f102d)) (q (ReplayFast.packedGroup 6 0x106426382c90fd61fec23f82c10fd21fc43a9815914ba22f417388ed04ee253c3e58a158b120fd42828611099a26de2f08662929f0b9c1448291128523b6164847f05821fa43f582e702261fcc3a882ff05421f2c2c183f5135e14140bf84cd0cc61784308827b050224da45ec2c90ff611fc3f88a350ffa1fcc3f687511006189431e88bd04ee160c1fa89af0b8a16e4282861102fe13442f085e90c9617b41cf87ff05321c040ea87430ac2156434c834b0b1a02541b8804f0f9522f616487fb08fe200c312863d0c6e10643f58113098e0b043f487f10ea61fcc3f6815914ba19b418283f5135e17142dc89190a0a05fc05584d1034e0e7c34486ba8d6b0bfc18382e70cd9098631b841904c2059c52e847f058222f440588150eae201c3aa880d11da0a2c143828f0f9a02a41fa81770a0a1ad453b82a5060626c44a786470cd91ad6476827708fe059c16088bd101609842c1881507ea18442f086130b6a141426686370832131c52e8757051e0a1c054828b0f9a28d440b81130d6a2a04083819708f2130c1d383cd136e14fc1158597036a15841a58663131a207432581f7053123b645e847f02ce0b0451a88170c6e1064263826114ba2844476841f0c2e18f42da8999098611dc50a82a5144e0bfa50ac2c1084a0c5c20f86170c7a16d429f840b102610642358757134716341ac844291db059c31b8261117a11fc160880b102a20343aa88070eae044c47687cd0d6a0c14540842f0cda0fd44d786470a0a05fc4a748d391a602524a7c41f038e06e4207840d000e137c34386eb0e4d1bfe282835f08711ad623f8167058222f440587cd102a2034403875704c218dc20c84c702b2297416889a31252299414d8299103a295c0c281d50c4a1344327863d0bc216742b0834b135e17144c6839f009e1bfc35a81a691db18dc20c8a5d05420c1c17f89a3125219b245ec16704c218dc20c8a5d098e11fc45e88ed08d6289c4a7803d00821ddc3b283f5136214143b984cd0889253e1478287128523b6145827708fe23b401f80410eee1d9450e874f07ea141430884cd0bc215843bf89870bd20b44331878691db18dc20c828f050e131c52e8a1111da29f245ec16704c2106445e846b129e00f4020877713ae102c2248772929f18dc20c84c711da297c26183d3133122f6130894f0eee22f430b89d6917b253c23f88bd0542106431b84c70e9e18f42da8a1514be26642614a15808200fc16882e7130e1e1c3bf864f0bc215824c8c999068a14fa4a7c6370832131c5368a1111da253c52f8079098605b41e3814714aa016c1e9801b043a091a476c637083229744d18918917b18dc20c84c714da297417f82d105ca0b8c4d1829b015203bc50a426182ce11fc3ac881f104a1d6c411882d058220141308791134a275c212882f0c2e1864205840d062e0c64190863d105616d429f8563117a09dc47687cf00a2264c0dc811f03f606944b6c1d913a523b62b18825103e1d642c689af0b7220c40ce81a5073e22dc47648bd8c6e10642638a5d142229b4125824300f205a403f8219043a042600d80a902120362130c82d08fe0b044028825103e1d6431b8419098e056452e8a11022619cc2c183f5135e28d4282817f105e133413082770c2618442dc85c50bc222f43e7896d0cc220d426885e90c960e7c41882990e0607540eb873f132219f43948321000e14b420786250c3525b63e788250eb20b441328299052a07640558937812a069c469c6970d6b1d0435a48bd8bc21d6c142828d0152277c17782d1106a0a642f481d511d220c2130c6370832131c16088050eb629b41308637098e1d6c52e847f0b6a0f4c31e84c30c4a11e452f883502da0bb44694261898e2974508824b048601e40b4807f0432087400d81030151064603c88bd02d9059e164847f06ba28c4130816703221fb43f987ef0fea0de4470859b083e109430b840d004618f42df896c832311fc0c8837985960de43a487b30f721eac20f8915838e06e430b840f081a001c31e86870b72171449b43798596107c2128617062e18f42da85bf14fe1f0a0c8c47f03220a2c14382a506f2245401e8761007e01043a788e113620b043b981c90eae11543bd8221088a17444c485b309ce180248ac47f05160de4147841913d22454181866908fe260c1608a59100e20343e6881d0b36245e312841f084a18f401181b9081e10342e288c4922b0b44539845512290de61bc8455122d27a61478287015224640a182b9044208e4470816d002e003c074419188fe06443b0876b11c20b043ab85118442107c121861714d5064623f8191054a0c1c17f86690a260de42888a730136026417a43798fb226c443981c906f221ea288c91900f229b40b68389856209020c8c4a708fe106431b8191071214444f48a73060a19a4541c2c1103a1894212863d062e16d42df881714ff164429f4a7385a224a414d82c101de1e3c40e89cd0c4a204c3278923143f17a440c49e988aa144c18282d1122b0b04379c78f139a204a1c4c3e507ce107c212861708160c5c31e88730b7e115443d85910711144625381910a22246418282ff0a2a29cc1898315143e080c1c5419188060642288c4a70a22144c1828919032301a452a416782ce064432fc2cb0f5906463fa87ef08c211fc470819104ee197c3e585850582) (ReplayFast.packedGroup 6 0x37c00d8a61843a0ad252ec75b104e208408481030eb620840848a4e8207040c4a08a5b847a0ad24a0c17112820902527c07913da036c06f8a050035040e12580790496090c03f8219043a02a400d814301b6040a2a3c5470212293c0b34a55843e06da527c2650eb6209c41089c5938a02a403c828d02e21f3c0a582b1039209244178a078bae17441d949c5831a05c411c82ba919704ec00388cb0d5d151e0b385470eb6209c08486371322251c337454782ce27142a387cf05a21d6c4138825103e1d640848991128e20d44cec6250c9e18f42ce899c938b059c246882d0a8e1f3c168875b104e042414c829b1322251c41a89f3099a146423088230b1207dc4e2499180f21b422a3c1090a8e264427d8a0702cd2646168882d0532075452a82c1100a1d6c413882102121064368807900fe251c41a862513e6193c269863d0bd220ac2da85bf106220bc2c6898913211b461c481708a8f29541688547149e059a2a3c159045a0a640ea81f302260814103804300d6158c4118a35105e0fd44d789850a0a0dc40bf88310a8e22dc2a48611016e0a0c0d386d10e761ae252ac109091a0b044028a4f140f20b4168875b104e208452a84cd032a27cc41a82ed09c602a450380db13d9295628c851b08c204a44f681750106101a527c109105a0b443ad882705320a6c0ea8205040e010c032806b0ac6208c4e289f3128e20d24e2c4cd0a32146c22b83ed138a20aa51dc4cd088528c616087e89443189c2dc863c943711dc32e4a0d87a60f5412349e9901e28324edc3db0ece20ec44387d904030804470494b91c2216a48ac06b02652386312863c918316fc31e48bd8f1614460e487a28a1b0b0440a43af8582201c3aa880d0f9a098648a89d6840317142dc8a1a82cf0b0440241098592042432f8167059204243fa87ef0fd6098423f88e10b36080433485130a1a200c312863d0b6a16fc2e287fd0fea1d4c3f787f30fda1d4421289b114360c5c3fc87cb134614fa100c2c10fd2166c3fa87530fe61fb41d788030c4a18f42da85bf0b8a1ff44ef830506061fcc3f68751084a286c18b87cb040214fa1d7c2c10fd20b9c4a28a5a832316b432d410988fe0ebc0b38261117a042416082cb0f121edc20f86170c7a11fc2128317063e1f0c2da853f0ac60c6420f840d081e186401187b90f661d2431b841914ea23042dc8a1b073e288438187010b1a1cfc3a187c50cfa1b8445b89db000e0d840ef811f02360a642a6817b0bd20b82084c19112fa056423f89830582203c3ab8809100e2034527859b083e109430b840b063218f44098a1b0b6a1f341458a6d0486092c10d821f00f205a403f8108832310640c8885f0eca20e44f4894a832311fc4c1819107d20f9c3cd841f084a185c205840f081a0c5c18f863d10e621ec2da853f0a22289e077844c8a230c7c43d831910760f6c4c9811b0fb20d842c689db10fd06464c1847f0832064414589e90e9e1d843b4875f11c2166c21283191435064623f81910ec21444470419194da11fc20f86170c7a16d41258191146125f6160880a875f22f4130816705960b041d7885f0eca202c3db897d050e0a3c48c894292fb217c41c894b91c2088451d8240875f11fc16082cb117a09840b383af101e1d5c527859b12fa0a2c143828f0f9a02a4513881d0cd224a44a54a27858220344038a2692fb0ebc54982c110120b2c4078a4f0eae29b452a82a114ba19a418282d1053229940ea85f70cb225f42b04a5d88fe0b041d78a9314da295415087cd0596203c527859b101a201c4c189171039295617f830705a2144c264ca6105350ebe23f82cb075e1d843b5874b11c2166c11084c905161d3c52a878714b30b9c15a4a558ebe1da4513c983122d26762e28a1a899311fc165874b007600f4536812d08ae29ea1d7c2cb0c6e10641d78a7509921f2433482e7060a0a3c4ce44c988fe0b2c3dc87b31306189431e85b90b8a13241458a1b0f55132623f8637083229d416587b30f72189431e85b90b8a277c2da824b07aa297c2644a1b883e071c0dc840f081a2312508c4db09b223ba4efc62513060b4448c829b0c9e27cc05585ed030a025435086eb0e120e7c33dc40d083d0ebe33d828f075e19a41738a1b133b0b9c3348387870e29021d7c67b051611fc1d783eb07d20f9c3ec89b110e6115c22280ef053a07540ed894f8ac221fa1d7c28f050e0a2c23f894f015224644ef8313075e006418a885b0bfe07b4312863d0b7e2844427467b86fa29b423f899d110e189431e85b5144e0a843ec867b049628c60b482b68cf7189431e858310760f6c4c182d114c60a6c14c864f13e6115c0ec8603030a21cc52280fd086e0c841b8867b009e0252513c2ff060e144c531499d94da11fc4a7819105fe0a844ce8313075e006418a885b0c4a18f42df884f049605a415c82190bfe07b4508c53f0ac2165a4cec8e1044228ec1234191832224624a7c47f0b6a18f430b8625083a216c18f88e10ba222aa45ec26102ce11fc410882710460b2c3d888e1058220141108a3b049216d42e8863d105e18542c1899c84c3059c164847f083218dc5088a5d04c21fec3f88a350ffa22f4235878d13ae109430b840b062e18f43fc85b50a7e253c3f887530b1a0d641fa8443099a14124a7c7cb00a2264c077898d11db0d2c22448bd8c6e))) (q (q (ReplayFast.packedGroup 6 0xb04312864f07c61a844f9829903aa0a6c4c188070f1e27340798a5d150601b41024991883204242a38103132229b400b800f01d205d40b7807914c9252e306860b0a5702ec45f450d8206151c08484190a56143417f82a50582202440a848d13ae109430b840b062e29bc40985b50a6e26641258243102e01e403f81eb0a7e05bc2c6859101d211ac1ac80d3089114360848547020614ac28684190e0724a417582e900f205c40ba80d502ae03a41d8800d04560902286c50d0b6a29ec03c82c1102a123453b450d94fe1432295c991083229b400b800f109603a4246817502de107c03c81430152086430b82430b6a29ba081c547021214ac08146b58a2e21da295c52b0582203a295c83b0ece0f6c41f83e507d21ad428d85170cd2118422b888710be21cc312840b0d42186c4a587d90e060b4416e82ff025205d40b7807f028e006c10e81c70486160c2da88e1036e121c24b81d513e20a741fc80fd0a560252381c7d90816189430d883b07ce0f6c1f58299130e27cc32781d503ae21fc26c85e50ab61664297852d0e521cfc38189b112af125c1cf494b87d20f9435a85170a36118442f85830cd2221c312845710e60a8417f82d105320a6c4f9864f03aa10dc2f48207040a21fc2c6804310f60c7c1b746b587d20fac31b86b505421f644a583050cc619b24a5c3e707d6250e1688299130e1b460ea894e824f17a4327412580ca240a081c5470212049c18282ff0542255c3348103024a0b0436849418622186a368c8d91012092c4cc824300fe07ac0b780db0242006c10b821f015225041d941eb952a2a2c05441258b6a04940f582c110111a26160881c83d7260c2da82c10f9a20740e381b9039218944708817090e125c50386a10da205c40b7807f047a036c090801b128202a41268689099a19342f085e904ea07ac40c494189ca065a368c47b028a1a2412680a88d430b7c14d818513e51a262c2880d100e27c41f6851708c2115c405899d1025049604c807913da04940b880db07da055c23682c1100e1d5440687cd103a1614470860b092e184c2f681f513e20b7c14c41038d1216d436881031296125c243810310b61f4c31289408a571a8434d86eb0e7e1c2433e839f0a56001a4a0c5850206216c41e83ad062a0c244c185b5038e06e44a0823d0572050c054824d12860b7c4f883ed149e145c26684f90c9a178413a81d5053a296e0778448949f20f4184846108ae20e4423899d8816267447f49f18c16184c2f2828111dd26761fc835f012a10f434d80fd11991b462da89ed024a04a409083ed0a1e1b4442d88e1092e121c5278309062a20f442d87d30372072431c84450b0a211c305840b0bd2179430d839f0a5a1c0c39f872892af151c09382ff021229d452d899d0a1a27c424682c110122a6406d80df025204844d8801b1026090c223821712ad2a660ba816f010601fc54a80a91516090a54ac14502820ecc00d8a8f843e090a545c21b042e0ecc0a4801a946b123451a4a5b94b614324f8c09900f227b40b880db025204840ab847b088e0b0440a89f1102529fe24682c111c22072092c07913da04940644a75824e042453a868991b21a22532c14314c929d63688a5b109529ce266866294df123431e499d8a8e049c53f830492870a6432781d50bc209d2344c2430432250a093c54702121a24160899114ea24a4093899d14f6020c168881d0f9a189414c829b130e295c32781d501de206426685e110120724121881704d602a40c6816f14e60be4545846111f2162c53785169517101c28b845706ae15824cec4fb024e29d4494899105a216d4160881d100e1d5440687cd0c4a2384243849705320a6c52b864f03ae06142f2839f0e061c0439f87430cfa1c7426e80fd038e001a344c1090a8e049c53a892913221434168848d058220744038755101a26743e64127932229d449482a1060e29fc3448a8501060b4454580a9032a06340b78127053207544814a8b84d6090a344ca85010616d41688689015206540c6816f024e0814544c1d50531049e0358127080e145a344c1f305a20934160881d100e1d5440682990c4a193c47081af0bca17a4243849703c60e7c34486c4950b05c40c682f5150309ac1204a7f8c6e19b253ec4fb0cd929ee0b88247031a09ac17a4a759322026c04c807913da0bd40b880db02ae11ec1258a5b0a1a19a4539c30714c704a428c4a5b8b6a27aa4c8c991123124ee0118675800e074c33a87410d791b4652d8a628a8f151c16587b08a8f151c0b3810908321b4453a8a730eb6209c410817502e2050c0a5814701d200b449d82490432088405483b3018e0f6249dc14b0eb6209c410823b140e20bc0e487cf051a24ea53ac75b104e2084084841914db29b452d894102ea05c4120814b028e16bc07483b3004e0f240644a6d8486092c10e807f138b006c492c147056d1b463ad882710420424368826513891b463c882d10eb6209c412881f10421d6408489cd05320a6c07b80f30da2020c03c8947106a189432789f3099a24942468a5c924b18f42da8243056208844924a5d84b606bc243849709ba1c7c38e873f0e8619f43608701000e0e7c0e385ef03c5151e2a3816714ba29b4539c239056929b63ad88210212298e531817494bb29740b34a6b81de075414e4a658152086415a4a6381b6) (ReplayFast.packedGroup 6 0xc4e189801a8d0f1bac34346e98dd61ba236fc6eb0dbd1b4e37586d28d8b1bac36246bb8dd61aea359c6eb0d651aa637586a88d2b1bac34a46918dd61a421cfc725073d02563928094800f1c9400347238e4a1c8a37dc7250df51c1e39d87068d031cec340470f8e7e1c3a20bc73f082d1b0639f86c08d4b1cfc35246f78e7e1bda38dc74312991c0e3a187028e2f1d0c39847138e861c5a377c7430ddd1b5e3a186d68d2f1d0434b46ab8e821aaa388c7410e3514b6396852c8e1f1ca429647078e5614b220bc70f082d1a7e38984168d371c4420b439f8e0e0e7a04ac69f01291a5e34b80948d0b1a6c04a40078d0a001a340c681000d1a1e34380069237162c5124911806a274a473c31113b1237648d891091a300cc46e412585420492382c4c10e09230e2c6853e9183117c4b948098ba6263a1adc31506b5078e01b81e2882f0c3c20b452d862214b2196c30b065917d61f185f489bf0f8426f44dd87c21372197c30b065d0cae185832a80af00cc02b40558066015202cc03300b1014e019805286a700e41a9435180720d421a7c039069d0ff61ee83fc820300d4080434586260d12037c03b00dd101e1f2840688130f94204440587ca1012088c03d0221042e01e810a821f00f4087470184d223420f7c03f03dd17f61f585fc83db00fc0f641f1807e07c227bc3e909ed0d0e1898342868f0c4c1a345ff87d617fa300c3eb0c0113e61f484f889eb0fa427a4357862a0d5a1acc31506b1043601e810c8d6b09b450446a187d2258234cc03d11cd0de61f483e50d6909d64948378840316141608807101a0804312863b04ea18321bcc66909d6198454b851a80db01b41bc8a928cf317a42a3c5210a990ebe33484e70a310de6036837905961eea1bcc06d0cf2151c16587490f661ee43c48379075e0a943d582ff038e06e4168891905320a6c055896c875f0b2c03687c90d4218942a386790f121ee43d9822d0c6e0ebc470841f084a23042da85c50b72102c20683170f86277c1cf853f060a1c042c6866d0e861f1427d871d0bd2137432643af83e61a8431282cb0f721ecc3a4848d0c761f0450f82dd075e158c2b685830af21f143db87c30d321efc22a88088d3303e447f81190236008c52343af85ba07cc31287b90f661d244b5894b0f8617842f285e90c960ebc3e287010b1a1d0c34c809514ca1edc33e89d50f7d19f620580f908750de616587b508322944173866905fe1f04152848d13ae0de42128617081611ac3db8317118229bc3df83f50f8616d4282853f099a268a33cc06d0a8e042433c867c8e130d544ee46798596247c3d585850d420b2c3dc87b30e9209843e082010372071c3dc87b30e92189424384970c76230c16e89f107da19e4003870904eb17942f482748e13193430684cd03ea145c14e845701fa1efa33cc6870cf21bac3a187090d320ebc04a85e505021832461c6250c9e261c2f2827584ea230c1d7491f85420bfc1688919122f0a6403281d5040920264c48a6b14491a7634e80948cfb01b42a382cb0e921ecc3dc87c914a20b9c33482ff0f820a843d58261891a09821d7c48712ad09d6394867d038e06e40e480070a5a07ae207861a820712341d7406d8206151c084806d07d20f941ed876710761e6c160880f03d621dc28d8669110e18943508275054a276c17f82d1139a0a6414d89f30c9e03cc52e427580da040c3cd8547021220ec1ed82c1101e07ac43b83e907ca146c33488870d4220fc20c863703e6287c16882dd04ea01fc15a821d13891a2607c829c84eb07cc3b383e707b60eac1d083eb045a05c40ba824b028e16d42ed80e9004e00b413a894b0bd2143643f83858b1a155a13ac3e707ca158c2c1838d10bd07ae1f3883f07d2275c30b840b14de21cc2da82430496087403f801b028e05bc069844c80db264428684fb0206151c03682a5060e0bfc33482d10d12283c16086250c9e17944f983e10d420a6c14c8983100e1e3c4e680f314ba245a036c9910a1a040c2a3810900da0b042a383050cd2260c34486a103e613ec0818109083218dc403880d0f1e0e14041807900fe287c16e81eb0bc217942f4881904ea20242df863b102e10942c68a3c9013203440386a10c4a260c4708487092e0e7c38087430d320254532880b0b1e247c29f831713de23fc1aa881284eb13ec0f986a1100e20343c78a1f05ba01fc03c8625130616d411e88e1090e125c1cf87010e861a6404a8a65101609d40548809123f205c2bc896a9013163c4048a0709ca247a13ac1e904e925ae4b5861914db14cc2104a658b060fe40268613016e047a0f5c80d100e18940f984fb045a193426681eb129617142dc863b083e26c420688eb89ba0e7c475871c83d720242b185830ada15e44058819102e247c1d98a07048607ac10d821f02de02a400d80d3032d247e3c7847d101205240a2801b0152247c0f380431312046c527c0f91025287e312898305320a6c32789f3139a06bc079825b0bd2078c52e86bf133b10943a180230e0719e40034385901a07cc116817102ea092c12080d50b6a16bc074800d004e08ac12680a304d2055c10483a50ac6176c4a5858d143d01b620c870305a201b417c8a85010601e414c868903aa27cc26685190a36101c1c18385041101b616884fb150a01e403f806c93330b043c7406d8d12)) (q (ReplayFast.packedGroup 6 0x16dc29b89e50d0e1fbe20784208ddf220c00c800f002e1e52000c0010c3a0724446451190de1fba000c0010c3a1442000c6ef0002191430e8b01152d1b760258137833e047a000cb090b0a18c455f8ab503862a5456389c111aa1c9c00086dd05a219142da81bb026e291e13b83048003161455a8a95158e18c455f81c313822b3c550800105a219142da8a4704ee0c140ddc61d147d00062c28ac70c622a5455a8abf038627045678acd1542068435681bb000204ec55b86c70c9e0abc2f281b904291b765678abf0ca2193c55e84dd0bca102c56e4137952a235438689c1159e18c4309860d0dba0ff42f289a10e3604dc4694b098b0a19142da861d15fe28fc58485e1160e1832584c65b0cb20bac1f482a5060e072454b877b138d2c1e13b8b05854a0c1a57fc1c911551bbe3778afe96070b7c16e89c0960317540e4881695ff072457ec61d102d2bee0ce8af983060462377c6ef0c3a22f257bc1a30a152bd63098a4707f62702579cabd083e2bc656c849e95df007c0fd4aed8e0623344e085e713592bae240850695d314a42a748fb91f6199c33588a491f723ec41a4ae787ba0f8c30846dd87720edc2124007800e1b72572c3dd07c21422571c3f30916184c570c3bf084914c613d805107ea07ec12d861083632a84567842115b2008c30d827b036214c42d2859f0c1914c613d8677135a1bb457086110c1a0fd4298832c95c317ac299870e95bf2214333882495bb2b6438d4adb87e6122c2824001800a000407a4ad9883e0ef4210449f8d061c6424f4715957a1a5c34e87150e42137420588ff083e0ef424f41c38096047c05c80b7023627bc5638a950b0a184c0fd86110b3a070a56ac7030d7d070e0d78acf0c6203cc56a871703761c0c01181c3084a0f042e64ad58e3a2b5256bc15f083d04de206813709122af423a4ad58c620b5c4e68ad38ca22b4655e84dc959f0c3c1858420959b047c02289908ddf1bbc0e48ac10cce2b2e30e882e9583187445540f58b0a2a844a08a9513821a1438387030dee01444c983f506e60dc420780f506320d4c560861a95931c7426e4ac78c622b1454e8118957b1034237841e8ddf18743188abf152a25040dc81c7039220bc335889f157227bc55a8abd13421bba55dc1a5157506ae54a863112822afc0d589a102322a7455a8706958711cc5614a9d8c62061454e47078d2e27043768703081e107c21083bd065906ae3188941157e2b140d588d30d6e1ae416c88cd0c9e103c2f985f10e0e186a562c17d02fe1942469c8d303552b0e06688ca9583149c38d4abf87c60f843264941861e250255ecaa113821c0c207841f091613fc38d85e50c992aee025828107f602f255cc63109ae2a7255bc27d148e16ec2e4871a948f184c30683f3148d2ad631882d9156717b432741bb8376072c3818a6d881e29b430d46ef8ef221e442689c10dde1c0c207841f0842122c1964aad8fb22ab2558c5e10ab12abe2e089ac955b003c00c80170e612aae00680e8955308fc4e3817502e203540a2800f01d12a9e2668aa58bd21932551c0d501d12a862068481083d2a7e2f285b70c192a7616d86508fdf003c3f74a9b833a04624edc82713b52a6620589b292e7003c4b94a97838229a254ac0350066046a532ca650cb52a2e1a585e10aad2a162e08612950716b42fe4a7f8c6224c253dc631024d29de2ab855d04e217fa53ac48109162792532c5e10c1929761fb83ef140d291e2f2871a947b1a1437b8350848b03041224a2583b615ac290854e931f003c4c74a1f87da184a504c18d032a11f2503c4d109ae23ba4f7c04b034a047a4efc40f01e603424d1c00f13452776207841e93b7006400b800f0ec127662f288c493a70fcc47749c5899a0d2c22246cb800e1b2c10a49a3802e0064396490f819a04ec487810093230b5c4ad894d0531263e00c801711f925ce00c80170e8125b6028898c8fdf00643f7494d83b225324b0c72109b9255e4e6867d05a2133432e494d83ae244246bc321084904461ef88d706a5035e0c580d70221252e0ea829d01de04b40ff812e86130c2439288ce923f0a2c15082fe90b7290c00b485782a2138423e485390720ada159c287051e0aca427c5230c35212e26884d313ca1a0c34d8687108f149430d42b392320acc0544843826604ac2298110907f1eac41ec1c90f8520e60a883ac904321bc10e8221001e1fbe00b875c8fa7086410e872901511ed650088cd0d7a26b42e581d28eef209c110800f104e087411080170ec1006e3bb801a8f2b1e0c3e9476f8e8e1e523b0c75b0f691d763b788428e971dcc3ae47438efe1d0a3a0c74b0e811cfe3bd873e8e771e1c39d47318e9e1cc2396c7530e591cae3b2872a86b70f9c1ad43b38ed60eca392c7690e491bae01886ea862b010418a43098ebe0c22380c03f0e010d5e1f3835686b30f9c1ac47298ed61ca21a9c3df06a50d461ef8350869f0f7c1a74353861a0d4a1a8c30d06a10d3e186834e87671d841d9401980320eca007c00f0765005e00b83b28037212c00d47d390ae006a3cac79500351ed6410801a8ebb211c00d474390a6006a3a0c7b500351cfe427801a8e77216c00d47318fa6006a396c7ef00351cae41c801a8e5320fc00d4725907a006a375c75d00350eb61d6801a862b0c5400d43098612006a1d1c3a30035) (ReplayFast.packedGroup 6 0x20141508113058e1fa4145815b102a123c48389b1063e0ca40df880b083e01ac30b840f040a07545a4497987ea1412292c5230a49248640882cb1745056e0ad82cb1035056e490815b0f1d24864028ba7070e0b1c3f4438785420a2c490415b839e06fc0e887e90c3e20444bc861f10220e1c0ad881292f3203c3aa8807101a11fc25a84a5083e10944c7840f081a0c945bf415b900a19ac30f8811101e1d54403880d0c8a17642e9898f167e1384405845502b625e440e834b06aa2dc440c4bab8b6a2ea623f8644974f07243e64ba5890a13442824ba38c3e206a5d0ca010dda0caa5cfc5fb05d2196a59bc355166d2e76129850b0a0e02ec0c38684966306fc46647578eae206c30e8579102d1d5e3ab85790b0a205c3e6880505921fa4145862100da2042358c989166227521c3c9b102be03e408c415b901e1d5c16387e90a36100c1c340ad8c3e20443aa8807101a06fc0e88579167e056c50086810d161c2c3588b9d083e109420683250a6e02b40d0819f03320ff4576860a815b047c08c805701ee02b409f8162973b057c244811f156e015c5a9c0b3016a184a0adc40f01e6277c20f815b0231286e23b8a1b16a619625cdc021065d2e6605a80b10a112e5e58c8438972b03e408e817d13992e4e0d2811c919f07640eb88ce972307dc08d4b8f8326042a476c29d0a9e03bc4764b8d891a141a5c5c3b711dd2e26544855c970f120c4d64b8589aa133c4774b8396de14e25bac57116e92e062f685e511dd2dfe2cd88c496fb009c1054b7b87ea15bc4aa4b7980fe092c5bbc2410b5e08aa5bac5eb0c212dce2b7834d06e12dc62b285e9137919e62b28678937f17a44df4b6f8c2a18f259fc583063e06fc2108619081a2cfa5b6c3f50a112dae22484430326034c0854b69824e18542a54b67803e047a5b0c62d16c12d962058438955f16dc5574b638bd2049c329862d140d2d8631788ee96bf03bc2224b5d8c32152a5adc62f0c99274e1fd89d296b309dc3084b57869610fa5aac3f50b0e18425a9c2e90bf903b630b8b3481cf039c00580ec96a30a441834007800e0b3a5a7c2730bf92d3645b891096970f3429f4b499282260c14e82990d02060c3538100968f102c207854f168b1c0c37a834e968709a40da8228968318c440d4b3f956e14e259ec34f0dee26b259dc045023d2ce6208841311892cde27384428bf317e432d4b3589a61932545c43915161932599c42515420c644774b3184e207b2597c5390c3210721c3c66912520e1a593c669164d2cb61fd81a5124d2cae2d2861a91e3184c30683fb07e623c2594c2d7130d2c5e28d83830a312c4616a82d30d09040e2c2810284eb021c0ba420190c60d5444a41038a622c5c5888811100a1d54407875705921fa40368277051e040c40a827504012c9e4948a4704e9236614788d8964b0d2c1b84b2386060c1c1478928964305ec0c28506963f14cc30d4b1d8a4614e258dc0f7158d26864c9817b13412c6630c854e849b09ec1264525935a14944664b178a622c4440888050eaa1d5c16481030fd22054036866904ee0806100881c95671c6c5818ab311dd2c5624688e09627084c2d54b11858214c2587c2d70c9d2c3616b82ae961717c43274b09833a03dc08e4b078bca193a582c4971603171431e4ae38172184a56ec3dd07c21412566c30f06161072554c3dd07c6182a366c7f30ea21fb4477453180021f3429887e50af218743f045318a621f943e787d90e9e0af415f86450f961eac2ec85d315522c12298c7db0f161f943e786670cd61f9c3ef8ab9156a1f443a687d715420af429883fb034a047c285801f0166122c57a86110bca0e7c39985cd037e2ada298caa115722ad431889c10d2e1b341418ae30e361794308864d07ea140429845e7809a047a298cab50d0a1b0408f88d100060b5c14c8a7b03c5070e2f1854a8003161400040f585ae0a644e681d51312226a000c531000203d440d41b195b223120d5c299129a0a6a07ac7a7112206c431880f505b62a7455c8ac50ca2228c08e84cd09b6014428c889b08aa21a207acab50c6222040e182bf038e06e40e480f5035506c64198783110606c40bb82bd1002271c58241b190662c1c44887a7106622c40d888a3057a20040e488a90f06220c44088550f0209d4055828f060a0b444e6898705360a6444d88ad03aa07644a6898902220114011836f10d109d613a8a40836322c4419888110aa1e045718aa113de0af440082bf038e06e40e481b10f8d14c62c285308b47068408c453180021e9c448881b110221543c082bf038e06e40e485e7154214c40ce8afb023e03c408c81f9119a060457189ad0c660abc2d485a30c1914c615f81c7037207242f389ef1542220442a87810a6209ec0fc8685023623340678ad91599179e41988a30cd222c40e181aa8a630afc3e381c90372071c41982bd1002220442a878109f62a844f78ae30cda06c656685310362279433b86870dda103c1968420836314c44348aa11152166c2f381b10c1a184437785b507da0ccc04183d8959b235407a863313c909362f3860c83632b8c2988647110218cc12681b10f8e102c483848f0342008c19685070dda1c4426f424d849a1e0c44188810c66179c0d8860d081616d444d84ed08fa05144e388d901512b1e16a829a81e303c408c4ab78b82)))) (q (q (q (ReplayFast.packedGroup 6 0xb2416582c108fe1fd43dd880f0516145c036886f089e116c439885f11d621fc1378c3700fe027406e89fe988f0f941f4851a988b1fd4620c28b00d930b62dc8ab28c0b30b443988270ece0b2416087f5101e0a2c52486048a570b7c295460587ce0fa422680ef0d321812616c8270ece0b243fa828b14921e6c53bc0f914a60a6a4a1c76707ce0fac1c248eb8bd215b431287d9869a2fb42a88297024d1d9e00e87d88e5302c41b946d1869a10e21a0c07f02e500761a083e707d6250c00e82b68c0b181414d4609889a21ca302c2d1056d007600e860487530eac1d483a1131e0fa41f582e70cc518161d483a1075625cc1658c44803b0f9c1f58943003902963688298803b07043fa83e907d6198c4438c450c4a00741d583a9074202944c781470c0a18f423f8a61188118161d583a9074202944c78c45028e00742df887b0c0a29843944605988a01fc06f817502121812238c5bf14dd007600e8341901e02961608c44803b00743cd80a5188e221a052cc450c4a191c2e387f5014a21fc1a08c2d024d0d060f985b5188a16fc43d887f07520eac1d084710b2e0b2c31d853f12e60c5c0a384250e520d0443746058c4221ba238c35d188a18940938aa5030e16fc43d85b90b8a06e40e3863b08e21864310841f10dd11c62f48c450c4a161441d876707b6152c30d8b3d08e22ce447540a58f3631142df887b0a8216e42e28585110e189441d876707ce0eac1f5856114ee07542c5885f00a207ec140827b0c0a1824327864d06e2061c3758110803b0e841d483ab188a16143cd8c47110e0b2c4b98147104e23840e087f503e61d9c1ed8699054a02941688a610e5200745d3887301f20a740eb899b0c1a184c2f2864b07722ce421d4c4787d20fac05282d10cc530d61f483eb05a20b5c61a8886988b220c30e81c910f5310e0d08506836b0f9c1f581b50ac13106394807f01be05d261fc61715491f4e5ff89ac83db06d40f640a5987a273443940298052092a04ec76b014a02743e98242886b10d42a74c3d87ce0fa4513829a9877191c1794c3981e60a7261bc17102ea051c0728728986730cc43f4ba18c1a2e843054c358cce1982619cc330c3a21ea619cc33039e1fd25e0c667178130ce290856d104e1d9c1ed822d043a29841458a5905a2090c44385b50bd20a6c45b86530c1a182c0c2852a98632d4448c8302985f0fd43054c2d85a22982615c1c9114d30a60848828984b102c45c4c1d96e22a941a58a3a9407282c3284733873e1ccc2e6493d8c3e20ca137c1e714050996530826f043a09041328013183a08741378c210566309a132c26f002628141468265184a24f2613ca3f0f9d308612485d1184109be10e801300f224644a382bb031a09bc1794c25831a02a2611c5d90ba60062610c5d7003115f6610857d0ae2229a610c7e10aca1f8a4f1c04f13c5307e16b8298983b052c49e4a4182e201e4520415b83a2056a60dc28104f6281a301c6030bda142c28281a5140d306631784d10c9a180c2824c178816305626984389827089c15d4c118afe303e18f8b48981b052c0b84c0b80fe092a604c65104ba1932603c2e3044a0ad2602c2190481300e0a582b6980316bc15a407580ea05d2515c03b060e0c0c13280c314552ffe0e381b911992ac60ea8ab097fb052c23e484b9282212a5fdc04b17252bce5678af2968f0c3c5a34bdb809a278a59ec30d1679214e0088852977b00fc020855a90970f844254707959e1c1a559cabf156527c655489f097430f745de4b33959a2cca38ac3e10e2923c657388f095e70f845794b478c322d1a576c3e315d92e765728b9c970b0c2c5ed4a5d87c2297250dc3b114352e061f18b8093a70f744e94a1187c22e12467c037119d1bae1f08a1086131bac1844a0787c2281a59ec3e116792de61858ba096eb00345bc4b39861e2ce2000c1f300012a3e13d8b74937f15944df46b18b161ac24d5c5d1151d15a62b489aa97ab16445ea4111807204424d1c7f51345263e407898e86b701041ad435980820d625fcc17502de01fc0a3873a97df221c0078bee8387103420786870dfa27941a781c297ef11dc27c4bf584420aea5f9c0f90b452fc61fa856f06d52fbe4438019002e1cea5dec60917792f262e9864490a7054400a800b0762214c5e482ba97db15bc1a68b5c97d702e405b860e96bb2d7421e4be9863e108259ec4d309a22cf25f3c58d0ab9056e0df815a86af01041ab4be5898219125f1c29100ba083a5f0c1e70ab12f7e1fb850897bb051c0b949c98ad214844e44bdb86360c8c4624bd98c4a19325ebcb1908792f56031833b07192f4e16082bd10012f461e48408979f18940934bcd879e0d225e5c2d714f52f261358228978f2c0c4e08bc589ae19425e1c5bf11c12f061f583e90cb12efe29085650a992ef64e986070b552eee2ac837b0ac12ee6070845f08592ede023811e976b138c32e406f80de04c25d9c12f004e04c25d8c49b13611bc641586f110652ebe10380c304152eb6165883292e71eec4b9455f8b1e0d542af426f84d609bc0db4ba787ce0fa42264ba3802e006418a874b09ce1134221845702152e4606a847c96ff2e4414e4b498842186429c415b8a6e2adc2068420815b0b2c40d8ba703e6056c056878e967f121426885068d3726b434d89218c5a186a0adc921174e) (ReplayFast.packedGroup 6 0x2b2e0a38bf5002d28ce6398825103e1d643e7882914662b2c16b82df05ba2e2c26880ae82c70ad410c80a8827f076c2ba8551053a0d2c5af40af891e31f420f86af0d0a103c0d1813f0a1602bc0b14b8b95960b7416f88290eb2207c24788250a0e068c63e8684959720a40ac8759103e20945c584cd09a620ac4c3883119022b2c5d64b8b891e194428385050c2e18b431782990346066c20e81d9171528ce3e78a33147d151e0ed8546946731cc3e78c4d05ba0b7c3d888290eb220940898c4f18ba1334269882b146618746344c4d947e1ec44148c4d099a134c4158a33037631a64198a5702120fa463c826518d1320e128829880ab2bbc02a4c819192112a1a0c0df0681254606d895098e731cc63fc7cf0f620b2c0dd883298fb107c2078bfe9597208c4148acb0f610a7e01a8037053d31ce4168c7308be114c3e7882b18fa27c641989810226209426981590eb2189462f82df1812120c24888230b121d6440f863b07ea27c263ec61f18e50d1e015834698e720b43e78c7305ae201416e82df10521d644128159022631f422c882b09a631740e4848d1897312c4174c5d8a0e31742824c7d9052118c0dd8c7b906604241f4826518f22e9e06f8ba698f309944a8876100fe05d24a8c10512a131ce0898825103e20a44c38c7906ba11644158c1706a231cc37a4c79853207640ea898710620a6c4148759103e20940ac88230b1206ec4198625091a29bc4f9864f164216742f08a5d0ac2142c1a589e3126d0e861d0835098ef18945828b8098eb174c00b800f0e55318605b8c6098e7134c498862d0c5e2b6c38d4c7194ba0daa1a1c07f068531be3fe831f0fe131b630d86490a9931ae2a68615154930fe61f843a98d3037c3b04c67973207ea632c14302d9318e310882e98c302ec2844c5f9812141c2828ac518bb02e449b4c15861a0c3c60a88449597269c5654c5b966a151430d4c5989aa10fa62bc035007210fa5e0c03b17813156056881698a7187c4144c5183462f7a627c48d189531364f98c4b8c3a20ca37dc6fb0d8528f61ef8a3c989301fc3ae4c4781c2311a040c4c1010205d2623c0db01be1d721a1c175005e13041a14c45837e1c0a61bcc370cb9266e4cd81fa9867003c00c8c32987b18844144c3789e602a261ac4410cc50f361a28083079a05d2619c0170edd30c60978133020e01940544c2f801e005c00c873e9847297c5fe483b801e20ea443c7ab110e1f2a610c06702652f0603380a8974f036c3b04ba38c3e224a59bc455166d0ebe22784b3075d2e3e332865886b715841ad8558964f226c16088129647224457bc2c110212a362c18c2e94af059c4194a41802200240098760938b03bc4e2422f8b0615e443241b5883206d411749458cd22512515c6211111289e15f87c69433003c00b80190e9527fe30e88b0938f005c0078019003525a630e88ac929f17dc2b04947867a003a4a1c0170032003c3a1433d897a0cf2495c0190e5524a601e80410891246644584b90f7923ae30e8868910f12b42e98aac9107060c08e487f94462a5c3e5487b971e110a43bc50b08de137a00ec01d186121ce00e8a2a90df007450c485f803a308a42dc01d1841099600e8264907700745d14827803a2c9a407c01d1645003e00e800e802f007400b47f5803a216a3ddc01d138d0ace00e82b28033007400c479b803a251a3b5c01d12511d9e00e8a568cdb00744954609803a2462054c01d01510bce10c82f28c0b200c16488b08a1b05b40ba847902ad12a6041824087d7007452043e990660b243f5433f8bae0cfa19ec0e5067a10b219fc33f0a7d0f9e5d687b0841b16dc47740c5818a031c10643e589c20f6e2538bfc877319c432243ab866e10b21bcc50707721422117c8910f8e12f425586ee836b12fc25484bb12e5007600e8826813b02d4308401d813a220c00e8bc1110d02961fd8af6803b0074052887305a230f2052c01d014a0b440da89cd0f3506d604e88830cd62a34623845d08fe0fa2052c01d05a20f9c1f5887712d20292053c6df059d00761bc880f045e1d9c04e8883003a029c1d5891f056a08a40da8c32845f0de4407822f07531a6415b422f845e0f9c1f5894f06f20ea444383e50f3617a414e81e1174e21cc5f683790752221c00e83db05360b7c08d81190162007c46843e9936221ba1f2c79b07ce0fa407c860887431a1c37e4379813a220c1f383e9186a0de43cd89cd0536289c43943798ece0af448f87f4845f07541178379101d08be117876707560ad448f8b42845f07543cd8379101e08bc3448872845f08bc15b4379813a220c61a8298845f0f9c1f4869908990276160809d110e0ea4413409d8c6e1d9c1f383e507d20fac32386050cda027411783a110de042428b845708c221cc42f88eb0a1908be1d0886f06f221cc205809d0ece08bc2c8879b07ce0f942108317071a010c4fb4379845e0e8432386370c0a19b422a8378845f0e84437809d0c8e18dc302866d09f6189441d83db10be160c58287bb08ce10bc3b58487128621fc2f48127154a061c26e871d0d8e1c6c2dc85270c1a16ac2a68253055208bc0d982128ed7189441387670ed618f42e38c448f770e841bcc86f0c8e18dc302866d09f604241bc43a18c42027632386370c0a19b441387670ed60eac1f283e9074221ec2ed85bf11c2)) (q (ReplayFast.packedGroup 6 0x5f457c4cd38306061c4af477190e21dc2668c3df16ca21c247ac47b11e92116009822301511dc6422877111dd2d0e2d88b4286cf022c12e860f0c1a0d9c1fe4ccf8166047a0f2cabf0c4a22020dbc1e5036d333603f824897bb2f740418aca8e2b193c328825b0e291c8e1e88722999709943a14cc98afe2d223b7c01100121dba663c299053607840ef8910998b1ffc1328acb0e850336066811899871a6423e4cc18a4e152a2b7c56f0ae21f5265fc0e502e932f606e80e50035280e3188a0312b532ee1a3842c9973104421d4cb7837a2312378c0490de132d606e80e50edd32ce25e84ab159532c618b88fe806f00e401b854e995f172c29c4807900e18c44a04cad828e1d0a655c17b05350c9e19384249953076414c4ca783020a6a35fc5e50d7d329619285c1165d070e20581c28e13163c3844c69878e0f243224b69991631a2301c5e50c0500ce0198b6898eb2b3463e4bf98c4a31d2292c3110a4915ae1328bf8820707cc08145478ad6151a443c3d3110d1c2622c8708947b00e451e434787a20d1a0f6c26903d9328e30e87c2994316140fd4c9f8c1a18441dd83fc993b0a140544c758c5a18bc16dc61705b51afe38d86bf03c50db61b681e29257005c007892a90bf1fc442f8c74993712d42ec86449933051c0b84c898a66108a627c1b303c52cce18583110a712ac60a38ab102dd2bc602881fa9563129c25b8aca94ff0c34188854a93eb102c3684921983e2ac4327472380560d121b6c7230d850b6e578896e85530db41b9857306a5023e0478791105a20a41548921106612343128759103e209453785b50b7217142df8603105e30642128b2d05b626b418b802311de27f429f8253065a158c4fa49219066123459943b9954227743e942db89ae05f45c642d984b21532154c82d124220a43ac881f104a2a840dd83b9100a18c416c82db05520af430e882f037e07442bc8ab716922bd429988bf18c2192c5d043b985a220b453f847f091e1ec462783b9105e073c15b8c010fd6052c62fc5d913b529fe0478791105a209421289dd1362008c4158a7f0f62068408c811f0a1626bc28380ef03060fec41184cd0c9618744a988d1105e20c412c8bbe94ff0a9c31b8759103e056453f470d8d221c3253fc61d105e06fc0e78006918f06fc4634921905a20a404787911666122c23f8aa10ce218dc32285b519121f3c490880514fe20ac5448c5e924320b4247848b1542207c41282a7189e20bc0e78579059e2d2436d8533083624843414c898392070441785d50fd52cce5508759103e209420f89b10c2e20ac328864f024e133426b85ed0bca20c44e9850b034a2ccc6448823023603bc4a94c5f8eb2207c3188a7b0ca2193c62f883109fe17842af811f009a208a62fc64f18be194264bc3f315d932565cc811c99270754648c043041132362e982210485322600f841f084a185c206864f0bda2e045b4831911a130362568c0c98ff0c942124c7b89160fcc2854c5f89ae2e0262ecaa111892da600f81c9009601440dc870696331c0c346805693e318bc2688650928f0c3c18584211081023e04788348de3013c467433580d60cd4017408f811e20b234fc5e916d10e160f38208811f023c4f8869f106618943ad8759104a044c63986f1128e134c16587b11302317c16882d708fe12442418805085a0e1419c83e914c2249418943859066260416f862509a6302459a842f10460d5c58c8384928f1bc44158c5d05a20b5c402883305961ec4310882f039e251c3f54c5d9056282c41946f188a61bc21c2c8310bc21d6440f8825062e0e14417857f12c6274c47787298e5214224b1c57f12c52c662b9834d087e10e414b8b188d3f187c04743438d0e1a7a047c829011e20cc1658833091a18943d88759104a044c52b8c5f09a631ec41541638b7e20ba047c8290eb220944f88113191a0b4416b82df05ba201404784d3153231740b18c4f18fe1faa047cc8d05ae201416e82df05a21d6440f882513e207cc0898c890fd6058c24789dd120e2a8420f80230c2e186430e882f037e0c9429b808f0d0e2334381829d13ca1b2435f821303c60d062f785aa82c729843ad87b1124a18743b080df068611fc1a089ed0286058a1a1c05f0f62037c03f802f10121d64412811318ba13341a1833513b6052c256847c8687037c1a149bd8ace26f2646c759103e20944f881f302260a6414d8c8d09a62a6460b893101fe194c2a4862d04b6317453a86c5191f06bc0f14c8d85360a643ac881f104a044c64481af191a123c4ee89070046023a646c759103e209431b861d105e0744047840f13ba1fbc299861b0c6218b416786df14e92f1e418892310450d0e02f8342811f1a1c34087030d4e0404047808916422f1c3168a7499170f8c1f086529913187463fc1cf105d30161428c0493e327c44164c7381c20f9a5cbc577069a2e5a51fc4d312f128ce501829a93e331fc3e78759104a28cc639811302b2038430f88330c4a322441584d318be11fc21689f1066e28fa644c83314160b4416b880507d2251e15a82b7191208840a58946991325441328760990f2154312894096bf0ad45af82ba990b18743fe4a0b8536282c4f94c81867614fa635c5e918d531e62bd831f06d531a65c08b610c9d313632986510c5e2e025c5c40b081e04025afc18d02a5) (ReplayFast.packedGroup 6 0x2a84428877d07f613f45c0896f084a277432788ad111e21f4428877d0c3a229c1948743988a2c0a388c88f18f62a84428877d091a25c4388892680031ccc0788ccd111e2a8469588510efe1df42808743034a00040368c7716b10006666888f0e6613fc3a181a113ba34ac11688510efa22b400082a70c3a0b3c453860396621b62000c743034a044c666888f0e6613fc212850101e22a84695822d10fa21443be881900022ad445f8af50c220efc3014743999a223c39984ff084a277428080f1154234ac43e88510efa1e9457d87c51996037c06d88190e862ad416081ad126e22b405b861d15ea1844453859d077e337a57dcccd111e1ccc27f842512de03c427d8647011e2a8469581a315f634f61658d3b9a4a22b257dc22d10fa21443be87e3123e0b4432785ed170222fc1df8af48e6703c466684fb0c8e023c4478aa11a5608b443e88510efa2b6c57d8d37034a0fec63087a50a0a123439981c90fc634ec0d187c49a77332c40c86310ca234e6168891e9a6f2e043268cf512de140c3084afb999a223c56d80f1154221f4428877d0a120fec6268b810c9a0b745b040f1999a13ec323808f111e2a84695887d10a21dfc3be81771572135c3dd881915b62c5c3e28ccb0f4a01b40ce8afb115a03c4328861d0c5a229c69acb3113592c5e2478b16996f2a8465b8d330bda08c457a4d3384621832698cb8119ea183265bcaa1033a135c57d8c7b023e03c4328862d003e32da697cb6d1a5b05f46554d2b8ffe0b240e788ad0c3a229a1c4c2a100390596073814302ca1eec1c483049a530c1c181828f0c11332e06d80df1995349e61587e2999b333440c82c11a01349630e8c2a999b33343ff861f1a370b244564ccd999a1f14683c2cb1a03187c4564ccd81ca03746654cb384ca1dfc65984bd09561d0c4a1807f1a0132b6132816f0cde32b246dc609126a236a662c60911b530de3b58c36997f32cc0b74c9980be083a631c07900fe182449287428f371ffc3bf807f00f2020c662879b180518a631484830c7930f616e8ca891e718c44794c2d85ce341a388c62507f630b20c8c5b50c7a23843888191115d2ee62da88e0961703dc57c829a938728f40ec829c833303dc0cc8118928b0b9c4a247118c56189440c82e7115d0da6247811f0232241c550896f0a0e270c1b480b501ee00841db832d0dda1c4434b867709be0b745854b9789362f0a5bbc4cd0cf92c5e0cd85069387123c4e14ab18f7602a403c8b7711b1215e45682c905960b043ff87c5103212cc132866f0e860374558466f80fe32fa2bdc66b0c890f962df857b0a710f6e25e8331177101262c481db069a2e5c2b989fb0aa21354294852705320a7412e80fd00910f46083812c852b20cc14a882d03921d64412881f18c6098441442f38b3e186a14ac1c9105e20cc0f98d25187a1064160880507ca0fa41328d2707a20bcc3b0807f02e2052c6888ccd0492092c1ec821908020a52179c14702e2020c56583db1722300c15d84e505e50f466938265005a0d143b083d119310f9661e8833039220bc16088051a4a0b243f5826507ca0c5c199833b11fe1d84415885715950f966948c3d1066072441782c1100a0b243f5835d07ca162c418866f1a5633fc68d466f839220bc2c588311066349441a866f0c4a2a942668b1687cb0b044028d2507ca20ac696867d099a2ff21f2c2c1100a14fc1f28d109a5b344429f4d2b95e220aa61ec1c9187a20ba694c8331a4a1e445d3ca5707d209945d38d2784ca05d40b7807f028e1d82692c109096620a2691c06b0b1e082a62ec57903a206fc02e832513ba3172666c26515961ddc6668760990304a4090844893731644640434988f626e2015c02b07a20d22690c0db01be07243984caf8c62186a5d9c27b05021a72082c105089101264f188ef13820fbc381804906e101be5d9806e9673104c2088b39170a32ba68fc14b02dd347614e82990306040268dc4e7056a335c3314d198ef62a4e0e4874e944f2a4c5134c5f98be1faa68bc1f7191d34560278d13850207ea501c2d714052c3e3188b0e9a23175c2e889da972701345c94d0f853203dc1704c5f8ba6317a686ca73087d2bc607c840b087a19f414e89cd03b607640c38a3d0096046a2bbc57715e1342e06a82b69a130a0413d88ee8b7b189c2de863c9a0f0ad466b865a9a0b09943c64bb589a610fa5c7cb8f169f2d3c5da4cc18bc63302681c6091801340611082b3048d2e3e2718b8e99ff0b444c34cfd844e0ad267dc3a5076217721d0c40b12be10e407e83a099f310ec21c80ff147933de0ed829c99eb1934329825316c133ce4a7859699e31d0c2b3873e8e671844309859d0e6533be16a8ced830a0a6a2b9c34d0ae6153a441c17d11050c76023831d06e533ae1f883f916d133a602680bc99cf03e444d4c9d8b7e22325f8cbaf193a081a4e7c9cf16d920de186830b106e2fc44284ce5897a12ac4e34b3183a22cc258cc1bf16312dd600f805695032a04672865a950301fc5408b7499cb01fc5ba826d04810f6e27183da99c70104226877299c312dc25383b291b7236c054405d82b62d22017c05d005d337e19488c499bb0fb4305485f8fe2176442f42db8c6618d416d4cdb8ff6073c44f4c7f891631fa2a6c56d0a99336611b860c99af16c413685fc99ab1f1c25b88a295f3))) (q (q (ReplayFast.packedGroup 6 0xec01e86f30eba04b409880eb0efa12343c187a505421d823d2c0131a4216523bec0090de6004401d803d025a04c4009875d008226c464087728de7004c00480110e661bcc3a04733807600f449646f385961afe30f87828d6b15b40004601808200fc2b045958c3a1dea295c5610efd0fae23f83aa875f1da401886250bd2049c305852b0c1907be020803d139a1dcc22783af088a1e1c26689f282cb025c004866b1936191412584b90109023e00c822a801f003c2e985d10b5a196c32c82e705d6023c0b281ef00220024009834911fa0b143a08307047e05c20f7c7bb060d05962e985d10b5e023c27382eb05d20b9c168859507d600fc0f7876b02ca0a8435a459585ee0b9c16885950542090430080790d6b289c379460185d60ba417382c113d10fae04782f705ce0fac51382cb0f5d0fae1f5803b041234621f5c2eb05ce05943b5408f89ce0bac168878311361eec183808f115105961f589ed02af03541a4408f939a07243d382a10fc9003e000808f001e0ecc2b68305051e209a007c017001e00641d982d105ce1dac17588fd02ae0a3c41d83eb060e25cc0b282c50ddd059600b800f0032187461781c9139a1cc41508c32811f2d3c4ba4001800222840b288ad10ae023c447416580022284418866b02ca34943f1420d88fe26c2047c10905920b2c16087ff0f8a023c40c416582ca20c4150877f060e0c0c437828b05ca1ffc15e8818811f05944188ccb011e05d20c8c65b0cba064435a82b48323005447a82b682cb06440b2888f0002215c45041918e6605960c888ad106208343bf86010ffe059417e806c8c03064468d41659062064445682cb0f8a0b0440c810908321dfc0478164832318740c88601114e000445087a5106219ac43e88510efa22cc32285b5169207440df81cf064a14cc3ff8c9b128611b45c788af0c7e173c4b789dd0cff2a7c2f28b310c9e094c58785ab0d92084a31fc41b0c3618b45fc88c502ba277a300c8a70322000445088310cd619142e9863e8b9f109433d89dd03a2231a0c8c8310002228425c87c5057e206425a84a51286301c32181910c0216cc16382210ffd083610687e31856173c44788310efe187445682c110320b2c3e282c90ffe01b414788da841b08342e7c0011142187c42b420d800222843bf888f1062083433586be841b223c2e78969041a20c22e7c5cf114e20c400088a10cd619a445688b3115e16fc470862512d5173e45388310b9e0a2c31fc1cf0ffd173e1838830841b1dfc160801d103105960ba816502e106463338c2c80030644000863f000220c43bf88ad05960b0416487c510321ffc047820d07a6173c44784ab128616bc15982408b9f000408488ac841b00042e78830832300040c88831041a173e45682cb05820b2408487c510321ffc659888e841b0004418820d09820f543e282c70ffe092c30e828b1a4d0836000847f0c3e223c418887d10a21df430e88a7116631742cd867f12861f1450d820d115d064600083d30322250c2e788ad059604243e284ab111d173e32180008323000423f8831032222b42e985cf15021ffa388c3fb0502184a33fc001098212b44a1859b097e223c23f887d10a21df430e8c5d114d023e132877f18c50006047888f0e2228fc3e280010cfe229c0e782c10ffe32b440c467f811e3404447408f8e2222cc453808f09163292047c711114e22cc51a88ad15f606fc0e88aa110fa21443be808f16921fbc33f408f947e1f14456841909f6191c0478711114e073c3ff8c2b0fc60a2c4da81bf03a222cc000887d10a21df418f85370a66219c4ec85d31286347c40c8caf188a102c3d28b911131276651f87c5083213ec323808f0e2222cc43e88510efe1df446c824311b6084440c8631156a2ae40f589d9174131163188ab5157207ac4eb8af5034a333a5c8c2a116b301ac22c813295f722bc3888a3f0f8a00043bf88310cce05d43228a810ffe27b411f876b06092a060e788a6947f1c4445988a7059622b4683888f106208344578667057e30b440c49d796621a12106c48f120e0ca46528aa112de277443e88510efa275c0cd81a31a6e2e0428086110c9e182c129820c93af21f4428877d0a16141c1fd84d717021d0c327479b87ea2e9451f84d309261424628819b170233d430847118e22188444747338c3e223a388c7110fc625a443e88510efa0982388c77f1062187435fc8ad059231043ff40f180d60a841074001800216143f18d2b1166333444788310efe187462088ac800334ac6668001115e03c43f186bf0f8a1c4440c82c11a751c46116888f0efe332c3cd883102e205940a186670f7601b445646bf81e234f43f140f1800222bc6668d2b01e21f14073883105160a841838667059622b2078c001115e33344478d2b0d7e226420589d7115a1c443d280f110611c4644c88310cce255a35fc001115e33344478d2b0efe1afc418828b0e223104528866711591c46418828b115e206416088ad0cce19145e48a810bb203a44a184ed17211afe6658819058220c445680f18516199c5244001999a223c5508d2b09f621f4428877d0c8e023c078800118f61c44399850b091e1f144b488a7185606fc3f18afb0f4a332c48f881905a218c455a8c1f0d7e193a57dc11f02b6184c30580b317011cce666888f01e200043888c7b0e66) (ReplayFast.packedGroup 6 0x4447e80a1013e025c020803f05820af428687830e5a020c25c864517920ecc0b7823f08f60c1428d851905ea011400783830ab90c2618480130012004447e803301d20b043ad82bd0f061cb433584b90c8a0e1c2ea8d18885707243bd430980260024008830911f90aa601d803d0259074e01d803d08ae04b2022c3cb080d00ce0098011001201143ae801b03a600cc27f8a9905961dcc3c184590eca269c2ca41d38026004400480450eba00cc08984ff0036028404f80970ebe1da401881d30f06123452089dd058227a421582d105ce0a6c14c87870ece2c844c0862511c213443b981010c9e116435186a704b616743b2871b0df21a7452e83190a1602c4154442b8022004c00481d30f06006c022875d091a1094520803300120044009801b008a1d740e9878305921cb448f874f08c6172c550842a8b9700240088013003601143ae81d30f0612341df897088cb076c2a644638022004c00481d30f06006c022875d091a2882215c01300220024022875d0036074c3c1848d13ba1d7c3b480310fa5074e004801100261d84004801100261d040e98773006610ac150874f03921652215c03309fe11643b280130012004400d803f007600f4095842b040a082c1e182770ac61d4c11b84ca88571e9401941d383a600cc30e877b15260f0e01f803b1209074e02284ff085e118c004801100261d04019803f00761d4c0e981290f4a073c10585910ef5074e3a98033007600f409582a103821d3a022c6bf148213fc01984530ee6117c3b280130012004400d80a1013e025c020803f00761d7c3b4803105960b04164874113d21cb4070884305421d3c024877f03a601144a782210ece0ad2022c04502ea05bc041814b0765074e020803f0026002400884cd09a61cec4a7804502ea2ff404183b2808b12ac25e83b280670114009876f09fe0024008801b0066074c3ae846b06ba0f0a214c7830ebe00c4116861d059e180c3bd43c3823e007c08c80f30ebe00c41e184cd171a2e643c1861d0ef6072458c43c3807a338a0e9c03300120044009801b008a1dcc27f84510eca010401e89ce8067004c3b78033022a0024008801b03421d043ad81a5008a1dcc27f803f00761d7c3b4803103a61d7423580e908520a641e1874f08ca172c105820905ee0a2c21587530f0e08dc65b45cb8ebe1da42c7859100021dec0e88cc6885301143b982970852119601f85790ef6262435a442985a2004c02280090022006c232842b085111963a782a5133510ae215803f0076004c00480110cce1e0c51a82c90ef6242c396442b860a196c13b828b0bc233643a94429813e00f43798ce283a701143b98041007a1134022877309fe11443b280130ede00cc08a80f30012004400d81a10e821d6c0ce81a5007e00ec0e9829907861d3c214820904ee0a2c3a983f50b0608dc3094429853206bc3af87690062158c214877b03a2331c34386fd06a6262a214c563008200fc3af876917ce0004663802313a10f0e3af8769038e25320e9c4ff008a1dcc009875b00120044050809f012e074c16e82d30e7627a430f84ed0f060b243968a5904420ecc25e8083085605d20e9c2d10142027c04b87c50f0e1a8416b82b713d100ce00480110026006c3b781a10e8206740d280450ee613fc050809f012e01043af8769006200f414d829d05a2096434e8697012a1b6c35e86c300661d94235899308ca011c0d78d170f8a1e1c4ad89e9089a133437986a109ee10a415c83b108da05c41148071045a0b3c0e98bd90bde23bc1f784910636172c1e147c58ed200c432387fe88cb004c08d876e8067004c004801100361dbc0d2819d04b201143b984ff06ba11443ae876900621a5c345811b00662dd2022c0130012004400d876f09fe10bc23487c508ca03e4022843b0fc604740d284d501f2273440c829c8fc7004c3b787e313991bee1a886fb03c51f8e00980090022006c3b780f909fe10bc2348465008a10ec26a88b906ba1f8c3bf88310e9e2fec4e14831808200fc2c7855c8fc7004c004801100361dbc07c84ff085e11a423280450876135445c856d19ee007c14e835d0ed209642a488d101660272022c0130012004400d87c50e7603e44e6829d05a2011426684d5086220645fd81a50e9e047405980b50fc60004418862119e120c64db8b5c8fc713fc020803f0fc62f9c2f0877b104f15e430848198ed2096401887ff8d3a1b9417083098c3e0b043c14045939a03e414e82590826004c0048011003610fc02281df0d8a2be4184801f02351b160d28c94808b09641ae80130012004400d83510dfa1b1464786f70dfa09643af876900622fec0eb86850d0e011444147e3807e2eea3e2c35d01f2134c4e68bb508760b7416f8617053a2cd42a485e10efe28f45de8bfb0b1e1d3a27fc4ff12521dca379c6a109ee11dc0b744ff812e028404f87c51202004c379876f01f213fc00480110036273414e82590fc6187c3c182c10ffe061c0ce85068fff1da4018897f034a04623f1c9cd01f20a7412c875f0062134c16f85050876185c2088b350bca274a3e2c9b109ff004c379876f0012004400d89290ee6028404f80970ed200c407c8b0b0f8a046c08c8901016213fc21d829b08260a7412c86850ebe00c43108b310ef51f1633e80f913511df607b8a9a8de7004c00480110036)) (q (ReplayFast.packedGroup 6 0x227c431815b18211dce2b1888b0f421dd442488750bd21dbc3b9877b82b61d6a3b9c5e90ac61dd442488750c1a182c05d861d113e14840e888b7198e0b7c45f476f846e34ca3b5c27705160bf43fd820b039e08dc2b1889f0c1a17a40f84765914620b447d836f0bd22c3c40a87730ede20b415087650ed51dce2f48b0f102a07540b28a3905311dbe14587fb039e1d6a3b5c82d054208123b4c2d111911d7e33c875a86df20b4150836f03aa307c14c881505a20bfc15b891f0d62050c3fd82c70f810dbe3af861d113e20b4150888b0002218c18f836f102a336c14582a1040a1d9603285fd05fd0dbe55a81cf11e6256c3fd8cef05160814021836f06e610dc1fc81108ebf15e43adc61d113d1d4e10c80a88e9f03e44ad41b7844606da3a5c291142d0be617e82f9056a03244224389802a08741328b5e801300241c44747801234a23a0c00911b51cce0048cc48e13002461b470180122ac2379c0091a051afe0048c408d7b00245f846b5801230c200ec00900391ac6004886e8d4f002440746a1801220e2343c0090f750c4e0048312875b00241d6466d80122472304c00911750ace00482b2874700241d1406d801201b2301c0090ed51806004866c8bfb002430440a9801202a22fdc34f15d117de00483d300fe050c3dd824a8bab135c56285068b971144221459781f21d2a2cac87b0891164e5d584248a83150466b40019a4600022c7c541150516362a088368b172484000457d97c200021c2c3850001158647480008abf2cdc000455d92ee00022adc94f00011566384800086b70d6c000444b889600022abc5410af915564a9800084df09bc00045538abe0002296cbe7000114ae5cf80008a1b150450d44ff97120002243c9d50001118e358800088572a2c00042018402000207ac0f5000110a64618000879b246c00043c3930a00021d9c98900010ebe491800083d307a400043878aaa00020f3c1e700010d561aa8000870717ec00043598bee0002154c553000107c62c6800083df163c00041b18b1600020b2c5410e0102862a085fc813f15040f840978ac20002020c55b000100fe2ac8000807b1574000403b8aae0002019c541116500c62a08592802715041ac40118a82165a007c2e70cb50026007803309f6025c01f803b0ebe1da40188013001200443ad803d0e820b2c16387830e5a19ac30e8c9b0ef602140e881c9037e20243a783b307860a2c104846d0ede05942b185b50c3e1d746078b490eca0c94299858f00022e3c0e187870c7e107a01ec75b001e00cc050809f012e010401f80130012004401e89010c3e1e0c164872d03621dbc0f782d103a619a43c382dd0c420ad43bd82210b7e15e42ff856103920ebc00041d3860a0c0c14582a483631174399403d806600f408484b90f0500f60ac803309f600f43b4875f07061e1c5fc82a903a61064008800901d200c41c382d105360a6432881af099a2af428c845708c21dcc3b2840b11fe03f419081b0870f056401984fb007a1da43af83830f0e2fe415481d30832004400480e90eb600c4182830304ee04a4150851f0e9e0fb40e481b9038e1dec30e87830612161458288c50c2618ec4ee43838552074c01e84190022002407480330eb6056400782a70ebe1da40188013128a0b9c3b98303081626c447f812905422b6423f80230a321d3c26681c10372257c39680fd08520c2446242a983a600f420c8011001203a4019875b02b2003c15380130b363384154873b128a0b9c3b98305060609dc09482a10a32147c3a784cd09c60fb40e0895f07661cb407e83ff085228742dc8612855300cc2cd8ce103a610640088009007a03a43ad815909f61d7c3b48bf90bca193c32682d1099a298c18141d3807a1064008800901d21d6c01980130cd619a43c18787059218943968b0507861d3c2c281c90372071c18481d3081e1fbc30d82a90ebe1da401889ad073e1c6c29689fd130e076c1968d1516050aa60508041007e166c29385ff0a55074e0e381b90c4a1d7c3b4803117fe1c0c4d685e50b72193c305860d01762c0a01ec0330eb6003c3af87690062004c0048011007a074c33586690f061e1c08482c90c4a05bc0ba872d160a04d40a5808313be0ecc2cd82210552090c145874f17fe26b4184c4870cf5074e01e811300661d6c00782a709f6025c3af80310026002400881d302120b240b781750e5a04d40a5808313be0ecc11082a904860a2c3a782a516fe2ffc18180f901ee1c7c1738ad10ecd0aa62cd875f0ed200c42da85d112e21dec24b84871a69074e0ac809700121e0c25c864502de05d41eb8135010e277c214403d80661d6c04b8009007a1d4c16487830cd612e43828274807b00cc526875b007600f43a3812b054228743a781d30ee61d94154800f0ebe1da401881c90ef60c2433586690a261e0c3c3816f02ea30f4312814b01062c141d9859b044217442d985e10c9e193466984d90dd634241fc8610861300cc526875b0e8e074c01d803d02560a843a7830903921dec20c8009079a003c04f8097008200fc182861d0f0604240b781750296020c022823f0766146c29f8cf309f10c2600782d105ce261c3c3877f085618743c18625145a1802007c0130012004447e875b001e0afc3a0400f8612004c004801111fa00cc160800f0cd61e0a007c0130012) (q (ReplayFast.packedGroup 6 0xac55b47c180562bd23ddc02b16211ee601588d2835700ac0d5470780561c1a3dac02b16051e9601588ee873f00ac1cf4677805619da341c02b0d051c6e015871a8f4300ac4f247998056235234ec02b0d391e1e01589c0812b00ac04a469780561a5a3c1c02b13591a1601586848eff00ac4c8477180561ed23b3c02b150d15ee01588e687c700ac48843e1805623421efc5830fa90f7633583e087370fd41b58373009e04421ccc66b0c890e561fa85e916f608cc308437d983e0a74527878e84f301e42fe416382c620ca0f2c5eb04f21842049c4df012300ac38f871d0dee1c6c1a78cc0811b100c00d402b86fa00ac2bd885c805700ac0f2839b011a024c048839507320f7c3b8835507ba21b401588810f0e1154273844287bf0f741ef886c83cb079444243dd805622041f183dd0c4221e42df87828b970d542e543e1896a19121efc3e107be2d92015c02b0fae18740e488788c572aa4698436983420da216dc62b05b50d9e129836682fb05f449b47258c061d9a2c3c5871a29041622c81048ce70a9c51344fb89622462235c4fb08d5131627d84c4898713ec261446989f611a2338c4fb0ce1147627d8672881313ec204440589f6101227bc4fb09ed13d627d84f4898f13ec263401b8a3a006a28bc5170035146e28d801a8a33146400d451f8a3e006a270c4e10035129e253801a894b129400d44a38946006a227c44f0035115e22b801a88ab115400d446188c2006a28ac51500351006200801a8807100c00d44e989d2006a287c50f003513ae275801a89cb139400d44e389c6006a273c4e7003512be257801a896f12dc00d44b5896a006a1ffc3ff003512ce259801a897312e400d45138a26006a22ec45d003512c6258801a8ccb199400d46698cd2006a335c66b0035116e22d801a8abf0f4c5a5402b8c3a209443c83e307ba157c406877f0f3200ac13b8826805700ac00d887906fa0f841f183dd0af21414572860b08fe06842da85c30f721fcc49a8733181609bc03c872502ea03540b8477f87c60f742bc8ae70c1609dc2e18a490fe62b7c69c8c8a8abf00ac00d887907c20f8c1ee8579161e14143058adf175500ae412857b10ba0f841ef802b08aa116c4388b6510d900ae2bd885d10f2157c3bf87a10f7219ac1be81ef058e0afc3f9880d0516074c2fe8069080603241c988f7096200aa3d0c66b07c60f7425c86450b6a1e0e2bc860a8eff19ac2bd885d00d60a8447c800901de256c406477586aa00f22afc57b10ba187c436888506fa0f842af8cd08af715ec43688250efe006c1f08cd10eea22040f282c1110a251440647758af621b41ee83df0b060dac18f861d10f115ee2bd85b50f4115ee41285830efe006c55487750b7e2204258857a8eff1dfc43687830ee91e862c18aa88f071dfc43683e307ba15fc30585bf0f051dfe1ef83dd0efe31e443c4787891a2b723c1c61f1101152e07c843e86fb1e0c436837d0036152c29088790eff2b74246877e8f07152c29087758c4221e21bec8250ada0f7c1f185510eea22142a5852110f2076c1be87f305921dfe30e888086fb1f5c43c828b0c3a2204160837d10191dd62a58615157d152e2b683df07c6152a3b9cae5173a12445c3475b87de1244285458b85ae162a1fbc3f719d11bae57c8bc480bb193c32682dd0dd5006e3b9875b00ba0b2c16087c1102a099465e87750cde006a3bac75b00ba0b0440a82cb0f8220b43b98ce504421dd452c88a48eeb017423f87751786227a3bac6210ee50ace15982408ee7222c416805d0ee620543ad87750f821dee084874300d91dd6165805c850b0a3414280a88ee70b0402e401b8036051c65f476b8442174412447658bc2025a3afc1e700011d6e3fd82c900b91d0e15986870472050c0b8410586aa0412380c451075d0176451861f00b919fe03281308b9f0b742f689f905310dbe08f811b033e24421b6cc1f12b6078c0798ad480bb20b402e836d0fbd08062fe82b680bb0dbc100888b1146173c3a182d105d6180c17482e7102a02ac3588775109221d415e82bf0c3a1fec3e0889f0af201740e8831f198e218c38081ef00d20e122e7c8a50eea212443a875f0eb6107c30c896f13ba15e40e7815b037e19fc2e7475f8eea212443a847f0c8a187444f8579039e07440df805d0ff60c9429985d30bb218fc23689c68e870e1c44a8b770cb90e1e32e84f30d620c121b7c20111461e841b687df1492002440a8291054218044528bcb06dd0db61b688a28403228c100836d83921d6a100c7df0eca1e8444588a311f60e1c021811b023e03dc07c80f30e860db416b82dd052e1d7c3a1877510ea08043268ad10e421a745f5819f046e1daa100c8a30eea212443a85e10bca08043b5861d02be173c44f4201839e08dc44f877303e2080401d476b91461dd442482cf0c3a1b64598889e86db049c3278651053217b456881af06d91d0e42488750c2e2b5c5fc43878fbe1d9445188fb0ed6075414c8c1f05a220541c3816505690e1e3b287a11116075414e80f9112a03cc0778299114620b447d8775109221d41c387430ef61dca3a1c775109221d443182010c3a227c2bc81d100ba073c3a183170ff602ac1c68bd108120f2c4cf4773914630443ad438783de0e1c23584488ed7222c3ef882d11f61dd442488750ed608243b981f103de) (ReplayFast.packedGroup 6 0xc0c15087e50392188445441a3914a203428340ed808e260c04a800305ba0b7c26981a3106622444af8297116603b4205835f09a62d9464382d10c8e122c24083510f4a161c53e87e505420c0a1afc62d16562cd21a8c35f06a22cd437a862d0e350d7e324861b117619c20d1c0470226260c04a8c8700060b5c2698bd905960d8c0d183790f7a2044452847f06bd0d8e16584d317b2011c4c18095190e000c16b836308fe12343de881106bf0d7c16487f686bf0994431404793060254643800305be134c37f8bd90596011c1af879d01f21b14250843b06c610442488b8086bf1bfc04a84d307de0d7c0d140478dfe0b2c2698bd913060254643800305ba0b7c2178047087e10d41ae836308d211fc216831709a6160c1fa87290d8510d637f82cb087e1e2400182d70f1e1e442698bd913060254643837901561d04164878c86f30b7416f84d3086a20344fd8379170110fe26986ff17b2178400180f909420a7421f834d10dd011e37f82cb09a62f644c18095190e000c16b82c90e6603e402381af05391cce3c787891a0a32d2023c4d30876104c36284a102361ed402387028dff025426987a701f20a7421d843f03aa185c1a58b350bc2152404b4295852a1ec2338c5a506a2150e37b87828943134c07c86c5087e10d616e82df147a22ec2a1854908690d7e5b28a4506be14121f7c67d091a1e9a1b1c00305ba0b7c26988e10a0e2294282859d101a0fbc07c8cb90f49068e312800305ba0b7c269840b091a305c62d8b65114a28f2076c8a50816107437f8cf8812b0d8c04a88b300060b7416f82d705a2134c217864701da02ac45188a507f611fc30885090c2617840d185b50ce21284407878f0f120ad4399826906b5128600184d306c60b7c16e88b3012a03b445283fb1146184c1e086110c92315c250861f0fb61874205895f09021f840e888a78c3603f429246718ce21912407c2a1101e0bfc48f861d11161eb42e187c2901f247c3f485c315f91e6e0f383ac887318743d14363812a22cc00182dd05be134c2178c1518ae229c59a86170c5e18b421c8363114a160c1a886f50e360de41e08bea86c728f440783630f35229e26988b30ac6000c32485790c3a187c215840b11192296457850689431614250471983aa0a5c5ab8040894310bc60a8095116618dc00182dd05be134c07688a505020fec14b86110a0a184c4af843b0b3a0f0420886830e321282076c4d318ae10bc60a86c3147a33e44fd80ed0bca2e044e9879b86f21414249880c8d87134c62b842f182a1e6c45344a18a0a14240d184a0812b22cc00182dd05be134c21780f9182a315c21d843f0d8a0a7430b8411069628f40ea8b350bc201042b1809500a222b204ac4d301f2000c14e88b305ba0b7c62b86c5012a1b0c6474435886a0a7245dc4d30c3222ec21c4435886a31b245dc6150a8a2cd2459c00309a630fc2b6829718d51bc630f87da811301ac22f813280072734269842f053e305414d89310ca603fc07e86170c5e18b42f082990872075412d834b0a9201044e985630a0a022434b809519f2203c34586c3077a0dcc37880530006078a044c4d3126218bc14f842f182a194c316829b01fe0a6412d8617087215244e985050a1207542f0834b0082158c07e898101122e640d18373077a1a0c3c1871909420c840d788cc915f02e428240898112134c2178c151262228c30b862f0c5a10e44e983510a0a1bd438d83c10c2522b61fa897917020ef41b948a7901a2db2452c4d318ce228e2698c6086df04641b7811a914318944f9864f053617940c2868312c1223e34187208e7702c43eb46058c6e0b041658605103a009c3e445fb8c42224a2fbc0f901ee1a141f186f70bf515ae100814d015109e6150891682d717f4182402784ca009c1d383b104422b2c39d807f0565009e0b5874304f2009c5f784a9829605c403c8200804f09940418171028e050c39d84a9004e092c10c83c9019202a213cc56b02d717dc45083d317de11dc0b58c2304f205b20b5c5f702d6223a450c5f711b217f445082b90472223a2fbc14b17de09940a385f70e752286132824b00fe249439d489f8f8a184c64b860c9133012c68948958c3e22c2447c171112a2fbc25e84c1111d225660684ab111f22c4084889284671844119860a84c7098c04f488b8d620a440a18200878b16fc5b783e4871f0e441e2838e910b075401f48818c621b2c4668b0d0d5e11cc15f813a90fb171c306487b8bfa0ad243cc4a5096a144243ac0ab103121c628c83c7003521be0ea834b012d21b6273865c90cf01a41044863988e09940b78175028e312242ec47b09ed1be637c872086570cac42bc9fd0f05214610f85d3048513561a683f516e610f421f80470826135446686849093178401d436f81621ee2015c02b06dd1e6e015879a84c300ac130436980560da231fc02b0c7d210e01589d6809300ac024483b80562ce241cc02b176520de0158aae906300ac684482d805631720bec02b02f9127e015849e85b700ac16d48258056231240cc02b198d1bc601586f0902b00ac5fc43b980560ee2407c02b16c114960158524901b00ac49b40af805602ba0e1c02b0385056e015815a8fff00ac45f469b80561a6a3fdc02b17091fce0158a748fc700ac5b147df8056233a3ebc02b12fd1f4e0158b4c8f8b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7243fe81350d8910f630189ba886331ac266813e8803063c42e43e981de0f141e6c7cb0797072464243c5854201ac09884590ff2000c401866716a2180219ec19d034a15fc297875110fe07cc2df83f509960be630582550ffd080e292869a836f345c360868480f7187c40083670f1a18843fe85bf0afe1d441f4807b0ff203e44e6829d05a209640db88030cd20c1413b8a64836f03e416582df06dd01ee30f880105961eb41f483670c421ff42df82c10fd215fc22783cd13460cf42008669100618941e28517099a13a44f98aa50c9a0b442f081c90f961ac417f81b702de05c415c80dd00f6211439641b7828e1cb42be8203036e02a403d82f8878b0f2c28783c502e1100628c851f099a0fb420086130e4a291a1f8c25b0afe258c52e837306d601342a4811087cb307c12d895b01e6074458d81c9035e22042f7836c879b113c2708cc3088d0f1634c844686cf18841b3439f844e29621b3c5830c3e20041b3835d079a0d5c3fc87ed0ea21ff42df843d073e1174216831707ca2c7430a83c50bc2182c1f683f107f2017440185170caa147a1e2c45d0076025c4a58598873f1d441e687f90b06187c4008367087a16fc08987ed00060fd426586290c16095421885bf0b060f143738b1d09220e7a218c5bf0b060fd430587ed099609543148003063610c429185f5073f0e7c39e443186360c8c2df858307ea182c26582550ea21d042188b6d0a0a31843fd815f01fe2032218c7ed0ea210c441d80b70a1618e631c861a90772844313861a8ff70fd43a88b6d0a0a31840af817d05351d061fa860b04aa0dc45a981f900a61a2c34b80ff18b110f629089c9069a0f940ef8cc1062e0c8c216883b08ba10f44fd80fd0ff51c2e424860a8dcf14e458e85210be91b4626686d0879b1884229835d0c3e20041b3842d068e0b2c0ba87ac86cf038432f41358dce27ac3f581350c6e2f4c16587e90f5a0d9c1e688030cd20b9c182892510da1ac4086849789d625221e6c3670f1a1b9c4b88639092e0c24165813503e61fb43a885a515f20b741b7836101de1fe41e686cd18ee07d65a981f5023d1b3630687410c150f362c1856d0af21fc43fe8455079916964e688a086cf1b9c4b88639092e0c243f5863717a61fa409a82a1003a19a4401836712d60a841b381f30fda1d443fe820b0fe21b34385829b05a20b7c2d2470b835e1fb43a88297114223fc07e893a8d9b0a6414e82d10306169617f82770c2618341fc8c768417164403584d314d6082a1b3c5830ada1fc4126c00114d6134a0fac0b715c504d63e58a690dce1f2c4b8848d092e0c2431b852f058218e41f481350372071c3f687510f0619dc431882513fa1c2c0ed89870fde0a741b38183065a161c36641358fd216143f68751026a18342f085e510060b9c334865a826b093414081f505320a741688183056e1a1409a85a517fd21be26685168ee31a8c14081f50f0e347407f829c8b4b093420781eb01a2169407e80fb0c1a07d441c82990e421b9445182e08dcf1fb43a885b90b8a1b9c3e5830910de1e0a373c5c50b7216fc37387ed0ea207cc45683090f061a9431d89b1084a27740118d1d03be1dc2373c5b9061222bc3e586e70c4a1fb42e286830e421c6c3a885bf115a2f3c55282dd05be1ed445d8b2d09b922ee0898047176203e4585836e91671ed40d546e78dce22be3f685c50f061d4443746e78f9616fc456856d0fda17141cf86e70ea20b0431d89dd083e109430c8023116e1dc40ef8d0f053922b63fe85b503e218ec51b48a38c9a193c16f84dc90df18ec63e486383722ffc38781ea901f15e43fe4757877e0eec1b947438c1a182c129874181761ffa394c61f0fed1bfe0f7843a8d8b18744004671875e19c422145718ae22562361c317145d19c60c984f6882f2f5c4fd854f01fa15ea067c0cf01f2105a324cc610ffd062e0c5847c8a0f138c252851a89f713e428b44d380d6118409844a188ee13d2234c3bf07760daa040c0df010110fe20180a88877079c3ba44358eea29ac225441181de0a72071c0e300c204b21f7c2c10f4d09e600182790f1203e414d82df0e920de616e836e814f029c3d0436181f2102c2108a13023604640118b7f06c202c41f0436388c2245213cc3630f560de43e387b115220b243d6828b123e0b4413c85fc86f30d8c3d5800306f21ef427d845d0f6219ac28c8009099a23cc3d743798c6e0d8c3d5800308161ec433580090f5e23cc58785e515e50d8e3d9800306c60de41f788150c9d0fbe1f787c706c6000c16882d70f621ebc335830504ee19ac2c2860d0b6a19141ee84a50c3a25cc15a87c30442170c3d643ef86f2102c1b187490f66000c31282c90c3619343d684cd021201b413b8b050b0a184430683ed0b3e145c02e846107f21eda1bcc7bd0c4220f21b1c5e9107a1ec431087bd0bc218743e382c90f5a1894205806d0d0e30f40bb8363036200fc21581d50c960a621b1c7490f6610bc1ab87b7012e075414e858706bf03f41a8cbff0d09000e2698095008e044c1a882cb00060b7c16e8983034611fc1af8ba70f610d7e269800305be0b744c1804702260d4416581a3012a321c241863b059211fc16b82d10c8e0d7c3238a7d060a09dc3e085850eae1eac3a187ca86bf0a8453e830286a30254001883301da011c168864714fa) (ReplayFast.packedGroup 6 0x48212bc65d05a2180c14c829b055e02ac12b83e282f306fc0e8813510021fac3f6875108fe19142da8b490a66106c30d80cd0c5a18cc40189130fd1033641287a113be1acc15680cd02f204f2127c135100218743fe81c902b21fb43a884cd071e0ed45f285b50af21df40e881bf15422d24299824f0836186c1e588250f42277c35982ad02790f2e3e587eb0c5a18cc40187e905ce1112127c579169214cc55081bf03a220b44ee896f114a2bb444f8843049e16aa1c7c135100218743fe81590fda1d441c7847f095a268c2cd882c878b31fc412438f826a20043f687510c8a0e3c276847b1006048416882d7056e1fa21c7c5b5026a1fb43a889a30b3615e4416848b09021fcc0e881bf0dbe2d2441282cf0a66277c15681ea801710ec3fb800b010f04d4400400b88761fdc1c78c85010e191423f84250a6e002a043c5b5001710ec3fb838f010e1eb41e2878d190a002c29085670a720ca419287eb0fda1d440df83cb1366107c29184890c7e200a1e5c35d0fda1d440e1400b87961f2c21d80870f5a0f14642852f0fd60d540f782bf0fd20ebc2ca86990016080403488dc878b021c3d6838f0fd6187415f87e9001221fa1c3c61d070d021e1c7861d010e12b41c3ccfb0c89021e043878d070e23241e24387871e1fac30e87fd03921f2c16883870972146418284e90d610e1e21d87f70c3a1ff40ac86370fda1d441c3880305ae0b7c16786d90daa1aac550813d13be2cc21c3c2d1071e1fac30e87fd03920e1c3e543c5810e1e341c787eb078a148c25c851f100619141ff840313461bcc1d78bcb0fd10f161c787eb0c3a1ff421d87f703921f2c0ac86370fda1d44090880303a20ebc40c80ab0c061c24144830482430a6c0e88c7f154203cc0df8b31104a1b6431682cf0ca20f9432740878fd6021c1e682a1078a134a043c7eb071e03bc083850f054204843e5870513460a6c168855b0c8a12e467b83550aba021a2adc2d10b5a196c40182d718021fa2287c7eb060e21cc358850f026510ee30f84310fd600945e987e9071e10ec18182a5088b222c182443b8fd62f4c3f4880105a20b9c505880288631eb430f82cb10010e3e3f5838f1006199c400865f0ab61fac1c788030cce200409a87f70fda1d44012878d05821fa41738925056e1654310869906960d543fe84470ada148451285bf099a22dc314877d0c9209d21c7c38f0889102617182b6872316142f48430871f0e3c3f48bcb071e1fa4318869b0b150e3e34d86470ab618041c7835510a619c21c7c55b071e0d542ca438f88760d543f5810500d60a84396838f07222f8c20446018c02169e2b685a68c03191c2ad8a7d03e610bc1ae87ed0ea20b7c16e8c850ada17a43008b708d37156c217835d0fda1d442b1844503e616440f787fd0bd2148445b85a716e20b7c300c34f0d9a1bdc2db85c1106e2cf43178aa48b4f17a434f829b138a194a222c7cb088a261c1aa8a5b053511163e586470ab60b4416b87e90b4e0adc2008601088a0d2c2b8460181de33da2d3c55b06aa0adc20084428ab710bc3f587510cd619a440088030c4a156c2b185a706aa07bc0d887cb0ffa16fc47086010bc21a6c47989f30fd20b4404b86c583da0ad234dc35514751806326864f0c1a061c23788390e42228a2d3c5630bd2169c218c1db0861169e2f485630ea21f2c2c887fd0b7e2f3c16f82dd0d99156e2ad87eb0cd6200433488030b4e0d2c5b887fd0c4204d43fb45a78ab6110c3f58669100619ac4008625154d156e3f5866b0cd2200c4008625090e239421a452388aa139c436808d0c0512fe5c0862b09fa182a033c19d05be019a234c52f18de241a21fc1a1135d109e23d83db831e13d21cfc5190a3e13ac21f43678c3a203a198c703116509d62b688f08247169c59540e3942233e2061c9dd1339015602a8ca080cf03dc65384d70311016e22e844f0f1a27343fc402581c2038c06182a10f96009423f805a804b030c15087cb01c60384012805b86ce10b43f88337152d009606182a10f96038c070811302b212fc25984ab097a20044d18025025a03bc02d87f9020e019a043c4f70885019e077805b0ff20a6c14e81d503b2076c03384430ab613da033c2d10b361fb43a8834b06aa11043f8858913c6019c40188e105be11a450381a280cf0d64331405b8006200c14d829d05a207540ed855b06b20d2c6864025897a12ac4d184bf100212cc0618123004a019c3f88357010d009625e84ab134612fc40080e104ea016c16087e9182605b4012872c84eb12fc40089511461016e0618123097a12ac4d184bf100212cc0718a31025e016c223872d073e1002097c143180e02a2061c0c301c2038c1b3842d0fe20ce41988c2104e9030e1ed861f01c2038c097810701de04cc25984ab097a268c14d829d10e60b440ea82ff0d62030c3e58a7d0526076c1c18c350ab50f6e07080e3025e03bc09980d705360b440b7816d05fe12f405f852281c7117c3f8842706cd021e15082c10fd21fe43e587ed0ea2000c024880305ce156c1ac81ed0cc6272c27a406781c2117c1ed80e3125e019c0438175097e12ac40089a305821fa46328c0717811526464812a8a47009404343e985a2143c15080e10fee04d44008a490cd60a6c14c83e903aa1fc4102858307ea010c1b9861d18dd143e07087f70f96)) (q (ReplayFast.packedGroup 6 0x133409f845308b2223443280af16aa161c60d880d18f510c621c857703b615d414e8a7f006a10c22bbc1db0d1110c62ba843903b622642188c39053a15dc07b827b06a110c62ba81db113230e453f84650aa20a7429480390c920d3c07b827b086119262bb8aef168910e632484390d3618843ce469b8f4e0b2c164878905821e44005877b0f1d10e62a384388ce320c457746498a8e1e8a1edc96507b6198a31fc35509fd04be29085e916e222dc1c3834f025e1bf437b86d3106e182c30683fb0505180616b8b2906aa307c32781d50ec9148e140880c8a0f0fd434e8a070f4a1ae45b68ba5034d016e02d866b0f21016e3c9861f0c3a1e743d187910a0e1ea4291805b0f3e18042058815163e23fa300c79d081607443a28793136223fc56c848902ba06fc299861b0c5a20942fcc0fd01a1148e25c85f90f120b1c00582bf117a1e3c1458c8c80b7016c3cb84550c3a141c3d487910a461e2428c851f0c8a13342708c69080623cc31f85dd0de61e3a291c05b0f2e1154163800b0c8a17642e98c3309c2146202dc61d0f46187c3ce831f00b5141e3c8861d0f4615e430f879d0c92196432e82d1053603bc283879f0a4611343cb834b00260c7c1b5835907da17e428d45078f2218743d186490cba073c00582eb0c06187c2178601094a141c28c865f8806119a324c61d0f46138c27584e70f3e073c00586018f22187c3ce86870c7e1e244d8847f057e19143c78c8d0c0118fe25c8bc90c8a18062ec8c32872701a410780c7072517e625284b5186516ae16981dd0531095630982550c15164e2c880f08b170994259866f0e7e03745ee455d86e22e6c1b5418989ae0b7c5908ca71a5a062229ac4a70a6912a625384a88ab7118428c43a387460eb426145358a6a12d466a45358dde12e44b9450f8b06132a27ac483183218a221dc491160100861fa871b0f4a1bd41a9895d06e202cc01080b10876249c19744d58612223c56844d1889e30721d4c3a90e0111a616f87df053911161a68bdb0d1203e40ef81e109a910ee2df84ca88631bdc34243f185420fc220ec521063e0c940e143238ce60c8c3e143f186060c1c17586b086470c8c3e483f10f12199c3d98749039e0744005828b0c3e1ef403a87b7060a0b4430182990156075440c81ef10cd0ffe30f87bc87e3199c1f4c2a1039e0f96005828b060d0c8e19182790f7e0b5c3d9874914f62c3c2f0829903aa154c3db833d00ea1ef2191c2d704f218c40f983231796256c14c88f315722ad458781cf09a2179448782af03662434627432384f21efc16b86310f661d24093806712b60a644798b0f01e607542f085e50aa61edc1f8831f06460c6c42543cd857e3152197c30b10ae0cba05cc04d06e202e408e43cb919a03fc342439f889e110a1c7c1230e350de61bc850a870f13445ad437988de14221b3c48108390d8637887e485b3097416c433d889e280a12bc48d12e21b0c49f405396a6014a09ac61f0269093e12d83e2840709fc4b34047808e1e7a09ac00b0c3a073c446412f8bd20d3c37e86f7025e255430680bb07e61e6416f87e2825f16ec2e48b3d16b61e0a076c0ed1111028e318858a804b0fe4309400b804a002c394407b8cd60c12005c00b0fe200943f68751190a01d60ad8c1080b733242da864508fe2692012c801026a1fdc310800b0fe2016c1fa8583100204d43fb80a30fd600943c687510ffa2a5c2df833d0996182c12a877d023e01343ff405b8146002c3f88801026a1fdc2598bd30fd21fac03d8075025e0b44173805b100504be051892519fa1cb202dc62501461fac09a87f7004a1e3402d89cd14661fe203ac4b301ca05bc03a812e814710c43fb87ad00161fc409a88010fd618743fe8c6f0afe11a4210866b0c32164c29c40878e3e068445a843f16da121410184de8017093c40080a300161fe400180870fee1fac3a88bd305961eb4012878d139a03e414e82590efa046439d811a8147093c40082570146200c04387f700161fe43f5875105961eb4012878d139a03e416f83788147021c3fb845b049e200416087e90fd619a4173839f01460b2c3d68025060a0c0c35882a484af093c40080870fee12cc32f4087810e093e00587f90c3e1fdc106800b0ff2187c3fb8367049e000c30e87eb0cd6191c32285b519f6173c12b878d139a0b7c1b0425788c2146428f84f907da06545238612849f002c3fc861f0fee083412b824f0fd6200c333861f0fee002c3fc89570f1a118428f839f07fe0ba42fc89a284af093c3f588030cce12941c3424f8fd6200c333861f0fee002c3fc861d0ffa15e454c87ad12ae1e34127864519f616d43f5866704ae17842d6860d134609dc38283e90609095e32c865b05d613d2127c61f0fee002c5334121899e0e82005c00b08a21fdc09a880108b21e3422a842f0fd61fb43a881210f5a0afc3f481791006199c173819082f30684247836900ce07440df89071542277428587c5119a14d41fd85cf0d09048600584510fee04d440084590f1a11543f581790cce200c09a88010ea21fb40ac8c851542019c0e48121071e15e40ad8c7f05ba0b3c36686db0bca1a0a0bcc159001611443fb8135100211643c684550c3a1ff41278579026a1fac3f6875103a206fc63f8aa102f227744b78b310db20b3c58d88cb071e095c401438f85ae) (ReplayFast.packedGroup 6 0x2a34dc6bd00151a1e5fa800a8cef08b45a14671991a002a324cacb00150996132800a805300a4005433f867e002a303c9ab00151816530800a8c07216c00545f7845a214a2efc821001517763bb800a8bb31fd400545d7923e002a2e9c68700151746506800a80db01b400545cd940a002a092c125001515de521800a8ae32024005454f9206002a03cc079001501de03b800a8437086c005423d847a002a10bc217001508fe11f800a847308e4005423b8476002a143c28700150886110800a843f087c0054547845a177a2a2c5d30015149e2e8800a8a1b08b42ee407f80fe002a10ec21d00150a2e145800a852708b41494229845a08a2124c2490015091e123800a8107020c005407d80fa002a284c5d70015125e2ec800a8487090c005424b8496002a146c28d00150a3e147800a88eb0b4443a85fc82f3000c0bc427388ae1462050c2730141033630b862d08422b6401180cc88cb205438a4437892e1ac2218c2c907fb1afc00543c7803614641e38406843308640054223844621ea1f8c66707e10fae102820700d600c212dc25b0723097414c438f830e33b2120c24100150d96082835500d607bc37f88c10cd90d7e2f48038861b19dc39785cc848b1dbc36641bb8c5a2c1a09fc6051069024e04c8200809300e40ed8575132e261c4c182d105aa04fc186824502260d9415f831103760ff402483910902122c0ed830d130e0b544c1829d183e265c2f1838f01a61e94284835f0b0e024a1c8c2d50622277428583fb0861012609f8245057e15d40ed830d130611d423283eb0a1a012421b845307210fae1f5845f086d1436160886887d703840ed829d01fa261c4cb898305aa044c188830d01de24bc02181fb08be260c16081c917fe22a41f58b9c88eb0b043e34437872210dc232c2c1112110de0ed862111da148420bc2c111510e46160889a871f178c4e941bb857e06ec14a436583b6307c1b282bf0f910d960ed8c1f058222c44c38245022615d4186813f05aa260c14e89970072056418885e3174631ec06982ab0c361484560435f8bc6076c186898705aa260c14e899706be27ec338841686bf178c2a284370c36142431a89d2819f03e405a850b06f21c7c38e8491091a033c1c7424583b6307c12287a9187215d4186898713061192122c98705a200e42f082450f220b041c887a68623203405880b703f509161af857503b604fc4c382d113060a744cb82a7007217840f983110cc213341b2811503f6181c28685050c6e11fc122436583b60c341b24311930e0b4401c85e114e604fc0ed8c3906be15d4186898705a2260c14e8997007211d42868364861b0c34188854e8a1b0a540ed8575022a07ec13b81f314e111d60ed8667103e119644c843197fe1eea1b2c1db113214245b6860715de17da1afc13f130e0b544c181db053a265c01c857506ca1e4440f835e86cb15d409f82c5130e0b544c181db053a265c01c83650f4e21541af436586ca261c16883fd807217841c8c6670cb50d962ba813f130e0b544c181db053a307c4cb80390f5221641afc1a1167606840ed85e3113222d42fb87a507ea0de2122c61f0a6104fe16081db183e04fc458861d15fd07e65d188b0827f076c60f82c1130e0b4401c85e10cb623ec3348832813b19a433084eb0139034e2068b8b0d521e8204ec687060900e621880350072115c0e0800b0a8e0e4409f84e7106a181404e866b1161027622b809d116222a42738519003614341e386ef0ba221b432c86030a82031c122409d8c3a22ac43686a709ce180c17482f70cb2006c06085410b1e091a02ac13101a604ca01cc1f90a8e15d40ed805503f609f413d8281130e29fc2a8829d0072060c1af4055806a10c408981db0aea0ff42a8809d0c220d9402a870d193d0ff62a381f9189600d40fc854704fa09dc4c382d103b615d4182866b0cd222c42b88cf7086e31aa13ec89b0c3a225a0fcc27d03b615d42a88431022600d40fc809d0c1a18442e2836507fa1c3402a409d8502027213ec57503b6151c0fd827704fa002c232889700da28aa232c57503b6154401c81fb04f6261c14e818305021a1453f843981fa2ffa1ddc621112104e6446861f115102d643b8508806b15d401a827d19b100d623285270c2a15d44c381db053a060c01a85510a8e29fc2188113016a03f409c8253050207e43cc83bb0dfa1cd41a783f50c161d5c2e643bb858210ec3b38387106104e65aa8611069e0fec37e869100a902d60e384650a4e14a430c86150aea261c0ed829d030600d42a8854714fe10c40898bff0e061abc35180b51a3a0b0421d82cb086e15ec09c848308e902d605a82530ee10ace2a3882f077622a42ba898705a2076c14e80ef086207cc2bb843901560b04165887f102e1f0c3bd8265188e249439f807f18ca1d4c159457784a6265c0fd8817008620bc0f982cb10fe1f0c3bd8265188e2234096845f16aa219221cc547077622a423285270aea261c0ed829d030600d42a88a7f0862044c3cc869d0dfa1b9416082cb05c220340018387069e1d6c3d243bb8a8e20bc21c85470c6e15d44c381db08ca149c21881130cce070405a82d1148d02d65aa81fb0c1a184405a83bb00aa173438b868c8873151c2ba898708ca149c30a81db053a060c01a8a7f0862044c4558095070e2ca432682dd112e))) (q (q (ReplayFast.packedGroup 6 0x9ce27082728d1b03e444444e589ca238a340c8170e9e225a30ac4570d6917ee22b84e912f517ce25888788b9f11fc43c89b1094a12d450c45c785ce175a144c2a105120bfa16cc61110fa171a01ac189006a0b6432589868a6b056429a43238c4a0c8a2e3c3f510d116a60e087e485b3260c0d18c090be6185416c86528ad307bc2434559985220ca24ac2850481107614a87ce8277137438e86ad0e3604ec2d48b0c8647171c53742db80061f7212bc5e10af907e61c78d2e827f0b640c386cc8037147c5fb801a81c30c5c23f8495085a015e070800a804f21643c283230f52015c2b4852f0ab207e441a88fb0392073c0e887e7051601d44358027079a1abc33885ff03a60b4423a829903de2212043c19904a200ac5a983e0804f0c8c3d485690af207e43c2885902b62d24299807510d6073c41a81c90fce0a2c2ac81d1037e015c005802700f6207416882db139a0a6c30d889d01de107422a83ae80af04fc2bc88ab0bf604fc2bc88ab0ac6095c4ff401f8342047c00f85a301e62fcc3be81bf0d1e2cc438186810e3e021c34680b507f6015a09fc3230f5204fc45885cf10b21e140fc8ac10d1f1df40e8807502b606fc128863307c619ce1f0811a83f304fc0fc4633834a2d4c08f45cf839215a609f85688b871ce434285f514f10c8e09f88b115820c8c0e487e686470c8c2acc13f11610fa619d8558864718744558323106a23ec1f440b188b202c22b4cac11161153e17f82d10bfa12ce0328548864704fc4588ac1106a15e419188930a9e21ac18f81cf13a2010c259454f80d6073c259c2a107ff175c168829903aa153a1edc28b14910c8e09f889483fb12cc00541dd82ae146a06ac7a7139a226a005c1fd107e07f43d8800b0f7a0c8c3d780d50f120a840ee87c705921acc2eb827985a20b9c2fe829b14fa03bc2b441dd80160ffa06ac1fd0f8607443d881fd06461ebc00587bd01aa0b4417381dd0f9209e43df844f146618942e140d581aa173a0eec3db0f6207f419187af03e61f0c2bc800b0f7a1ecc3a482d105ce17f43e480ab04f2019c0dd89f108ea0a6414d87bf01de03cc38087b707ea16942e087a503ba20921edc00b07b61ef22e7c7b103fa0c8c15b87ae88031794010425385be1b3206ac1130d32002c3de825301aa0f6e16485c281ab1ec40fe83230f5e1f0c00587bd05160f6c3e482790f7e113c223844908f623d41a585d901aa2dc425783af085a0d1c1e7824a87b706443d8425383fa1f0c2bc800b0f7a10043e4861f0f8e16fc16482510efa1ec40fe83230f5e296410c87c300161ef430f87c70b7e07cc2bc87b30e921b342f083db0cc613cc47a80a9019602ac421425184b61834128825305311006089869903fa07cc3e1857900161ef43a4864704f2019c20087bf089a111c1a584510f6e0fd40e78bdb0b4a16fc2e1c61f0f8d16962e785938ffe184a2b4c45d054219fa238c21f0c0506460c8842283fb002c31087bc82a31af40fe86a6829b1e64393407d856a0adc10c8151029a02a42ec828500fa092a225c28b0b25108e17386690cba108c528419185ce19a40c840b183de01ac37f81050cd9002e00580b10f8e10c43d8400b88e202c43e385690f92189458287b30f56002c3c483090b0a30f42d281c703722dfc1f182971131002e05887c7059211c42b487c902121ec4005806d04f2174c14787bf09d2041c22b8519089601be17e806e88e302c43e387b30e9211c413087aa88e302c43e385690f92189423887c3001607c412b45698f6215a43d580b108621f1a2b4c7b101621f1c3d9874905920b043d782e704c219a4036865d084713ac2e940b181620724651412182422092193c11112da2032058c7ab0f620c9c21180b088cb0c5c2ac44238f56175c0e78ca28163108c3c482a70c6e1ecc3a4861d0f86073c0e88075059e1b643478b3101e6279c08c80b100ad0c9e21186370f661d2416882e70bfa0a643e480ab052207542b482a10f12093e14d80f7053206bc0dd846513e20334559864f09160c9c127456980161ecc3a483c3175e1f0c0f780750f6d108e3d887af0c3a1f0c0e483230f550ace319884e8017002c3d8400f899e2baa005c00f0f8e0b24005800f07fa1f1a122c64714f9002e005835f0f55002e12287ab19fe15d400787c70e921f2401c81db19ee261c2f0825b03061f5c17086e313fa1a94005811317161d9c0e4858703f62bbc5a9863b0b8a0cb4211400b8f1227bc0054245801e19ca04ac0b70c25003e30e800f0cd6199c3e485e905661f0c00786670f92159c335867903aa1ecc3a487ab012a04bc1ae831f0ad20fd401885c306e60a2c648400f8f8620f43d58323039e1eac3d780090f12003c2b38521116e1ecc3a487090f921c340ad829b05be0912386c7b30e9203dc0ad86cc8e130a2c52887ae801f17842f4800f0f911c162dc85c510491bc644c83e288cf147c28d84e108cd1b9e0c284de8dcb086c05446df843e16ca369cb21158d1b0e194841c813b317c322400b813a002a2c5c77b001512a62c5800a887b12a4005422d845a10f235fc22d19f504d61168134804f009c00546bd90a2002a35cc76b00150e261c4800a850b0a14005426f84de002a0e9c1d3001519be337800a8d671d1c0054191845a0642357c93500151aa6688800a8d4f295400546a3980a) (ReplayFast.packedGroup 6 0x11541d7c411075d09362c188690b0a1f942b68757049a20ca1f4c3e901610936150824c8ecf15b42bc88a90ac6160c43487658eea226c3d383bb184a0d2c01e47578b0621a42c287e50af222a42b685630eae1dd444d80010f4e03e4296834b14260eea000c833054200023abc58310d216143f28579115215b40ea81e70eae01ac41982a108960a74077812b058e1d6e06f80db0f291d5e41987a70ada16143f2858310d215e445485630eae171e3d381e703d2075414e829901de03e4168889b090e0d542e3879513722f542d683c90aaa17fc27686ee8b8f07542aa875b0eca206c60f85c703a51d960a382b68eb70af433b881b028e0ae23abc579115221543c083bb0ea72fcc1b4475191221d443c0811304ee0a2c35881770606022412288690b060b642f0825b058e050c0b7802708fe13340d147519122015c17f82c705151d2603c807f0bfa18143ca814704011d1e35780a88e8332ec353473b8e7615921dbc3b706151cf600188128e770d1c353473986ee19621cfc377073d165622785948e6b00e43f244f785d60ba40544193847a03220c5c19303150aee38084f70b9508a61d8814b0bee0aec1148aab02dd1cbe25686448e5b1304322472986361e92393c631055e2b0c3284725889e0ddc223442385ce20bc2bc881f05de0bb405480ab05a2108c41985bf05920a14036882905360a6412880ef0e4a1e440e881af07c51c96032845d18e604b2211c61d013b23ec1738423105e073c04e442385de0bb405484a9094a0ec432286bf014211f413784228e2f0aec23d851b0182125238ac2ef0152187c41982c905961c3603c81708e1313340778554847305c411c82b882a708841d88687056a06340a946cf81ba03943b046c783c21ee22b2c05703fa10b2141c5bf087618a416085650592182c1fd85650c1a14841288bbf0506077c36786c716261c6a371c21d0712052c15d46c582860ae2224c44909ef064c27b46bd828e1d82323c4c10c8d1ad62f086568267051c343406180c2037c099466986b2196404b837706ad199e1f1829b15f20dba331c069080601e406444e58cc60adc15d826b09ca177404184b702e11396253847d09ca30ec25446638286051c0a5828507121d84031807f0d4602a420180c88cc3020c12540a18cb2028432e4647895a276a263c0df01b61d820cbc143032d131602286a682b3056426240eb82b203aa0b6c159098d02160ac808482a705640a9415582b20552073c15901cd002e0b6800a82e305c4005417382e6002a25cc4b9001512de25b800a894f129c005407980f2002a03fc07f0015037e06f800a81cb039400540db81b6002a06ec0dd0015020e041800a897b12f400544c18982002a0a5c14b001505a60b4800a828b051400541438286002a0a0c141001505260a4800a828f051c00542f58c8e0bd227bc64709ed17fe32385fe89f3191c27c40278cc6009a32cc659004d197632e80268cb7196c01346578cc2009a275c4eb004d1956334802686b30d6401344f189e2009a176c2ed004d0bbe177802685d70bac01342e985d2009a276c4ed004d13ce279802687070e0c01342e785ce009a2e7c657004d171e32a80268b27199c0134327864e1ee226acacf09a9070e30c81c286df2a541b744fb89f6147a1f3c2dd19050cae5d383e6861f160c4e8430b86160caa069c30f01a50d9e20683668a5718943274471876211c2046c461011900be03b802e8447026c111404581820112294c4b10b9d141e11082b889cf1784271ca73004d12a62718026887b199c5e580268247048c3d243ff8a52153204cc099050a0ffa211c2b10d4201dc24a43ff80ee092a1f8c277049506060c0890e86f708842d9437789ce009a1b2c45f06c9099611780330ebd08ee11d88a905920b0416583fd102e002c446843d095108ee150866b00120c1c116c817057a0a2a0c8c191004e0fc445482c90582171c40b419183de158c03582a10bd21dbc1ff417587e2009a040c8170f460fd41ae822f0ef221340ba87e101021414285817f03220b441738027000606ec61e835f0a0e044418c8c7083230fd4285850502fe1f843bc819118ea1a120c8cc3d04f6285401340818f46205c0ba87e10ef22134245848f091a002c4548265032215dc4928c030e7e0204617419185a20b9c01381bb03f230f4283417587ea0d741178779109a07cc0ba84810916123445485d707e20b4401381bb03f20c342d241758516292415081f30ef22134282850b02fe0bfc16882e7004e29f455081bb0c6e1694570830c829f02ac2fe85d6821b11b43d183f50ef2213416b895b156a2ae44798a03037603bc2668453089a22341a58c7106e20c64283830d16a501ee3198592803720bc35a88a903e619ac00d82e70a56064403d8423045a043425c8303017e031c28f812902e9006e35a88a90cd607cc0e086af003608040b5887b0152088411d814f07ba30ba00dc66b01320a3c182867105a217fc14c81d5007e025c2cc835506ee0dec00d46b5858220bc40b81c10ccb0b2c2c544fb8cca13ea2c5c58b00151ab6601800a8d4f05d4005416f82de002a0f6c1ed0b6519be001889a8c9318fc3ba82d10d8912b6256800a8a6b14d400544ab8956002a21bc2cb05820b24005880b087a099433786490e5504364368305124a0c0c08684370549)) (q (ReplayFast.packedGroup 6 0x19ac31b859300061e8c09c8897054e0e2416786d90dee01c43f082a10bae053c16885fd01020a6c032886501de11640984071854e01c400d866b0c6e164c00187a30272225c2c2835f06a601ec4328459020a1cfc06f807f00c21a9c00582fd098215ea03dc9e3010101c600d866b0c6e164c00188970c82151424b8c2f0066205c4ad88f301de133421e855510ca08bc086403382961c340b885fd047a0ae200dc4bb045a1e8c0198193109a1de40bc80330326000c44b822d0f46019c00d8071154201ec11885b5109a1de413a831d06aa07bc01e803b03d216b42ff407b832600cc11687a300ce006c0f980710b6a151424b807b185e12b40b48817179607bc0514033845a1e8c0c9884d0ef200cc30f8753111900ce25d8423057a205c173822d0f46064c00d80710b6a0f5c44b85f10cba08c42f085ad09e60c74307860d0a1a1ac41f6856300660f3c18083550eea07fc1c64423845a1e8c0c9801b03e601c42da8545092e30bc32183c9102e2c6c03d83d7112e13b4050847d0d3215521ebc0f9136226a433e407b8ef2219411783f504a201ea1e4c2e70d590c76432822f099508b6116801a847711541bb8434832701c40c986bf003608ec3d185b50c6e21343bc82bd058e04d440b84b9063a20540e681bd0462108c21f850d07ae0f240b8851f0a36050c22a84f8887f1bcc60080ab05a2093a211c84d10ca08bc12886130eb60fe41f1431d8846197421f83048327006c11d80710a8a125c617861f094a1a1c0388545092e30bc00d823b0f460c7403488170d0218c416b8455146501a6252828b03a605ac5048717080601a40c9431d803608ec0388545092e30bc3d1846d051607cc2da884d0ef22194117825108ce205c1e6863105ae1d3c4ad8b1b183e23cc5878ceb01e606bc09d831d0ce9119e252861f02d2119c0b5819907da02ac2d246878952197423e8a0905ce13dc1748817057e052403c86a701d21806006822b092917c6173865a8977187c446401b94461f842c280710c3e223400d84bb022616d44268779038e0a940dc8b7f01ee17c44f782510ed517c60388545092e30bc25283031412166e2e98306897701c42a28497185e16d431b87a304e6094425d8817057e12b42c7810d0c621804432458f89da19741688a0909ee0a6c2e9807901de0c1c3538129088d12ee0388545092e30bc30f888d08da21343bc82a707ba1146256816887bb02bc1eac38f162d09ce25282728037187c44687e1112e006c1dfcaf1031f01444fb401b8fc216140388545092e30bc30f888d112e102c2da87a300362a640018251095a05a440b8049031e0d744d883b90cb219742f084f70c1602ac27e8cf8877313c423d85d30e1a097e27b8304842313dc32e418f90ca16641ab83f50e1505a6357814b0e1a124a00dc7e10b0a01c42a28497185e187c44685b5094a006c40b804902b2118428c84cd11e612a20acc59906ae028c01d84a90bc2337428d401b8d5e006c2c7821080e3187c0ac8249058e01c40ac888d0c8a083444b85fb0492063c2e982bf0ce2205a0acc071111a063c2cd83b1074e21343bc8ba913ba2a8421280230c8a056411687e1144616140dc8169104a205c1f983bf063231ec36989970c2602dc383422d801208b4524421186be11444c34071911a1e8c0c7859b07620e9c426877904222ea44ee84250c8a056412f8169102e01c4125828b0ba61f840bb858507722ffc4f7868507e60efc12a4071884a008c4ee884d0ef201c403c83d50fc216141dc81b915760fcc1df8c7b063209540ce870687ab21343bc81f3051619d418281af183e13da0b4c68702d215c212fc023154221343bc81bd046208dc41283f315b631ec18c860f071e069412d870684230844124c4b90c8908460c782c7057e205c0a98c070ad60a3c338418f831e22343978c2f097619120c7c72f185e1cb4108877705ce196c32e82b7056a063c13680a9058e0a3c182421187ba1cb44268779042205e43d142118e5a123c1da884d0ef20afc40b80090c8a1f841ea82c70372071c55089dd031209241258825015e084413b85f105ba076412f472f8ef61dc4397884d0ef2191430f847f08f222340bc82bf0f46205c0048a5f04021f8416880ab053231d40c481d90d091dee397864508ee19741738777857e205a3b8c4a50c891dae38383e313251d9e07c875a8ecb12f404186a68eb70dbc56281188eaf01fc39f45c785ce0ad2249c201028602a2177c2ef0925086617682188af7052c0a38c2f0e7e088403f82468927050c15b448580f202a2228c2d10cb510fe27586b088230ddc32e43d386b207b404b407780ee0f4c12543ff953222421f4c07f01be1a9a1d7c83310d207cc12688550f020fa43d383af057e206a1f4c43f0342168c3be8493090a2edc08f82c701e615ec02688b70fa61ffc3d281df07fe167447843af858e0a8414586b3048a098e17382fe8433086415a412b801a2df41318c9880031f9443488a9025600043f288690b221d92095c8a90fca21a40ea83af11360fa409581d500d60a740778939106504ae0f381d5082218840358461112220cc54c82a1053a03bc3ad812a882307541f4c6890f4d0ebe454859110aa1e041f487a7075e114422a889110661d4c2e343af83aa0eba126c56d0b0621a43ab824d0f4e1d9c0ea86891136) (ReplayFast.packedGroup 6 0x16c20882e7044e12e202dc6550396195430f82a100b60b9c17584f7021e09940738267038a0a8432a861f05ce13dc13280e705d6043c25281550a52151404c80d902a21822133c4f705d60b9c16886550952173c0aa82670c8a125c2a289cd1431099e32180d9013214a436f860884cb12e40ab81c58a32197c28d4071812a19540e2841100e20a9202fc65500bd01c60e280950caa197404a81c50caa196c25484eb012a071406b80710caa0c141338293018e02fc16384b90d4e04a427d4071812a195403841c5854a02740e2423d858602b20e2c09501ae195427b82e70036089c0e2422f8af2006a113c2bf0159071625c822681af02540e280d7044b195418140d7838a025406b865516a213da0e7c8c90cfd071604a80d7038a06ae0e786b109d606aa0e7c6550609072e1458304838b025400d82e7039e0f3404a82f709ee0b440e280d705421e9c00d88550f0219544e6889b06ee08942018869053601d411e41c5838a035c04a801b0af21954182827705161ac427586570bc221f20e2c1c5012a0b9c0e5801a838b0b2404a865501ae0bac27b81c50d62006c2bc85bf044a0fb430585e10cb1089603c851b096e092c12085af0bb5071604a82e7003607140e5c2c50159071604a84f705ce0b240ab81fd0c45055e03c870d02ae1a9a0d5c6550cb9035e06b82250389035e06b82250fca006c04a8655045e197442a82d109ee02ac0e581aa847b03bc3928890845f195427583770ba629dc44d42258592064c04a801b045e16fc2bc8655044908be04a82e7141d035e06b822f038b006c0e287e484670af440d422f8592035e00d80d7045b07243f2410d86b2196a06bc2cb012a035c00d8655021a1f6c3c5810900e2195417382eb09ee174c183822780f21a9c38680db02520d2428c410d8b0219542df810d044b0c1413b85d30c1a13ac35a410d85ce0bac2e9806d1645035e04a865501ae0a940e9810d060d035e0fe80950caa117402b81350aca147c0b7837f01ad088e32a82e703a5085632a82e700e102e62f08026812b025404ec1cf0035025604a88330c3e025441988fb0036207c3ac88290172027403a882b10460ddc22a865d0ed2111a04ec095106623ec00d8c27136211fc15f80ad0c8a027462f84a90cb902e647d84b90c8a317c2a284a908fa028432c865d029606341c182f0812b0b2c10a801b184e088c3c885bf0af20b0440282a3012a1394411409584a21d6405c882b139a1a2407c81d5012a010c02682050fae05dc1424095823a220c3eb83f9012902e61ae875906ee0e7c392834b002603bc05c829b053a0b443eb81d5004e05dc154869a844708540fe8637065508664ca8246842b006c2bc85bf105225c45a48533083618e20ffc5451559066e02d87a68327072400d418186aa0f4a09ec21905de02a206bc519025a0ddc06b41398d4e086417784848103141438f819b09bd006e00d88a90596006c45482c9010104c632a82e70605041616884b309ed0206082813d0102006c1224105803622a409c813d026220bc00d88a90d66060408285fd05ee11fc25584bd185e01e41108bb9048d060641783050326174c10e86c4827b006c4548139026220bc1738605030220bc098876505ce181409e84ab0aee30ba0c9c131105e0c1409e84ab097a174c61781430a0d01de03c86a70016052c0a384c30ba201dc10e83a2832301444d089e706a104c64178081003622a4446884d0ef209841fe87e0821b0bac2e9408182620434040888d03fa181409ec13d03030374072873e821b020444681fd003622a44178139020b04342fe4081905e020400d88a902120414036881702f3174c17d814f828608e209ec16f0d4e051c3ab41398582205a09ac1fd08ba015c39d4081810204c640b81058036105a040c82f010222340fe810d0bfa0412086c0790e1a1a9c0a5814701ca0e2439f4081905e1acc00d88a901020416182828f050e124a040c2f700d901c632e805f860a13ac2e9401b905e017c163801b0cd6017c0388593109a1de40bc84ba80e3017c3bb801b0cd601c43f084bb054e0a2c3d1814f010221940c880f080e3017c3bb801b0b26017c335884d0ef20a9c61e84bb15420f7202fc071057a205c00d866b0b26017c03380710006225c4268779026a2a845118231046e09d418e81ef02030d5401e848709fe19dc51c40b18b5a121a02fc07100be0af440b405f8f46006c2c9866b00e2288c15080b100f612b402f40b18006225c06f80db0e7e08c411b82650c1a0c742f480b080bf04043d1801b0b2619ac038800314460a8444b807b08fe13040c48c2f16b21e8c03d847f05421de4432822f07ea25e44d782330bc2096c32585b3101a152411282270156017c2b5873e82031e8c00d85930cd601c431b80030272288c1508419112e16d4320807b01be036c5e6873f0462088c18e849308b206441c9407b854205bc0a186b10a9d01c625d801b0cd6164c0388637109a1de403d881705ae307c4ad824f035e03cc4f781a516ce19d203dc01b0cd6164c0388aa100ce18dc4268779054e0b3c36c86d50d5604f44ef8bff0fc20a2c338807b08a230ba03dc4970cc101c600d8637027201ec40b845100e101ee3358593000618c416b8c1f087a256c55c8ab513e206ec0c082af0366085436486a50e1e07ac08040718036)))) (q (q (q (ReplayFast.packedGroup 6 0x1e0429088b702ea0d7401881bf020a06941f1811b19260a720bac521116e04960e881bf020a06941f180d6821b16d41284105823203cc1f188cd0c660fec1bc8836808300dc30f800f013a015c02081930fc900fe1ac803e80830a8408285d6806f0274007801b006e010408687a70392016c00d88550f02007a086c1c90fca038e15f80ad01430b9c2eb4041806e010404e800f0b26006c0e982e7044d010601b801b0392003c04e804100b6006c3e8874d0fb6123c11789070a6e2774052825107aa210a020c2a10b260f9201bc05b003600dc3c08855112202843d381c90081028600d800f013a00dc11680958bae0b4427b829903aa0492029c2d110ea13da01bc193001e027402d801b012a00dc11780a10b260a2c029879d02ea190c25684c10a22038c08641758b261db432285b5092e151412885110792204458d86cd0bc20ee432c405382ea11fc56684c1095a05f42c9874518660744086835900a60bac32c87970ad212820bac5930c8a16d4599817502fb260c02041758b2619142a284970b6a1d146198c110f2e05f43cf83b904a2196432e85e105a21b3407f829a806f016c04a800f013a006c01b80a18fa21d343ed80410f1500de2c9828b006e1e7442081d1014213340ba847f114a20640c0c2d103a505d614585930142191424b854507721442099c4ad0a2100de2c9828b006e190c0e980e389ee01e412540a18b26196432e854109ee01e412040378b26159c29080370c8a16d424b85451666028402083b9186502560078593013a016c00d811302ea1f443a687db012a08bc0e880530faa038c44384ad098204cc55640e382ea1d343e881130b26074402986450b6a05cc12883c90772163c3e6865d0fba13dc4d8840b0156122c15980e2812b003c0ba8593013a016c3a687d10226006c290855703a222dc029818108fe02542f886590f9a133436981a2812b277429088b703a21d343e885e10a8215344de85c703be1f3406186d3119a1bd436681a3012a0d3a0c0c59302ea19142a2817307720282099c181021a0d64099417d89da330c05f417b81de03e4380889a82ab0a44249413385d6128432c412d89ee0c0a090c7d70535005600a8aaa821f0b24434408980ae022206bc77d0ce5003e04e800e818f031c0998608818f01fc2b840bf89da155202cc14502dd003e063800f18a5007e2bc801e801f006c02d8c27001e207c3ac81f3008315e4347400f80b6006c0638c270af2207c3ac800f0082123c20f80bf084901062bc81f30f22003c29088b70eb2207c0e880530082131c5508c7f035a1b8c0e188050566186c2108683104a1c6c15685370e42034407d827501fa1b9c63087868083003c3c881f30eb2207c0e88053104601ac02088050a42074440f8759037e016420582b30c3618d4155829b01fa0f1202cc5790a4222dc4118791103e1d64415845900b204b4077829b055605f430d83fb016e2a140e1405998f6148445b81c30566186c31a82ab0122209414d80fb13a602d2020c6e300821d8403f83350ae2276c32380d6808304cc087400f83e61d6440f879103a2014c411800f091e2a6421284651055003e0f98759103e1e440e88053104607bc035800f098e06b437f857d070a20ac2f08277074226c427e8826801f1e440aa880503e61d6440f857903a2014c41181ef00d6003c090820904ee0a140bb80591056102c159804104b616ac3088501074101062bc880d07f6209c30985e10bea17040208737069627ec38d412183e61d6440f85790f220744029882303aa252c14e829908b205ec16982ab1056203420580fd07f602dc15988470c261704090400f83e61d6440f879103a2014c41181950f2207cc3ac881f03a2014c411806b04ee0a140bb800f05360a7416982ab00b220ac2058a13108e1bea02cc45907a1003e3c88c7b0eb2207c0e88053104603bc09684591056102c00780fd056604843d085ab0d2a1a443cc89d300e6016405e419598f607bc03581d10eb208240ea829d053203bc15581951056102c00788a6832b116409640538af20c7c3f78367061e06fc5988a01106e1a2c02941558dc6131c087854502a901de371879501b601dc09e40c780b6147400d8833184e07141128a57032a07cc3ac8419018e124441185bf0c52044c2bc881f054609440e882650a4214e418586270bc60a0a132c11303de099441585cb06aa0ea42e7803a84cb1d640f989cd0d120b440ea865b0d3617840bb86cc818f16fc3148579170616f4011830b018e0fcc0d2819d047b0be4309419580b60b2c00d85bf0af2089440f8759184e0fd412a860b0bc208f423f865b0cb20654176871501520ac403c8494847b0fd42df86290af2142c5c185bd034a0674394422580b620a40ffca35003507160e2882910660b2c3c880570582201409e81390eca0a3403c84ab0bba09020eec2511a5a20320e2ca35106505ce24b81fe82ab0d641bd410f8c8e04e206bc14b02e5031e314850b0b7a0edc5c140c180ae117c610813c817f06fc3614095899e20da038cbad0839016e02d8095044a025432a80d705ce13dc02d8307018e02fc0388095051e08f400d407189721a9c0ee817080b7027406b809500e20a8432a801b0c3e016c1bb841105ce0bac27b82e9021e191428d85450182180411381518e1a2a8c353410f8caa) (ReplayFast.packedGroup 6 0xe640ad846710bd02b60c980f7021a006c2bc809d01ca006c4d882bf03a202b44c180fd022e1f443f287dd0cd609cc04484b5194a2ab405d80cb02a5045e150828b0bae0b4448b85fc821b08bc00d8499091203940868983081607440ae8acf0bf202ea086c49b08fe027400d82bf015a045c3ee810d1135045e22b80890542175c16881cf0bf902263f2866b04e6022206bc28b01ad0436145866b149103960148759103e20a400d857903a2039465280fd13ba02ea07ec00f003618bc2068c890c350396014801b105203942bc82bf03a21d6440f84890932057408680bb081e034407780fd1056115c08b8c11178d045e00d85370fdd02ee00d81bf001e2cc43818825106e17940dd8a9f0c1602ec3da410d803615e400780290eb2207c41485210bd219e445b810d081e07ac068862d01f60a5c07e871b1592194a086c01b0a4206fc04e800f1662209436488370c5a084c1a040f7801e2e5c00d40e580521d6440f882900361e442bc81c902b630440e88087837e021a06ec09d001e006c29085e9116e1b3206ac3f906e500961408024812f03f41e5402b90aa21a40288c3d005500a600d81c90052025c22e809d0c3e1f9416082cb0f9a07f402b86e3022d025e014878b001e187c3f2801b0e9a0b2c16087cd027e15e404b85bf0c4a035412882d107521d9c3ee409780521e2c007861f0fca006c2df874d0b32238423f82cb05821f3404b844f0fba04fc007817b139a1a242f0864b0e31025e04e874101ca03743718730811305cc3224029812e00a407b86370112295c04480f7013a0b2c27240f7927a02260868088805303dc0148097013a0b0416584e5100903de49e802981ee00a4007809705821e3c3aa813f02f607bc2f08487110a0df207bc09d054e006c01485bf001e025c22d88e1059611fc4c1813f03de09bc08b873301ee17840bdc01b001e16fc2bc809d04a2094c06a41178d4e10b40b7807f028e0c4a07bc0dd01ca0c5401d40d5803616fc2bc800f1666238414d89f3139a03cc07b846f09ba2cc438f4029812e00a4007845b0c3e206c16b863114660352014c19b003615e4007809708b6027430f878110aa074408b85210bd22dc445b8475069605ec16f86cd0b6a187c145845b048608740e9802900fa1e5403183390716145421640298052342c3ca417b939a169c44d4117801e006c04b861f10aa1e0404e828b03de05ec137829b05be0b7408b81fd026b077c0f04117853a07540e881bf04120654021819f022d025e04b8135038624f209ac097021a04d20d1c66b07c9043600d809d05160afc2eb8a49015a19ac13c4097812e24f404e819b034604340fe861f03c21b8c0ef41e18e921a9a0efc0dd01ca1e52086c01b0af202744c1828b03c612c425184af10aa21a40ef86ef044207440df8243021a07820f1c00f003615e404e89830516187c42a8869033207440df81df03c2022c2f683e704a20b7441385c1139a31341f6889b099a113c28b41e1833200ac026819483bf2154007801b006219e40ea81d103c2077c648802a8347003c30f81a2812f006c00785bf0c6e0274470847f0596025c3ac8a57027e09bc36781c58d4e05bc03f86bc812f003c00d82cb0b7e238423f809d012e260c09f826f038a1a9c0b7807902861d1a0e2c01b0582003c31282cb0af216fc04e873301ba039418a82510b2a165c3ad413f8036003c2bc85bf0c4a027429085e9179e04fc5524097801e189400d82cb058216fc2bc86370f1e025c2278b2704a21d9a04bc00f0c4a006c2df857911c211fc160880b038a1e3c3aa82cb166618dc04e81d104a2078c1a3804500fe10b428b80dd099a1d6c47e864d01ee06fc0f385e1032a025c02683f91649078e353817101ba1a643ad834901f2111c59341c5801e189431b801b137e134459341c3859604d20dbca29035b112422140a7813a003c3168631014d04ce260813281130a8404441a390360b5c19e80d4832b1e1c34287030d82078c61c417d83de1dd20bac26d0bfd02c624380b10eea09c42ff41398bc2192c5448552824303cc1a1411591e61c244ad40f1834a0fda067c1b9038e0cc2020c2bb0082172a060c71b0f69016e16e83e0808312ac23d816e803f06740d285030479003e00d81c90036016c00f800f013a260c2df857916660b0412881d1037e1df43668041034a0fec5a980cf023901061f18120806f0c1c147812c801f006c0e4801f0596007c04e800f00b6006c01b804101821e2c1458263133103062df82c1022a03c43e682e701820bfc3ea82770a1d04563ed80a1102103c62eb8057011213dc3b2840500f21d2a020c01f001e027401b80410f3a038c160878f05ce1d9415b82b50296088461940e385821cca020c01f013a003c15087db00ae1d9416087cd05ce1b8c02082fd027212ac55685d904421cc403f824080830b9c182828f027900de00d801f146a016a00fc01b039200dc30f8041003621543c0805b003e003c04e80370c3e1f94020801b01c61e9a06bc1ef01e1010600d81c9003600dc30f805b00821e9c11788550f0207440ba80d707ea07443be811502360a7414d8b9304b206da08ac1bf01f203cc59887030e3e1bd405a8353022a0dc206bc86902f60a7414d82590232069406b4175806e187c00d80410f4e016c0e8800f045e02743f2828b10aa)) (q (ReplayFast.packedGroup 6 0x187c018809905961f9204cc09d00620b2c15f8087822e206a033c0a5010e1e7401180310342003c59f85a3014a1db4033801a8083008c1fa800f0006027430580410b49021e30f8031010e0b2c3d340878046003c00d803103420b2c3c08119167e019e0e880f30af222d405d405b80b624f2020c5e50081016e16580318062207c05280311052187c018829500ce006c04385670a4200c44198023001e0294414805b11c21e44001882b0a72114c070408780620a5401888330046003c0528829010e1e443e78759045e000c415836502b6208a043c03100b620ca033c03102c5016e4c1805a8063029401888410c3e00c442a800f0c4a2504018404196a6054a018c01b0392003c00d8031004615e405280870fb6010412880670eda03740e88105037e06940ca40418062006c052800f004607443b685b50b8216dc02088110c6223cc4ad80f310950106020809d014a1b8c04c80c70265026604e8031022603dc06980ad0132342c07441058062260c00d81d1037e008c2bc82510209021e30f804180360724018801b0236021c007802303a2000c3c0809d0fca0a2c020812110361d240928241044206d2090c01b0a420294011800f05ae256c65781bf13e20482092c09d05161d242e68134808300c400d811b010e003c0e88781027e04bc04e87e50516003c011801b00ce000c44d87810e9209bc09281df036a010411088690af20fd44d78247034a16d42d2413f8236021c3f280310036003c0e88781013a11fc092812f90362c3c60f825b035e0db2092c26f0269021e00786250062008c00d89830af216fc04384f508761bac31984be80b704fc00d800f0046074403380030c4a15e42df84f50876056c0df805a82370294448876d032604fc0c981250061016e011800f025e03cc08c829b0236069402d412f814a006c2928b790a7102b62fe82e50159049605288910046003c001876d003615e42df815b04a20492069c0a5013a031637180d2806302940ac80310c3e1e72018c14f003605642b38023001e0274052861f0eda000c0e487db0cf20a842eb8bcb025e0754408835d0bfa00c403c80c50e9505660a781590e8a1e9c0c9813e82b3053c0ac800f013a008c02b8193000605ac3f2889b0542175c22982d1099105ae4c1813e82b30294007879d06be05620a7c14f0c3e08bc011800f013a02943ce80031112064c3ed828b0542175c16881bb13e20a640ea817d10c227840a9c02307ea006c1b8830f06a60c6c2a1414f9306027405281530f3a1e9c071800f0046000c3cf80a50f3a006c02087970afe056a09dc13b0eca053c0b7415b801e1894011801b0b7e0fd427a8251087607e4200860a8083008c020800e82a7064c04e80a50046003c0ad815306c1056e00780230006056404e815b02a61f720adc0570046003c22980410e8211fc0434159814a008c04e800f0fb6054e12283da829f052c619413b897a12ac61940fd8d4a03f446640a7849601e407b40a58036029c011800f091e25bc2ea8c7f1542029456689dd13062e0442182dd0c9d03f60eb8d1c814f260c00d81d1004615e45508c7f159e03f405d80a714d904e60558b68821b1ed465440fd83fe008a07bc6af092503960a785d2815b01e438682b10929022616885fd13e6100c43740698dba0f8a011c01b0392008a014c2a50d65008e01480690fb620a404e80230542068c08b8b22804708bc03480290fb61e740448023108202b400d40d38d4e05bc03f81470eb902b60e881bf013709440fa8666811301a40148089193a2242044c023005201a4414809d001e19ac25c83990396125c2a282d10a2205a44e68a091022222417a8bcb161e23cc270809b0272101c28d406980360724034407592b60b5c54e872680d3006c2bc806903a21d6440f815b16920394192807480d3003c0348023013a006c2df88e108fe022403682c1051e174c3e681430bfa08e2044c069013a0ff2034c023013a006c014800f0af201a43f2866b09720e642da8173006614c43e68089179623cc0ac84cd0ab501a6007801b013a01a408982a10bae068c168829b037603bc269811710d2206c18f8c1117d22a7421283c101a501a60cd806901ee006c0078579159a02741458023015a2cbc192832901fa19ac0b581cb01560b444c1824e81fb2b343c080758cf601d207bc01b0af200a44a380ad01cb008c007801b102a25aa056c98302b501a6007801b0af2008c04e8807015a18c455a80e50cd609240e585b505a2049c0dd865101ee2cbc19283290c62307c14f836d036601a207bc023003611bc24f832516910396007801b156a201c3c08bcb03a206fc1b640ad803615e40078023013a206c3358249039616d424b8545059e0b445a4898f0db606ec192846d0d0501a6479806908e62c32034c74f1636256c4798b0f01e604ea011c01b0392008c014806905962242034c0e5013a00a401187db05161db4007866b045e29243ce82bf102219c42f983990b6a125c288806908cd021e0078bc30035008e07b801b0392008a03ac01b13ba15e405d4023815a066c00d8a95159e15e403a835d02b62d24011808680eb01d400d857913ba2b3c212867b194a0ca418f8763017501d623f80ad0336006c56780fd152a01d207ec0ad0336006c0078acf0af2039404e87d510d21d8c1e6828b0cd6) (ReplayFast.packedGroup 6 0xd6c021834b06ea17845ca811d0a9606ac0d285010b6a1ffc307400d8592006c00685b501a6038428884ed002e21842c183f50582182c40885e105ce009a00bc13514d602fa006c28b02d6006c0d5802904861bfc243813501ba09a41ac875d04560b9c03e4003815a000a005c14502e1000e001801b105220cc038862514de16d40d58317127d000e00d800302d2000c00585b5059200bc087824d07ea08c4309400b800604840058003059200342d4401582a61922006c2a1048a0072005c00301ce006c00182c911221e043d38855058e07a4550816b037a073411882350176033418b81010fde11ac4348703146603c43da40038016006c00680930006002c00a8017004210bc00d800f008e22445508148808f006c57b8aa10215008600d816b05160a840d5805b040e1c8c1d38218802f11641aa81ac802b000c217800b00360a9c00b8029002a22443c088550fca00842478aa103720f74061808b0219008643480290fca162400d889110aa1e043a48245154207e461e8021076a011c5238b550f8216740d1404785a204e42fe402189861bbc1f481710712051c30440158052006c312866510821db443087db0b1213d421d81f907ea30f404c80208007002c00d8003001b16d406980e10386238424685108007006c0238807000600a400687a710361f940e389ef0efd00364c1880715ee123416089dd0f1e1f344f780ce8007011c00d800b02a6121c09a8271015e073c0a783a7001a00540018111098609142e9828f010a074c0c6816e815f0a2c0d58243014a16c404740478016005c023802980360a2c0e881aa802f0e240a7828b035604bc12180a50626088400b400b874a0ec40058547001616d4014801b048a02bc0768b150cdd02be236801b005e02bc01785b50226006c05888910f02215440d8869049a0afc1ed87e503f22c3c012816c815f16d4089846d054e1acc150800f018e22443c0885510d21f940fc83f5187a0094057860b02db077463d8b80818f16d4312863d059611fc019400b8052031c005416981da0c8c33740c7818e04861648232818f0b2416385f7029616a415080c705220802063c16b19321e6c090400b8036002c049c0ed0cde0b04332873c80b706cc063400b805211b41d883a5003610bc0e780c70292024c0b684790dc6016c3a4800b01b6037c1d6405b88da006c23f81090c4a21043b687db10c21624470818900b50526217800f02161f94434881b183e256c47980ef099a11341a581f71319042e403801b0c4a10ec05885b90582260c3e6880b03f230f401040c7803605ac14582a1035632641a2409388da006c1538175130605a4165889110aa1f9461e83dc80b710ec02d402987620e9400d802908fe024c2da88e11306251c44887a7136206242a3889b0b6a00bc126812504a218cc1fa81910b49024e063809301cf07a4164816b00cd024e06381e7005211e423b85f703d2039c00d846b088e024c08540e7803604bc37f83a2818f00a423f801b018e039c06c88911362226a073c01b018e201c014847f076205d40e7846b036e0d2c00780d911221e9c40d87e510d2235c5ed877e81b3042457b40c7803600a40b68047016b0a2c0534047854a0914359402987620e940a485470292006c01485b5008e078c01980b10cdd00a60a485b5003600a4017846b03c202c63128a6f164500be0a980b08053052412283b1003602d406386af02d202c42ff80e708d600ec0c580a9005209bc01783ad0d4211f422080d88293077c0a481e9859216a20a4c01b03be079c0f482cd029211ac16481e19406206a0a4c16b090e04bc37f85e1075a05240f041e980360b1c114814b0811079e164866e83c311f4266864d17b22d020efc01b03be011c0f082db03c605a408141e38596339c2d141e18762006c0b5828b0356092c12183170e4607840b48995007a0dd407441e1859624ca0efc01b076205d415281cf08d609142cd818b89de062c22341d18e46092a0e7c153090e04d413881530bfe121a0bac3b1003605ac14581ab0496090c3918175090d07260f48162807f19a40a9803e825b19541508b510259070e06980e10ddd06fe32a8036836b052c0b8400f8b0a0f7a000c00f0001000e23880028367112c00141b1801e09f20d7c00f0ab906ae21480028347003c186419f8c06000a0cac3bb0005064e105800282fb003c197417b8d72000a0b9c55f000505ae0f8800282c71584001415b8a5a000a0acc00f06d1054e0d88002829f118c001413f8756000a09ac3b3000504ce3548002825f26e4001412591d6000a090c3c30005046e19f80028223181c0014105801e1c1a07ac0f5000503ce007870e81d3242400140e18a4e000a06ec33b0005035e007832c81a7142400140c78a7a000a05dc53f000502d629d8002815b187400140a58666000a051c337000502762c88002813317942dc860a80cf028c40d405b987a16e4010404186a6044437b81a50e3e02d2018c1d904f63282011c2e70355006e3108002801f14bc001c003014a210401882cb0c3e2152001c0a500b620a4033800f0036027400181c90fb619e414582a103aa0faa001c01b0392008c052805b00ce003c00187db013221841fa801b045e1db401881f9174a010441b86f706a614dc1b54099814a20a404e80d680b7016c00d81c900ce))) (q (q (ReplayFast.packedGroup 6 0x26844f38bff052e1c7c5694005804207a401080030016001402787e510d221543c08c3d000e206c16b8c1f11e606ec0eb8af3038e103c3658074800f21543c082a70e92001c3d3807702f614d2003c051038e06e44f38006809f006c312810900da003c13b828f0ba605dc4c182c100f6202c3e68103187a044c01d8b270816186c02780730372019c079404f864223fa01dc45709d2041c03783c6800b000c005802100361db444887db10c218942c48af700760014027839d072e16e40dd88e1004a127438987b4809f006c3b681c70226162461e805905be01cc0dc804e80b3006c3b681c70226162461e82990536075c07f804f00e500160898589187a189400d876d1082222422b8061038e28cc16f8073009e001407e404f8b12189400d876d108203cc466861b0196105402c817d0f4a013c06a40738d261adc34281a9009e0fe41408025017a171403940618c4a0e742dc85e50376009445182df029901662e288e10dc611fc1f4875c80771f6c42082a50f3a071c0dc8061007500660eb85870f6a0a62005c0210036000c0058829106615641648a57003220ac02c803d86561e42005c00b004207a2005c0210036000c01e800b1122022440d82d7022a256c47981bb036210cc57940898036224400c81b1041a01de3a483e9036a1a9c06d8795043a067a005c15308c2006c03b8af700da174c2fd801b15ee01b42e9810904ee0b043e688130b0a022406980e1047e002c4c740898816189405d831708562914266863b143e145a03bc58b00ed01ee14785fd01c901de00d803100ee129c25b85110bbe0dec2f08a390a5501de00d803101120394053403181a60384018851080cf16e42f2860c808302ac07b403d8006008400d82a5007a22440cd87e5008203d440d404186ba006457881b0807b006c01e804100b704240818a0e8083054c02d403d80361acc00c803d00da04240bc403d8f3a22244e682d100770bfc2e980e50286129c25b85df0571008601d8041000600f432a8023004204841ed4021800600f4011803b0242000c01186550042006c14581d300520bac27b80d301c201e41208601011e129c0a8404180820b24419404194ae006c41488330ab2010201ec01b007a20a401d88330ab20b2452b8041803601b4142814302e21c8c11f81aa807b00f40b580670592006c1fe8b22807b000c01d804100ee0a841648081011601ec30a835701020a840b5803d0926252c2898b50811709340b580db01be1e5412b876e81030b8c1444077800600ec02082c910aa066c4348237039a06f42c1809a80c30b442fe829b0c9e02ac12d83e280871794451404180360a2c01480d301c200c402081c28077000c030800300860d7401d82c900e3195414581cb0cc613da021c00300860186419816710660b24272404380060184021807080c305ac150846100d60154030875f0cd901c60b5805b06ba07cc218800080b7006c408879d05ae273431f888880b303e433e89cd09b60b741b7404380060d7402181f305920002021c1f3003602d414580d301c20004018804180da1442018c4a700650066371814e801b05cc2614003815a003400d8829000620cc03882c90596005e1608805027a0a34036400d815a003400180410fca006443481c1003622443c083f5002e2a642478c75154202044d7401787ea006c448878100b226bc282838f136216240188043002e0e741a986f909bd01661fa801b1122162442a878108fe1204245808b08160efc3d383e900b2206c4cb805b00ed022e00d88910916120423f83f50b1221543c080310f4e0fa402c881b132e016c1cd841b00ef01dc0d1859f0b42186a03bc7110246182a02dc38f05aa32ac5b640198fca070400d88910032226c54c87e50036224400c889b136221543c0801b1122226c1df87a7049a054c1ae847f09160fa402c881b132e23fc0e381b9062e035c1d080bb0dda0e3c2da87110d2d016617380e500ed00660a9814f090e04d41ac81d5053a03bc05f81c30032011e05280ba8083000c0068041091a0b2c4c18acd05820b2413081090f9a0b9c072806c8083000c00d800d0eda1f6c165804710c20fd402c818f0f3a010416089af0a0a204469684cd05ce009c2f08b5504f6148a02cc01b07ea1db4165858500621e7402089af0a0a05fc51080428083006c16582c908fe0fa402086e3018a036c3ae404180362c8a018c3f500a225b458480310081011e006800302a6006c3ed82cb0592011c02d879d00b2036417386e3056e11e40a384c302361d7202cc01b07d2016406d82c10eba1b8c4084059803605bc3538427010601e427b802706b20e0c28880590151016e00d88891082071c346868917f6075401e834b0a9622e41c784130fbd011e00d814f0dc62bda021c01706a61bf437b86bb0b86022c0d3401793c60c9c0ec827b07222d52006c003002e003201dc1f3000100861c181c8802f005c0f989830592000412683f5046e0944101860b0bc2058c0ea8299053a060c15e87d6803b0a8417382ff0d62041c2798196802f260c00b80290b6a07cc4f5809500021e9c12683f50c660944309877d0ffd005e0f9835d07fa0002006c01b1122000c00682c902d6006c00b886106ae00a401d85b50bc22a3200bc28b003622243b681f303661e744e6868d053a075412c80e902b6) (ReplayFast.packedGroup 6 0x2b4000800b000617a42b68a7f000e0c8c3c0800d10d1001e00085e9048a001c00a83db0e690056000800b048a001c16583db06be00aa003c0010016000c2f4856d000e260c00a83f50c2200bc1af81f907ce1ffa017c0b70166249c08f87a6802b000c434866512f9003600085e9070e0fd45bd861103ca17242dd827f01821f8a005c0ad0016003400082cb00a10036000800d0226002c001856f1306006c448886110821f6c4c381db007200d432582df05ba17bc241849106222f7c3d2400d8016000412285e900061cd40038181179d002e00d88910592000444886250516049c1228a52800f00042b682c9072a21a2001c0ad00050016000856d0edd000e0008015000e003442a87810016006c44880050006226c3f287350816178c21089b1077a12243c1843919ed00560008007001a006c2f480030e69001e00680450016005415f800710350096111881a802b000400687a70bd21cd4000800b001a15b415f85e9058e000404e81f31036002c3c08015051600bc0cc804b0b6a04bc12180250109012e12886cc800700040228461001602741508002800b011432a846100160ddc28c8871000a292a001c06b06c604ac0014045808a0034000835d0f02002c00d8891091e012c3f2857503b6071c0dc8b47083d012e00582c703650116022800d1136002c00d83fe808b003400587a710aa1e04217801b02b22242006c2cb0017011402585a9001a002c150819280970004006800b0096224423081b300aa195439a85e1009a013c23f8739136206c2026c65500990156000800b036601461af87e4808b0b24022404b88c2015c0fe813e808b0034005804b00890136173804c809700040258655007217844c382d1009b017c32b404b86be0002022c2c9036600a2005c00d001601143f281c10016003402280438002010c3f240458f4e0114023c0010ada21540de81cd046e026a022c00100e22f2c40d8749005d002e006800b059200040f98043854a0d7c0df400b801a002a020c01b0fb500a600d802b0fb5002e164801b0016162c1fe805a8017006c3ed8001130615b403886250bd22f3c3268187001616d43a1400b813a02ec051800b15ed003601482c90b52003401482c9013a0a8403582bd103602040aa820e805300040068029036601043c088550fca1cd44c38cf704b6060c1af85e300920b8437086e903721fcc0614041805212340d98acd0056260c130402b8b16283a014c195059200040d9801b0fb61db44c38cf7007201241af825d0306204402087d6801b00ac0908001005600a400680430fca012440d4043891a260c56682c10f1e003c3e6400d8002106404e828b002a0ff43d38043001a070c377812f048602ec125821f0c12059410d831700f203a4054838106ea05040b78b6b11fe226a021c00108da206c42a8781051607cc021856d17961df402280010486092c10b854100f202a427b84f1004d010e000846d103621543c0809d03e615b45e5877d008601162da825111e218cc3ff404380020ec412180bb0456150418b826b004e23fc276889a805700ac014800105921e0442a87a7154208c411b856d0efa23c201ec1830fad00ae000802906ba00ac3c087a70e9200bc3f28735038e06e42f5877d13de0412017c001013a0a2c2e686a3013e082443380630ad61e52015c58b0053006c4488af70eda2104448879d05920a9c007800b0fb500960b28866802b02740698046801f00042ba81c70372076c01c898719ee30e412d818307c61c0c466804b034a1b840fd87730bde0b82005c001013a0a2c35780f70dc6027c4334007858e0852002c655095202341084001815a0002001c05501d50006000800500060b2c16382bf1066085440d4001800a006c0018001059622443c088550fca002c4348585058e071c0dc8c3d00561e9c00a80070362102c4d88ad9091200840128097001d00860d1862d05e5001e0e3842f08ae008433d896f18ea10944ee871f0632010c00340218372071c163858508fe122424c8021004a003c0148517099a18ac16f80fb0376001a014c3ed008a0fc43094021834618b42ce859f114607ac5ff871e802b21a461e82c70b0a21543c085b50386009400780ef012e226c22b84e1088d003e14d87b508d2030c207815d01a1002e1ae82cb003622443f288550f0216140e382bf037230f440d800b0f4e118400785b5005e06c420589b1074211fc0b084cd071e145c1f68ad7020a0a045a980bc801f054c00a80bb196206c2005c06916fd0006002800b058e006c4488833000221a442a878103e6160c15f8029103616d40e1825108da003c08b87a6801f160c0cc86cd0bca003c212896f06322acc00cc04d026d003e24c815f0bce1e92000c1f306ba0002005c2cb0009001e38d8019104900160018021000a001c0058833001e260c3e7801b1052207c2ac8823007a071c02881b901360c244f3870480171f3c0a9801b0476002c01fc5590655002e4148791077e20aa003c005004207a400186550036085401b82a5000e0164005804f0a36118401f4059894e12dc29a81090a21001e1ac80e1000d013e32a800b0a3100fe09484c48017195427581570ba6097a003c1ed007d0016010801b0006002c0028829103e1d64419855910461f3c31282c90b120cac036879104ee01441df81fb1326)) (q (ReplayFast.packedGroup 5 0xc00285e900161f54007878a801700040018005000e02b42f4800b033621a4007c0f917d9002e0028007059600043128aa509b613642f4856d14fe002c00085e90516260c0fe83fd0c4a15b4001804b0b6a16e42e2824b00ba1e0c04189fd086e0d341fc81ae800b0004003800f000a1f745e58813022e0b2444d866b001100160028018803f1f945e5808680330004056845700321f942eb82d10b4d006600d8003002a1f6c036828f0076174a00ac0010bae0b445e7400f801e001600085e90009003e000800f000e02b42b685e90006006c53f82cb0f0221a43d388910332012c00c80150c2e18bc56c8020802b00042f4864d024e2b4416e814c801f001c056800f00521f92007c001015a17a400d800b10aa224440a864d024e2af40c384dd0e3a1b5c5e582ce80170a2c0368af7006202d2003c0ad000e002c0078983002a007c16582c9004d007e00087350fca17ac00f402780020fd44c1802f0051007e0158000803b162c02040158002000c43487d505920b2c01c804919ee261c2f5880b03061f5c055813c801f000c00a800d001e0b2415e881b05ce0004150856d0006007417f889b04ee1d444fa84e705b1003e00188690592000c00682c50142202a005c001000e000c4c1858d001e0a9401383f50066007c005403380021e2c017ca8f0057076c0248cf7130e161c01e400b800215b44c180030b1a003c013800b0e6a1f942f581db19ee071c0dc86f080170004001858d130600ac173800b141d00ae4c1800107ea000c2b6858d088a002c3ee82c10f9a098c13b85d30c2213cc05c4027800621a43cb800b0fa9003e0018015001e043c00f82c90f4d007e4c182c9057a206c1738001000615b42c6844507ea0794153801f16da0de4266838f09be009c39085e10d3a09fc16c401f800206740d287d7039a206200ac00105960eba007c00f002a1e9c00f85b501c227ac160879d0f1e038c09d401f87de02d43c7401580020fd414581f30ada260c001801f09ee02ac03c824b0b6a034c3098255002a10143ff80c9033a061446f401f80020fd414580030ada16344c1801f088a226c01585b50386182c27680b880570004125824300f2020c2a0802709da13cc37286ee803f260c00083f5051607cc001856d0b1a0b04222802b1026007c000824b048601e40418541004e13b427986e5131d00ae00083f503e615b405a801f8b6a182c2f084e3002b00041fa856d16da007c282400f800621a4160880b05ce0a2c001858b10c2003c06980e1125612ac019400f8c0a092c03e807f0e550036000828b0542175c27b806500f208140b2824080170004024800e800f) (q (ReplayFast.packedGroup 4 0x1e000800303e6006c41487910ada17a4312852b0c9a2c1457c800700061d64025863b0b7226c426a40078002000c3ac8625087617a42b68a7f0c9a135c27a812705ba012c2dc89d30f4a069431d850a800b20cc001c001000e0024002800300260034007800b06ee115c221400b8caa000c056800110d21cd43f2889b0bc2076c005400f800e00140968008801b001c004800505920004006800f05a20bac2e9806d130e0102007c00d059600042b68655060a006c13b85d309d6195c2f080390c2200741f680d90a35003616482cb0019002e00082990ae60b4430c86d10cad002600582c70016001c0048005015a0afc012400b800e00240cd80ad008e001c00280030012066c056878110aa21a4005881b1636003c32a81cb0085003e00082d109ee014c14c80ab0d8e2eda004c2c90011002e0038023054a04c2004c001000e000c0028655002600dc152822303a60ff41688999058220444e6839f10250016000835f0002001c0018005001617a42b680150012003c3ea4009800215b42f48003003219ac004800f00022f2c4054019800217a4434800f869a2fb4007869e802b001400582c9000202b400f80010ada17a40018625002a1f643ea400f852e1542005c005000e002c00085e90336000400180f917da0492005c2c90002) (ReplayFast.packedGroup 3 0xad00360004001803e80030014001800f0002000c0058009000e02b4419801b0ab20b0440286e3027a01e4386800d038a05440a58011005a04cc05d400d800602b42ac807908061c340a8814b01ba04cc1ec817b13b5002e001800f0006001c00d8829015a005c4194009800600042b68791103e001c00d88290012068454c88b5091e26bc550811901221b9c62140098006002c004800c801f0b240568832801b000c003801b105202b40018833091a25c452b85b5027a01e4146824a801702b420e400585960012003c00700130b24002c0ad0009001e0018001015a20cc003835f0f9d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477102 : (runProg 6 (evenMask 217) (s2477102,get4 s2477102 0) p2477102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  intro h10 h26 h27 h28 h32 h44 h56 h58 h60 h64 h80 h94 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u30 := (R (R (R (R u26 (R (R Z1311 u10 10) u25 25) 26) u28 28) u58 58) u154 154)
  have u18 := (R (R (R (R u26 (R (R Z1312 u10 10) u25 25) 26) u28 28) u58 58) u154 154)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2477102 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4015,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1014,Z2052,(R Z2857 u120 120)⟩,⟨⟨Z291,Z4128,Z291,Z291⟩,(R u56 Z1201 56),Z2330,Z3323⟩,⟨Z515,(R Z1654 u94 94),Z2444,Z3663⟩,⟨(R u7 Z716 7),Z1859,(R u60 Z2662 60),Z3935⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4066 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1058,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u71 Z328 71),Z4148,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1437,Z2354,Z3390⟩,⟨Z575,Z1727,(R u57 Z2490 57),Z3754⟩,⟨Z771,(R u101 Z1889 101),(R u37 Z2708 37),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4085,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1123 u82 82) u94 94),Z2214,Z3198⟩,⟨(R u71 Z364 71),(R u30 (R u26 Z1507 26) 30),Z2375,Z3501⟩,⟨Z626,Z1758,Z2594,Z3866⟩,⟨(R u26 (R u18 Z875 18) 26),(R u37 Z1913 37),(R u56 Z2765 56),Z3973⟩⟩,⟨⟨⟨Z182,Z4105,Z182,Z182⟩,(R u71 Z1158 71),Z2267,(R Z3262 u123 123)⟩,⟨Z479,(R Z1577 u32 32),Z2409,Z3608⟩,⟨(R u30 Z672 30),Z1822,(R (R Z2646 u113 113) u123 123),Z3914⟩,⟨(R u27 Z935 27),(R u37 (R u7 Z1973 7) 37),Z2806,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4052,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1019 u82 82),(R Z2061 u120 120),(R u56 Z2875 56)⟩,⟨⟨(R u7 Z304 7),Z4132,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1213,Z2336,Z3328⟩,⟨Z532,Z1659,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3670⟩,⟨(R Z728 u143 143),Z1865,(R u60 Z2667 60),Z3939⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4070 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1072 u69 69),Z2156,(R u57 Z3111 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4156,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u30 Z1449 30),Z2361,Z3430⟩,⟨Z588,Z1732,(R u57 Z2503 57),Z3769⟩,⟨(R Z781 u32 32),(R u101 Z1895 101),(R u37 Z2716 37),Z3959⟩⟩,⟨⟨⟨Z157,Z4089,Z157,Z157⟩,(R (R Z1127 u82 82) u94 94),(R (R Z2220 u105 105) u123 123),Z3226⟩,⟨(R Z386 u80 80),(R u30 (R u26 Z1518 26) 30),Z2380,Z3521⟩,⟨Z632,Z1763,Z2613,Z3897⟩,⟨(R u26 (R u18 Z879 18) 26),(R u101 Z1934 101),(R u56 Z2769 56),Z3979⟩⟩,⟨⟨⟨Z186,Z4112,Z186,Z186⟩,(R u71 Z1167 71),(R Z2274 u124 124),Z3300⟩,⟨(R Z490 u90 90),Z1588,Z2415,Z3612⟩,⟨Z687,Z1831,Z2650,Z3919⟩,⟨Z950,(R u101 (R u71 Z1999 71) 101),(R u56 Z2811 56),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u57 Z2076 57),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z315 7),Z4138,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1225,Z2343,Z3359⟩,⟨(R Z545 u91 91),(R u37 (R u1 Z1678 1) 37),Z2472,Z3703⟩,⟨(R u71 Z748 71),Z1869,Z2689,(R Z3945 u32 32)⟩⟩,⟨⟨⟨Z88,(R Z4074 u32 32),Z88,Z88⟩,(R u30 (R u18 Z1087 18) 30),Z2181,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z339 7),Z4167,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1487,Z2367,Z3446⟩,⟨(R Z597 u80 80),Z1749,Z2547,Z3811⟩,⟨(R u18 (R u1 Z821 1) 18),(R u101 Z1901 101),(R u101 Z2742 101),(R Z3965 u32 32)⟩⟩,⟨⟨⟨Z161,Z4093,Z161,Z161⟩,(R u7 Z1135 7),Z2251,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z410 u10 10) u25 25) u137 137),Z1553,Z2385,Z3548⟩,⟨Z644,Z1788,(R (R Z2619 u59 59) u179 179),Z3901⟩,⟨(R u26 (R u18 Z884 18) 26),(R u101 Z1938 101),Z2786,Z3985⟩⟩,⟨⟨⟨Z247,Z4116,Z247,Z247⟩,(R u71 Z1174 71),(R u37 Z2287 37),(R (R Z3315 u120 120) u124 124)⟩,⟨Z494,(R Z1600 u91 91),Z2424,Z3635⟩,⟨(R (R Z702 u80 80) u94 94),(R (R Z1843 u44 44) u164 164),(R u56 Z2654 56),Z3923⟩,⟨(R Z969 u91 91),(R u56 Z2023 56),Z2821,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4060,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1051,Z2117,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z320 71),Z4142,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2347,Z3384⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1723,(R Z2484 u80 80),Z3746⟩,⟨Z759,(R u37 Z1879 37),(R (R Z2699 u120 120) u124 124),Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4080,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1105,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u30 Z3168 30)⟩,⟨(R u7 Z343 7),(R (R Z1497 u94 94) u125 125),Z2371,Z3472⟩,⟨(R Z620 u5 5),Z1753,(R (R Z2562 u58 58) u178 178),Z3821⟩,⟨(R u26 (R u18 Z866 18) 26),(R u37 Z1907 37),(R u56 Z2755 56),Z3969⟩⟩,⟨⟨⟨Z165,Z4101,Z165,Z165⟩,(R u7 Z1146 7),Z2258,(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R Z436 u89 89) u105 105),Z1568,Z2394,Z3601⟩,⟨Z652,Z1814,(R (R Z2642 u113 113) u123 123),(R Z3909 u32 32)⟩,⟨(R u27 Z922 27),Z1957,Z2799,Z3989⟩⟩,⟨⟨⟨Z287,Z4120,Z287,Z287⟩,(R u56 Z1186 56),(R u101 Z2311 101),Z3319⟩,⟨(R u27 Z503 27),Z1639,Z2434,Z3647⟩,⟨(R u7 Z707 7),Z1851,(R u60 (R u56 Z2658 56) 60),Z3927⟩,⟨(R u18 Z982 18),(R u56 Z2030 56),Z2847,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4016,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1016,Z2055,(R u56 Z2862 56)⟩,⟨⟨Z293,Z4129,Z293,Z293⟩,(R Z1203 u32 32),Z2332,Z3324⟩,⟨Z520,(R (R Z1655 u80 80) u94 94),Z2450,Z3665⟩,⟨(R u7 Z722 7),Z1861,(R u60 (R u56 Z2664 56) 60),Z3936⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4067 u32 32),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,Z1060,(R (R (R Z2142 u10 10) u58 58) u170 170),(R (R u122 (R Z2998 u90 90) 122) u124 124)⟩,⟨⟨(R u71 Z330 71),Z4151,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1443 u90 90) u91 91) u124 124),Z2356,Z3424⟩,⟨Z580,Z1728,(R u57 Z2493 57),Z3755⟩,⟨Z773,(R u101 Z1890 101),(R u37 Z2710 37),Z3954⟩⟩,⟨⟨⟨Z141,Z4086,Z141,Z141⟩,(R (R Z1124 u82 82) u94 94),(R (R Z2217 u105 105) u123 123),(R u122 Z3201 122)⟩,⟨(R u71 Z366 71),(R u30 Z1508 30),Z2376,Z3505⟩,⟨Z628,Z1759,Z2600,Z3868⟩,⟨(R u18 Z876 18),(R Z1931 u166 166),(R u56 Z2766 56),Z3974⟩⟩,⟨⟨⟨Z183,Z4107,Z183,Z183⟩,(R u71 Z1161 71),(R Z2270 u124 124),(R (R Z3263 u123 123) u125 125)⟩,⟨Z481,Z1581,Z2411,Z3609⟩,⟨(R (R Z674 u10 10) u142 142),Z1824,Z2647,Z3915⟩,⟨Z940,(R u37 (R u7 Z1974 7) 37),(R u56 Z2807 56),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4053,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1020 u82 82),(R u57 Z2067 57),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z305 7),Z4133,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1219,Z2340,Z3351⟩,⟨(R Z540 u91 91),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3689⟩,⟨(R u71 Z742 71),Z1866,Z2676,Z3940⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4071 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1075 u69 69),(R u122 Z2159 122),(R u57 Z3112 57)⟩,⟨⟨Z334,Z4157,Z334,Z334⟩,(R u30 Z1451 30),Z2362,Z3441⟩,⟨(R Z593 u80 80),Z1734,(R u57 Z2506 57),Z3771⟩,⟨(R Z782 u32 32),(R u101 Z1896 101),(R Z2722 u181 181),Z3960⟩⟩,⟨⟨⟨Z158,Z4090,Z158,Z158⟩,(R (R Z1128 u82 82) u94 94),(R Z2221 u123 123),Z3231⟩,⟨Z387,(R u30 (R u26 Z1519 26) 30),Z2381,Z3524⟩,⟨Z635,Z1765,(R (R Z2615 u59 59) u179 179),Z3898⟩,⟨(R u18 Z880 18),(R u101 Z1935 101),Z2770,Z3980⟩⟩,⟨⟨⟨Z187,Z4113,Z187,Z187⟩,(R u71 Z1169 71),(R Z2275 u124 124),Z3306⟩,⟨(R Z491 u90 90),Z1589,Z2418,Z3613⟩,⟨Z696,(R (R Z1839 u44 44) u164 164),Z2651,Z3920⟩,⟨Z956,(R u101 (R u71 Z2000 71) 101),(R u56 Z2813 56),(R Z4002 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4057,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1044 u5 5),(R u57 Z2080 57),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z316 7),Z4139,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1231 u120 120),Z2344,Z3375⟩,⟨Z546,(R u101 (R u65 Z1692 65) 101),Z2473,Z3706⟩,⟨(R u71 Z749 71),Z1870,(R (R Z2694 u120 120) u124 124),Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4077 u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u30 Z1091 30),Z2183,(R u57 Z3123 57)⟩,⟨(R u7 Z340 7),(R (R Z1494 u89 89) u94 94),Z2368,Z3449⟩,⟨(R Z598 u80 80),Z1750,(R u18 Z2551 18),Z3816⟩,⟨(R u1 Z823 1),(R u101 (R Z1904 u69 69) 101),(R (R Z2748 u113 113) u125 125),Z3966⟩⟩,⟨⟨⟨Z162,Z4094,Z162,Z162⟩,(R u7 Z1137 7),Z2253,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z415 65),(R u27 Z1564 27),Z2388,Z3551⟩,⟨(R Z647 u69 69),Z1791,Z2626,Z3902⟩,⟨(R u18 Z887 18),(R u101 Z1939 101),Z2788,Z3986⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4117,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u71 Z1175 71),(R u37 Z2291 37),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u27 Z496 27),(R Z1604 u91 91),Z2427,Z3641⟩,⟨(R Z703 u94 94),(R (R Z1844 u44 44) u164 164),(R u60 Z2655 60),Z3924⟩,⟨Z970,(R u56 Z2025 56),Z2824,Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4063,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1053,Z2122,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u71 Z321 71),Z4145,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2348,Z3385⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1724,(R Z2485 u80 80),Z3750⟩,⟨Z762,(R u37 Z1880 37),Z2700,Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4082,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1106,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u30 Z3178 30)⟩,⟨(R u7 Z344 7),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2372,Z3475⟩,⟨(R Z621 u5 5),Z1754,(R u122 Z2578 122),Z3823⟩,⟨(R u18 Z868 18),(R u37 Z1908 37),(R u56 Z2757 56),Z3970⟩⟩,⟨⟨⟨Z178,Z4102,Z178,Z178⟩,(R u7 Z1148 7),Z2260,(R (R Z3259 u123 123) u125 125)⟩,⟨Z467,Z1569,Z2401,Z3602⟩,⟨Z656,Z1817,(R Z2643 u113 113),(R Z3910 u32 32)⟩,⟨(R u27 Z926 27),Z1958,(R Z2800 u120 120),Z3990⟩⟩,⟨⟨⟨Z288,Z4121,Z288,Z288⟩,(R u56 Z1189 56),(R u101 Z2317 101),Z3320⟩,⟨(R u27 Z505 27),Z1641,Z2435,Z3649⟩,⟨(R u7 Z710 7),Z1852,(R u56 Z2659 56),Z3928⟩,⟨(R (R Z995 u28 28) u148 148),(R u56 Z2031 56),Z2850,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4050 u32 32),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1017 u82 82),(R Z2058 u120 120),(R u56 Z2863 56)⟩,⟨⟨(R Z295 u69 69),Z4130,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1209,Z2333,Z3325⟩,⟨Z523,(R (R Z1656 u80 80) u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3666⟩,⟨(R u7 Z723 7),Z1862,(R u60 (R u56 Z2665 56) 60),Z3937⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4068 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1064,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z331 71),Z4152,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1444 u90 90) u91 91) u124 124),Z2358,Z3425⟩,⟨Z586,Z1729,(R u57 Z2497 57),Z3756⟩,⟨Z776,(R u101 Z1891 101),(R u37 Z2712 37),Z3955⟩⟩,⟨⟨⟨Z155,Z4087,Z155,Z155⟩,(R Z1125 u82 82),(R Z2218 u105 105),(R (R Z3208 u94 94) u125 125)⟩,⟨(R u71 Z367 71),(R u30 Z1510 30),Z2377,Z3506⟩,⟨Z629,Z1760,Z2606,Z3895⟩,⟨(R u18 Z877 18),(R u101 Z1932 101),(R u56 Z2767 56),Z3975⟩⟩,⟨⟨⟨Z184,Z4108,Z184,Z184⟩,(R u71 Z1163 71),(R Z2272 u124 124),Z3293⟩,⟨Z484,Z1582,Z2412,Z3610⟩,⟨Z683,Z1825,(R u56 Z2648 56),Z3916⟩,⟨Z944,(R u101 (R u71 Z1988 71) 101),(R u56 Z2808 56),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4054,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1021,(R u57 Z2070 57),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z306 7),Z4134,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1220,Z2341,Z3352⟩,⟨(R Z543 u91 91),(R u37 (R u1 Z1672 1) 37),Z2464,Z3696⟩,⟨(R u71 Z745 71),Z1867,Z2677,Z3941⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4072 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,(R Z2165 u105 105),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z335 7),Z4160,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u30 Z1457 30),Z2365,Z3443⟩,⟨(R Z594 u80 80),Z1735,Z2511,Z3773⟩,⟨Z811,(R u101 Z1898 101),(R u101 Z2729 101),Z3961⟩⟩,⟨⟨⟨Z159,Z4091,Z159,Z159⟩,Z1129,(R (R Z2222 u105 105) u123 123),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z398 1),(R u30 Z1520 30),Z2382,Z3545⟩,⟨Z637,Z1773,(R (R Z2616 u59 59) u179 179),Z3899⟩,⟨(R u26 (R u18 Z881 18) 26),(R u101 Z1936 101),Z2778,Z3983⟩⟩,⟨⟨⟨Z189,Z4114,Z189,Z189⟩,(R u71 Z1171 71),Z2276,(R (R Z3311 u120 120) u124 124)⟩,⟨(R Z492 u90 90),Z1594,Z2420,Z3632⟩,⟨(R (R Z699 u80 80) u94 94),(R (R Z1840 u44 44) u164 164),(R u60 (R u56 Z2652 56) 60),Z3921⟩,⟨(R Z964 u91 91),Z2011,(R u56 Z2815 56),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4058,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1046 u5 5),(R u57 Z2083 57),(R u57 Z2923 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4140,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1233 u120 120),Z2345,Z3380⟩,⟨Z551,(R u101 (R u65 Z1698 65) 101),Z2475,Z3742⟩,⟨(R u71 Z751 71),(R u37 Z1873 37),(R (R Z2695 u120 120) u124 124),Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4078 u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u30 (R u18 Z1093 18) 30),Z2185,(R u57 Z3124 57)⟩,⟨(R u7 Z341 7),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2369,Z3469⟩,⟨Z599,Z1751,(R u18 Z2557 18),Z3817⟩,⟨(R u65 Z849 65),Z1905,Z2753,Z3967⟩⟩,⟨⟨⟨Z163,Z4099,Z163,Z163⟩,(R u7 Z1139 7),Z2254,Z3245⟩,⟨(R u65 Z418 65),(R u27 Z1565 27),Z2389,Z3598⟩,⟨(R Z649 u69 69),Z1799,Z2630,Z3907⟩,⟨Z917,(R u101 Z1940 101),Z2797,Z3987⟩⟩,⟨⟨⟨Z284,Z4118,Z284,Z284⟩,Z1177,(R Z2299 u173 173),Z3317⟩,⟨Z497,(R Z1605 u91 91),Z2430,Z3644⟩,⟨(R (R Z704 u80 80) u94 94),Z1848,(R u60 Z2656 60),Z3925⟩,⟨(R u18 Z971 18),(R u56 Z2028 56),Z2832,Z4007⟩⟩⟩,⟨⟨⟨⟨Z35,Z4064,Z35,Z35⟩,Z1054,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u71 Z322 71),Z4146,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2351,Z3386⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1725,(R Z2486 u80 80),Z3752⟩,⟨Z765,(R u37 Z1885 37),(R u37 Z2703 37),Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4083,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1112,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z360 u136 136),(R u30 (R u26 Z1505 26) 30),Z2373,Z3488⟩,⟨(R Z623 u5 5),Z1756,(R u122 Z2584 122),Z3824⟩,⟨(R u26 (R u18 Z869 18) 26),(R u37 Z1910 37),Z2758,Z3971⟩⟩,⟨⟨⟨Z179,Z4103,Z179,Z179⟩,(R u7 Z1149 7),Z2262,(R (R Z3260 u123 123) u125 125)⟩,⟨Z473,(R u27 Z1571 27),Z2404,Z3603⟩,⟨(R u30 Z662 30),Z1818,(R (R Z2644 u113 113) u123 123),Z3912⟩,⟨(R u27 Z928 27),(R u37 (R u7 Z1962 7) 37),(R Z2802 u120 120),Z3991⟩⟩,⟨⟨⟨Z289,Z4122,Z289,Z289⟩,(R u56 Z1195 56),(R (R Z2325 u105 105) u125 125),Z3321⟩,⟨(R u27 Z509 27),Z1650,Z2437,Z3651⟩,⟨(R u7 Z713 7),Z1853,(R u56 Z2660 56),Z3929⟩,⟨Z1001,Z2033,(R Z2855 u120 120),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4051,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1018 u82 82),(R Z2060 u120 120),(R u56 Z2869 56)⟩,⟨⟨(R Z296 u69 69),Z4131,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1210,Z2335,Z3327⟩,⟨Z526,(R (R Z1658 u80 80) u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3668⟩,⟨(R u7 Z725 7),Z1863,(R u56 Z2666 56),Z3938⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4069 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1067,(R u122 Z2155 122),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z332 71),Z4153,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1447,Z2359,Z3427⟩,⟨Z587,Z1730,(R u57 Z2499 57),Z3757⟩,⟨(R Z779 u32 32),(R u101 Z1892 101),(R u37 Z2714 37),Z3958⟩⟩,⟨⟨⟨Z156,Z4088,Z156,Z156⟩,(R Z1126 u94 94),(R (R Z2219 u105 105) u123 123),Z3211⟩,⟨(R u71 Z370 71),(R u30 (R u26 Z1517 26) 30),Z2378,Z3519⟩,⟨Z631,Z1761,Z2610,Z3896⟩,⟨(R u26 (R u18 Z878 18) 26),(R u101 Z1933 101),(R u56 Z2768 56),Z3978⟩⟩,⟨⟨⟨Z185,Z4109,Z185,Z185⟩,(R u71 Z1165 71),(R Z2273 u124 124),Z3294⟩,⟨(R Z489 u90 90),Z1583,Z2414,Z3611⟩,⟨Z685,Z1830,(R u60 Z2649 60),Z3918⟩,⟨Z947,(R u101 (R u71 Z1997 71) 101),(R u56 Z2810 56),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4055,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1022 u82 82),(R u57 Z2074 57),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z314 7),Z4135,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1222,Z2342,Z3353⟩,⟨(R Z544 u91 91),(R u37 (R u1 Z1677 1) 37),Z2469,Z3701⟩,⟨(R u71 Z746 71),Z1868,Z2683,Z3944⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4073 u32 32),(R Z87 u82 82),(R Z87 u82 82)⟩,(R u30 Z1078 30),Z2170,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z338 7),Z4161,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1473 u25 25) u157 157),Z2366,Z3445⟩,⟨(R Z595 u80 80),Z1737,Z2541,Z3810⟩,⟨(R u18 (R u1 Z814 1) 18),(R u101 Z1899 101),(R u101 Z2736 101),Z3964⟩⟩,⟨⟨⟨Z160,Z4092,Z160,Z160⟩,(R u7 Z1132 7),Z2250,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z402 1),(R (R u30 Z1524 30) u32 32),Z2383,Z3546⟩,⟨Z641,Z1787,(R (R Z2618 u59 59) u179 179),Z3900⟩,⟨(R u26 (R u18 Z882 18) 26),(R u101 Z1937 101),Z2784,(R Z3984 u32 32)⟩⟩,⟨⟨⟨Z190,Z4115,Z190,Z190⟩,(R u71 Z1172 71),(R u37 Z2278 37),(R (R Z3312 u120 120) u124 124)⟩,⟨Z493,Z1595,Z2421,Z3633⟩,⟨(R (R Z701 u80 80) u94 94),(R (R Z1842 u44 44) u164 164),(R u56 Z2653 56),Z3922⟩,⟨(R Z968 u91 91),Z2022,Z2817,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4059,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1050,Z2086,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z319 71),Z4141,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u27 Z1358 27),Z2346,Z3382⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1712,(R Z2483 u80 80),Z3743⟩,⟨(R Z754 u80 80),(R u37 Z1876 37),(R (R Z2698 u120 120) u124 124),Z3948⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4079,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u30 (R u18 Z1094 18) 30),Z2188,Z3158⟩,⟨(R u7 Z342 7),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2370,Z3471⟩,⟨Z609,Z1752,(R u18 Z2560 18),Z3820⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),(R u37 Z1906 37),(R u56 Z2754 56),Z3968⟩⟩,⟨⟨⟨Z164,Z4100,Z164,Z164⟩,(R u7 Z1141 7),Z2256,Z3257⟩,⟨(R u65 Z424 65),(R u27 Z1566 27),Z2392,Z3599⟩,⟨(R Z651 u69 69),Z1813,(R (R Z2641 u113 113) u123 123),Z3908⟩,⟨(R u27 Z919 27),(R u101 Z1941 101),Z2798,Z3988⟩⟩,⟨⟨⟨Z285,Z4119,Z285,Z285⟩,Z1182,(R u101 Z2304 101),Z3318⟩,⟨(R u27 Z499 27),Z1637,Z2432,Z3645⟩,⟨Z705,Z1850,Z2657,Z3926⟩,⟨(R u18 Z973 18),Z2029,Z2843,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4065 u32 32),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,Z1056,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u71 Z327 71),Z4147,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2353,Z3388⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z1726,(R Z2487 u80 80),Z3753⟩,⟨Z769,(R u37 (R Z1888 u5 5) 37),(R u37 Z2706 37),Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4084,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1118,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u122 Z3196 122)⟩,⟨(R u71 Z363 71),(R u30 (R u26 Z1506 26) 30),Z2374,Z3500⟩,⟨(R Z625 u5 5),Z1757,(R (R Z2590 u82 82) u113 113),Z3854⟩,⟨(R u26 (R u18 Z873 18) 26),(R u37 Z1911 37),(R u56 Z2764 56),Z3972⟩⟩,⟨⟨⟨Z181,Z4104,Z181,Z181⟩,(R Z1151 u151 151),Z2264,(R Z3261 u125 125)⟩,⟨Z477,(R u27 Z1572 27),Z2408,Z3604⟩,⟨(R u30 Z668 30),Z1819,(R Z2645 u123 123),Z3913⟩,⟨(R u27 Z932 27),(R u37 (R u7 Z1971 7) 37),(R Z2803 u120 120),Z3992⟩⟩,⟨⟨⟨Z290,Z4123,Z290,Z290⟩,(R u56 Z1198 56),Z2329,Z3322⟩,⟨(R u27 Z512 27),(R (R Z1653 u80 80) u94 94),Z2439,Z3661⟩,⟨(R u7 Z714 7),Z1857,(R u60 Z2661 60),Z3930⟩,⟨Z1004,Z2048,(R Z2856 u120 120),Z4012⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477102 ok2477102)
