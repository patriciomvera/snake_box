import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2480165 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16107724912) (lf 286725) (lf 286725)) (lf 56628540137507) (lf 8560262138234951729288) (lf 2023651)) (node (lf 1302673) (lf 16040468655) (lf 123709622509769) (lf 141304358904001)) (node (lf 47832446984211) (lf 34638307680295) (lf 4353927054535982596134) (lf 3318163)) (node (lf 12819095703) (lf 35738356260913) (lf 200118431989860) (lf 1409091))) (node (node (node (lf 2483101701) (lf 1835087) (lf 2483101701) (lf 2483101701)) (lf 8486322024707295297670) (lf 15906513101) (lf 8523800663)) (node (lf 14026940557) (lf 11216124826914795094032) (lf 123710025195735) (lf 3326211)) (node (lf 18143619768329) (lf 106115288719541) (lf 9076870067985174806694) (lf 12886007872)) (node (lf 123708011454617) (lf 1153027620231119008) (lf 1957999) (lf 109963242962996))) (node (node (node (lf 1237127) (lf 16913186902) (lf 1237127) (lf 1237127)) (lf 97318121808009) (lf 1513254010252492816) (lf 2072827)) (node (lf 10403111059) (lf 132504104607889) (lf 1153045214564843680) (lf 3277083)) (node (lf 7969714099905612644488) (lf 137451705614490) (lf 57731139051561) (lf 105563317338136)) (node (lf 29139809902627) (lf 6778560517) (lf 140203773452463) (lf 117659958689846))) (node (node (node (lf 110512261111941) (lf 17047715966) (lf 110512261111941) (lf 110512261111941)) (lf 130303739125925) (lf 14698569875) (lf 572024230805094494)) (node (lf 434197) (lf 1466531) (lf 55531981545509) (lf 3211591)) (node (lf 270233571573268492) (lf 12953575583) (lf 1080992019110461608) (lf 105564391079976)) (node (lf 95119098552453) (lf 8486466157489704943750) (lf 8892402629997261095088) (lf 131954281152576)))) (node (node (node (node (lf 1204357) (lf 17047249022) (lf 1204357) (lf 1204357)) (lf 10847144912193109418018) (lf 876611) (lf 2056403)) (node (lf 1695903) (lf 12819226791) (lf 123159866687688) (lf 141304224555201)) (node (lf 10256777044239291965458) (lf 531458844581576742) (lf 128108608643271) (lf 3211631)) (node (lf 2214846489) (lf 292768064666468384) (lf 130307900350637) (lf 1695916))) (node (node (node (lf 4630683653) (lf 15435874383) (lf 4630683653) (lf 4630683653)) (lf 26940786647049) (lf 1062963875027648652) (lf 7986667575)) (node (lf 14027071633) (lf 106114751783081) (lf 123710025162911) (lf 3326217)) (node (lf 17593863929864) (lf 106115288719513) (lf 57731273498697) (lf 1695879)) (node (lf 1335331) (lf 565315) (lf 62129856897071) (lf 15033860148))) (node (node (node (lf 22541666164741) (lf 16107962480) (lf 22541666164741) (lf 22541666164741)) (lf 8560118005452542083208) (lf 132506252353737) (lf 2056427)) (node (lf 1677893651) (lf 3691421747) (lf 6913040483) (lf 3227943)) (node (lf 7969822190145161560200) (lf 1564735) (lf 7047028777) (lf 10201194520)) (node (lf 55528894308389) (lf 125907571875973) (lf 1974385) (lf 131953610063926))) (node (node (lf 110512261243017) (lf 1062946280693907596) (lf 1761367) (lf 572022031244836926)) (node (lf 83572884127876) (lf 33538661720085) (lf 468429893160960036) (lf 3162443)) (node (lf 6375612447) (lf 140200686117047) (lf 7315742819) (lf 11274936360)) (node (lf 125905424130181) (lf 57729259986953) (lf 1007735) (lf 1695811)))) (node (node (node (node (lf 1335431) (lf 15034024008) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 1925325) (lf 1728691)) (node (lf 2214731785) (lf 35737416622121) (lf 14967070875) (lf 1157563658807279808)) (node (lf 118208171548823) (lf 105015642841255) (lf 131407143526567) (lf 3252619)) (node (lf 4362346521) (lf 35738154827808) (lf 132507057823917) (lf 15436447846))) (node (node (node (lf 13221568645) (lf 2064463) (lf 13221568645) (lf 13221568645)) (lf 468400752277356552) (lf 778319) (lf 16577781975)) (node (lf 1543675923) (lf 97318390276241) (lf 9371954918371161129118) (lf 3211535)) (node (lf 88520954929289) (lf 101716973658265) (lf 62129454243881) (lf 15436144742)) (node (lf 3615787041520735256611) (lf 1614019) (lf 110620845065368920025317422) (lf 16912908340))) (node (node (node (lf 40133852274697) (lf 131956697071716) (lf 40133852274697) (lf 40133852274697)) (lf 163830319898658) (lf 8855378520966094717072) (lf 140754468946156)) (node (lf 172051) (lf 3691405331) (lf 6913024035) (lf 3244331)) (node (lf 14698143899) (lf 69823350956079) (lf 132506789404873) (lf 125354526933016)) (node (lf 10773348921001831055364) (lf 1630279) (lf 508967238281003088) (lf 13087801408))) (node (node (lf 112711552868493) (lf 3288719399) (lf 531472590289027094) (lf 9445881521099733975230)) (node (lf 1237015) (lf 32988905898004) (lf 1062977070778040516) (lf 3342667)) (node (lf 3468267126628559306774) (lf 12819292319) (lf 15906726115) (lf 125355600674856)) (node (lf 125906229436549) (lf 468414498119122952) (lf 1007715) (lf 14362894422)))) (node (node (node (node (lf 873787397950718084) (lf 16913072200) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 1925315) (lf 974951)) (node (lf 5436088337) (lf 62126769446953) (lf 1826911) (lf 3227907)) (node (lf 6715326495144419672198) (lf 9076653869361651925142) (lf 9076870068535266394278) (lf 11275395112)) (node (lf 123705863954585) (lf 106115288670369) (lf 139104127590605) (lf 100067638165556))) (node (node (node (lf 13221666949) (lf 15034138710) (lf 13221666949) (lf 13221666949)) (lf 97318121824393) (lf 1827023) (lf 8523833451)) (node (lf 3025491222364862709779) (lf 132503030833297) (lf 141302345441489) (lf 3326223)) (node (lf 101715094446217) (lf 864792845495894168) (lf 7584161893) (lf 92369177608216)) (node (lf 15235080355) (lf 1613893) (lf 140203907735783) (lf 13087719478))) (node (node (node (lf 9740205152083120300036) (lf 16913317990) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 15772000427) (lf 679955) (lf 2089087)) (node (lf 1677893637) (lf 12148170899) (lf 15772475619) (lf 3350935)) (node (lf 270357) (lf 11732417495893667069982) (lf 132506789388457) (lf 139648178307096)) (node (lf 99517413499043) (lf 12027736550504854511682) (lf 508966138500743216) (lf 117660629778496))) (node (node (lf 647185) (lf 7449468967) (lf 9076798002144061571222) (lf 141304359002353)) (node (lf 30238650343447) (lf 828761849185206420) (lf 1062975421309026468) (lf 3342673)) (node (lf 14966595743) (lf 140200551833775) (lf 9224444023324234498218) (lf 139649252048936)) (node (lf 56627600613411) (lf 128107668971721) (lf 811059) (lf 15302418532))))) (node (node (node (node (node (lf 286739) (lf 2064451) (lf 286739) (lf 286739)) (lf 56628540203047) (lf 8560262142083443769480) (lf 2023635)) (node (lf 1433745) (lf 11745452199) (lf 123709622509721) (lf 141304358772929)) (node (lf 47832447049751) (lf 30239992635415) (lf 4353900032388126785574) (lf 3342687)) (node (lf 14966579351) (lf 35738356260897) (lf 139104396091627) (lf 1597612))) (node (node (node (lf 4630585349) (lf 1835215) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 14027432077) (lf 8523800631)) (node (lf 10805715081) (lf 97318524526761) (lf 140202833862875) (lf 3350935)) (node (lf 17593863946260) (lf 101717107974313) (lf 1908841) (lf 1597575)) (node (lf 123708011454609) (lf 1153027620231053472) (lf 62129856929895) (lf 12080242740))) (node (node (node (lf 1368199) (lf 139652339056726) (lf 1368199) (lf 1368199)) (lf 6789194545579406164104) (lf 1513271052884099088) (lf 17114816747)) (node (lf 14161240211) (lf 8855234388183685070992) (lf 9445746397715736690848) (lf 3178789)) (node (lf 7969822190145161576596) (lf 137451705548954) (lf 7584161865) (lf 10201096216)) (node (lf 55528088969251) (lf 11953940559313576148996) (lf 8855513644349823500462) (lf 15033876534))) (node (node (lf 92919001391241) (lf 792728653582860428) (lf 981902380672499858) (lf 572024230805094462)) (node (lf 3556941829) (lf 1466515) (lf 59930162274341) (lf 3227975)) (node (lf 1302559) (lf 17114341567) (lf 1080992019110232232) (lf 11274838056)) (node (lf 125905692598437) (lf 1646665) (lf 9445818464107209818288) (lf 16913006656)))) (node (node (node (node (lf 1335429) (lf 13422420040) (lf 1335429) (lf 1335429)) (lf 96218610196643) (lf 181426532761666) (lf 2056371)) (node (lf 1695919) (lf 16040452263) (lf 123159866687640) (lf 141303419248833)) (node (lf 100615582834835) (lf 531458844581576726) (lf 128108608643239) (lf 3285391)) (node (lf 4362346527) (lf 35738289143856) (lf 139104127639725) (lf 14362706006))) (node (node (node (lf 4630814725) (lf 15436734566) (lf 4630814725) (lf 4630814725)) (lf 468400752277372964) (lf 1695823) (lf 17114783975)) (node (lf 14027202705) (lf 132503030849705) (lf 140202833862815) (lf 3178765)) (node (lf 88520954929301) (lf 101717107875993) (lf 57731273498665) (lf 14362402902)) (node (lf 2617548835) (lf 581699) (lf 69826572574767) (lf 125356405981236))) (node (node (node (lf 40133852209157) (lf 2064608) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034123400) (lf 123709085524113) (lf 2056411)) (node (lf 29138736029715) (lf 3557187619) (lf 7181475939) (lf 3260711)) (node (lf 1269787) (lf 35738356211759) (lf 132506789404901) (lf 13892780056)) (node (lf 55528088969221) (lf 125907840311429) (lf 62129856946257) (lf 16912924726))) (node (node (lf 7379382255801213173892) (lf 1062944631225090188) (lf 52232641372183) (lf 4686022498755334094910)) (node (lf 98966248267922) (lf 32988906012708) (lf 486445941139210276) (lf 3195211)) (node (lf 4228112407) (lf 140200686117039) (lf 7449960547) (lf 13892911144)) (node (lf 99517413499013) (lf 57729796874309) (lf 974947) (lf 1597519)))) (node (node (node (node (lf 1335443) (lf 125357748158536) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 1794255) (lf 1126035161941164210)) (node (lf 3288473609) (lf 62125695688745) (lf 14698569883) (lf 3162371)) (node (lf 118209782161559) (lf 105015642742935) (lf 127008828350631) (lf 3187075)) (node (lf 4362346513) (lf 106115691389105) (lf 139104396091597) (lf 16107536496))) (node (node (node (lf 10000375941) (lf 2064591) (lf 10000375941) (lf 10000375941)) (lf 97318121824421) (lf 909391) (lf 16577781943)) (node (lf 1812127763) (lf 132503030833321) (lf 9371950412022486253726) (lf 3244303)) (node (lf 119307817394327) (lf 106115288604825) (lf 7047274569) (lf 16107233392)) (node (lf 11208532131) (lf 1630403) (lf 110621361578709332567638062) (lf 139650057355316))) (node (node (node (lf 40134926016521) (lf 16913301604) (lf 40134926016521) (lf 40134926016521)) (lf 11745468587) (lf 8855446076609906966672) (lf 17181942010)) (node (lf 1677893637) (lf 12282405043) (lf 15504023779) (lf 3178801)) (node (lf 14698111123) (lf 69823350956063) (lf 132506789404841) (lf 126454038577176)) (node (lf 95119098552483) (lf 56630687899719) (lf 508967238281003056) (lf 109964048269376))) (node (node (lf 112711552835717) (lf 4228259887) (lf 531476438915268630) (lf 9445881521099197104318)) (node (lf 17044108140563) (lf 101716973625493) (lf 1062977070778040484) (lf 3178833)) (node (lf 10805829787) (lf 17114325175) (lf 15906726059) (lf 126455112319016)) (node (lf 8412526037914533249156) (lf 468418346611163144) (lf 1007699) (lf 1835075)))) (node (node (node (node (lf 1089541) (lf 139651399532616) (lf 1089541) (lf 1089541)) (lf 6715398561535624495238) (lf 1925339) (lf 974935)) (node (lf 5436219409) (lf 62125695639569) (lf 69825364418591) (lf 3252619)) (node (lf 7895918115861830975622) (lf 9076626847213796245654) (lf 8781695141208057757862) (lf 1409159)) (node (lf 123708011454623) (lf 141300197630113) (lf 139104127590573) (lf 105565196386356))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 128104984289447) (lf 1958095) (lf 17114833147)) (node (lf 10134659219) (lf 106114751733905) (lf 1153045214564909264) (lf 3211543)) (node (lf 119309428007061) (lf 864792845361676440) (lf 62129454227497) (lf 11543969816)) (node (lf 15235113123) (lf 6778593349) (lf 132507192058031) (lf 109963377180726))) (node (node (node (lf 92918464454789) (lf 139653412798566) (lf 92918464454789) (lf 92918464454789)) (lf 11745452195) (lf 5839151123) (lf 69827243663455)) (node (lf 3556974613) (lf 1499315) (lf 15504007331) (lf 3178821)) (node (lf 499745) (lf 11732696719070564040734) (lf 128108474212521) (lf 11544100904)) (node (lf 125905692565667) (lf 127008023060679) (lf 132507192107185) (lf 15033958464))) (node (node (lf 647199) (lf 7449600047) (lf 9076770979996205891734) (lf 141304359002337)) (node (lf 47830836387863) (lf 99517749035156) (lf 1062977070777794724) (lf 3211615)) (node (lf 10671579287) (lf 140200551833759) (lf 1941613) (lf 12081004596)) (node (lf 30239724216359) (lf 8560262142083443769540) (lf 679987) (lf 15435874371))))) (node (node (node (node (node (lf 1161964990027153412) (lf 2064579) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 10846928735012546469922) (lf 8560262142083443753096) (lf 2023603)) (node (lf 1302663) (lf 12819226795) (lf 119311441666201) (lf 141304224686305)) (node (lf 10256632915856673923090) (lf 34638307581975) (lf 4353927054535982366758) (lf 3178861)) (node (lf 14966841503) (lf 35738356162593) (lf 132507057873069) (lf 13423181896))) (node (node (node (lf 4630618117) (lf 15301640271) (lf 4630618117) (lf 4630618117)) (lf 26940786663461) (lf 15906480325) (lf 7986798679)) (node (lf 11879456905) (lf 106114751783085) (lf 123710025195679) (lf 3178761)) (node (lf 13745371906056) (lf 101717107974297) (lf 62129454243941) (lf 13422878792)) (node (lf 1008894837821472912) (lf 9445602264933327044768) (lf 69826572574827) (lf 13893009460))) (node (node (node (lf 1630343) (lf 15302656100) (lf 1630343) (lf 1630343)) (lf 8560118009301034123428) (lf 132506252353741) (lf 17114816731)) (node (lf 7748434236364146507923) (lf 8855301943827497320592) (lf 1153045214162190496) (lf 3309861)) (node (lf 7969822186296669536392) (lf 137450900242586) (lf 7584161833) (lf 13087473688)) (node (lf 55528894275619) (lf 125907840344261) (lf 9372026984762365821102) (lf 125356540198966))) (node (node (lf 110511187435657) (lf 1062946280693907620) (lf 680005) (lf 572024230804963390)) (node (lf 99516071190675) (lf 1482805) (lf 486445941139456068) (lf 3293511)) (node (lf 2214846487) (lf 106115691372719) (lf 1080992018976014504) (lf 13087604776)) (node (lf 99517145063557) (lf 40136939708425) (lf 9445818464106941382832) (lf 139650862661696)))) (node (node (node (node (lf 1597573) (lf 13893173320) (lf 1597573) (lf 1597573)) (lf 100616656707747) (lf 1695949) (lf 1859795)) (node (lf 927837191354318982) (lf 16040583343) (lf 123159866572952) (lf 1157564759124345024)) (node (lf 118207768879251) (lf 531454995955236886) (lf 128108608413863) (lf 3309935)) (node (lf 35736342749209) (lf 35738289143840) (lf 139104396091621) (lf 1835180))) (node (node (node (lf 10000343173) (lf 16107044943) (lf 10000343173) (lf 10000343173)) (lf 468396903785332744) (lf 663631) (lf 17114783959)) (node (lf 7674638256168252833928) (lf 132504104607919) (lf 140202699612375) (lf 3195149)) (node (lf 84122774184073) (lf 106115288703145) (lf 7584161895) (lf 1835143)) (node (lf 3422855203) (lf 680003) (lf 69826438324327) (lf 126455917625396))) (node (node (node (lf 40134925950981) (lf 17047486590) (lf 40134925950981) (lf 40134925950981)) (lf 8560118009301034107016) (lf 132505178546321) (lf 141304224768237)) (node (lf 1677893651) (lf 3557187603) (lf 6778806307) (lf 3309863)) (node (lf 155033153003538) (lf 35738356211743) (lf 128108608659657) (lf 117657945423896)) (node (lf 55528894275589) (lf 918844288368394372) (lf 62129856946225) (lf 139650191573046))) (node (node (lf 147335631970308) (lf 1062946280693858444) (lf 531476438915366982) (lf 9445881521099734106334)) (node (lf 98966046916740) (lf 32988906012692) (lf 130307766132901) (lf 3244363)) (node (lf 6375596055) (lf 140200686117023) (lf 4501501009324950700074) (lf 117659019165736)) (node (lf 125906229502117) (lf 44535120437257) (lf 974931) (lf 1695939)))) (node (node (node (node (lf 1597587) (lf 126457259802696) (lf 1597587) (lf 1597587)) (lf 127005875314855) (lf 1925327) (lf 2023543)) (node (lf 5435957257) (lf 62126769446959) (lf 16846119067) (lf 3187075)) (node (lf 118209782145171) (lf 7010591510958326464662) (lf 131407143297191) (lf 3219847)) (node (lf 35736342700049) (lf 141300197744825) (lf 139104396091565) (lf 2064556))) (node (node (node (lf 13221601413) (lf 17046683727) (lf 13221601413) (lf 13221601413)) (lf 92919941079177) (lf 1712335) (lf 16577650871)) (node (lf 3422740499) (lf 106114751766673) (lf 141302345490649) (lf 3260687)) (node (lf 101715094462601) (lf 864792845495992488) (lf 7047274537) (lf 2064519)) (node (lf 11476967587) (lf 1728707) (lf 132507192090855) (lf 105565330604086))) (node (node (node (lf 40134926082057) (lf 139653278580836) (lf 40134926082057) (lf 40134926082057)) (lf 11611234467) (lf 1728595) (lf 16980590828)) (node (lf 3556974613) (lf 1482931) (lf 15772459235) (lf 3244337)) (node (lf 119857371898002) (lf 69823216672815) (lf 128108608430249) (lf 131951596797976)) (node (lf 99517145063587) (lf 12027664488512367419458) (lf 508967238280806448) (lf 12885549120))) (node (node (lf 112159850864772) (lf 7449485359) (lf 9076798002144061571270) (lf 9445881518900173848766)) (node (lf 30238247673875) (lf 101167217918116) (lf 8707908163813707907236) (lf 3211601)) (node (lf 10805829783) (lf 17114325167) (lf 16040943787) (lf 131952670539816)) (node (lf 1368103) (lf 468418346611146760) (lf 1007667) (lf 1835203)))) (node (node (node (node (lf 872488965) (lf 14362001487) (lf 872488965) (lf 872488965)) (lf 8486285992611741450374) (lf 1053962173398220994) (lf 974903)) (node (lf 2951695242168969035784) (lf 62126769446929) (lf 1576312102153994270) (lf 3260675)) (node (lf 7896026205551422750854) (lf 9076653869361651826838) (lf 9076843046387410583718) (lf 12080701492)) (node (lf 106113677861009) (lf 869299194036617376) (lf 130307497500845) (lf 12080144436))) (node (node (node (lf 7231862348606289805445) (lf 126458199326806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716168335497) (lf 1712209) (lf 16980599019)) (node (lf 10403094675) (lf 132504104607913) (lf 1013431976446263456) (lf 3227927)) (node (lf 119307817394313) (lf 104465551409306) (lf 7047258185) (lf 98966247473176)) (node (lf 8338730055520019054755) (lf 4899512325) (lf 140203907735727) (lf 12214460470))) (node (node (node (lf 92919001325701) (lf 16913399920) (lf 92919001325701) (lf 92919001325701)) (lf 15772016811) (lf 14698602707) (lf 69827243532351)) (node (lf 3556941829) (lf 12282388643) (lf 8634112179769926238370) (lf 3195205)) (node (lf 499733) (lf 12953575607) (lf 132506789159081) (lf 98967321215016)) (node (lf 125906229436579) (lf 7896134315035445444742) (lf 9445818464107210014928) (lf 125357211287616))) (node (node (lf 647215) (lf 11879702695) (lf 9076798002144061472918) (lf 141304359002305)) (node (lf 47832447000599) (lf 101167217803412) (lf 1892455) (lf 3244383)) (node (lf 12819095707) (lf 9371810785588483047582) (lf 62129722712165) (lf 12215222326)) (node (lf 56628003282983) (lf 7969930299079227113608) (lf 549504032302579762) (lf 15436636262))))) (node (node (node (node (node (lf 1106053) (lf 17046683715) (lf 1106053) (lf 1106053)) (lf 10847144907794660253730) (lf 876623) (lf 2056419)) (node (lf 1433759) (lf 16040452267) (lf 123709622395033) (lf 141304224686273)) (node (lf 10256777031044749778962) (lf 279253416822489110) (lf 4353927053985891008550) (lf 3309933)) (node (lf 1318945) (lf 35738221944865) (lf 139104127639781) (lf 1409103))) (node (node (node (lf 2483200005) (lf 15302516836) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 13758931085) (lf 7986798647)) (node (lf 11879587985) (lf 132503030849709) (lf 140202833862871) (lf 3227913)) (node (lf 17593863946248) (lf 106115288719529) (lf 7047274597) (lf 1105999)) (node (lf 1008911880453079184) (lf 1153027619828400288) (lf 69826572574823) (lf 117659824472116))) (node (node (node (lf 1122313) (lf 15436873830) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 123709085556881) (lf 2089211)) (node (lf 1220629) (lf 1466419) (lf 1859683) (lf 3211559)) (node (lf 7969822190145161576584) (lf 4362575925) (lf 62129453998121) (lf 109961363914776)) (node (lf 29139809902597) (lf 112713432342661) (lf 9372022478413690945710) (lf 126456051843126))) (node (node (lf 110512261177481) (lf 8707655931444491223180) (lf 5503483924) (lf 572024230268092478)) (node (lf 99516071190661) (lf 33538661834789) (lf 486445941139456036) (lf 3342663)) (node (lf 4228128799) (lf 106115691372703) (lf 7449976939) (lf 109962437656616)) (node (lf 125906229469349) (lf 44535120453641) (lf 9445818463007429755056) (lf 13423370312)))) (node (node (node (node (lf 1204359) (lf 117661166649416) (lf 1204359) (lf 1204359)) (lf 127004935774371) (lf 1794253) (lf 1859763)) (node (lf 1187857) (lf 1450033) (lf 14967070931) (lf 1157564758318907584)) (node (lf 100615985504407) (lf 531458844581478422) (lf 131407143526599) (lf 3342703)) (node (lf 2214797329) (lf 35738289045536) (lf 132507057823949) (lf 15302230116))) (node (node (node (lf 11074084997) (lf 16107823216) (lf 11074084997) (lf 11074084997)) (lf 468400752277372936) (lf 647239) (lf 17114783927)) (node (lf 1204243) (lf 106114751766697) (lf 8265145767599913156766) (lf 3162383)) (node (lf 119307280507029) (lf 106115288703129) (lf 62129454243913) (lf 15301927012)) (node (lf 6644097059) (lf 811075) (lf 69826438291503) (lf 131953475846196))) (node (node (node (lf 22541666230281) (lf 126459138850916) (lf 22541666230281) (lf 22541666230281)) (lf 1400875) (lf 132506252353681) (lf 140754468946156)) (node (lf 3556941843) (lf 3691405347) (lf 7181492323) (lf 3326247)) (node (lf 10671579283) (lf 69823350956087) (lf 128108608659625) (lf 15033630744)) (node (lf 10773132748219717271556) (lf 1026932878448541828) (lf 62129856716849) (lf 12885450816))) (node (node (lf 95117487743109) (lf 1433647) (lf 531476438915366934) (lf 9445881521099734106302)) (node (lf 98966248267908) (lf 29140413874196) (lf 130307497435301) (lf 3293515)) (node (lf 6375858207) (lf 12819292335) (lf 16040960235) (lf 15033761832)) (node (lf 125905692565637) (lf 468418346611163204) (lf 974899) (lf 14362001475)))) (node (node (node (node (lf 1597603) (lf 131954818023496) (lf 1597603) (lf 1597603)) (lf 127005875298467) (lf 1794243) (lf 1040503)) (node (lf 3288604689) (lf 35737416572945) (lf 1126021967331868826) (lf 3195139)) (node (lf 118209782210711) (lf 9076653869361651925158) (lf 9076870068535266394310) (lf 10201653272)) (node (lf 106113677910169) (lf 141300197744817) (lf 132507057627309) (lf 17047060606))) (node (node (node (lf 11074183301) (lf 17047347326) (lf 11074183301) (lf 11074183301)) (lf 128104447402149) (lf 1695943) (lf 2056315)) (node (lf 5570224147) (lf 132504104607917) (lf 141302345490641) (lf 3293455)) (node (lf 101715631349909) (lf 833265998702641304) (lf 57731273269289) (lf 17046757502)) (node (lf 11476983971) (lf 1859779) (lf 140203907735787) (lf 12214362166))) (node (node (node (lf 9740205143287027277828) (lf 131956831289446) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 129204227498147) (lf 712787) (lf 17181941996)) (node (lf 204821) (lf 12148170915) (lf 15369789603) (lf 3277119)) (node (lf 499739) (lf 69823216672799) (lf 132506789388489) (lf 16912678936)) (node (lf 125905424130211) (lf 12027736546106405347394) (lf 508967238012370992) (lf 13893107776))) (node (node (lf 385041) (lf 4228243495) (lf 8191327264458147414166) (lf 9408965512754617893054)) (node (lf 47830433718291) (lf 101167217918100) (lf 1044961022799544484) (lf 3244369)) (node (lf 12819112095) (lf 17114325151) (lf 15772442795) (lf 16912810024)) (node (lf 30239321546787) (lf 128107668906183) (lf 811091) (lf 15301640259)))) (node (node (node (node (lf 1409359877) (lf 14362992726) (lf 1409359877) (lf 1409359877)) (lf 8486322024707362447494) (lf 14027432133) (lf 8523800679)) (node (lf 10805715085) (lf 11215908654132681310224) (lf 1576329145188204574) (lf 3293443)) (node (lf 1253401) (lf 9076653868811560468630) (lf 9076870068535266164902) (lf 12214919222)) (node (lf 123705863905425) (lf 1153027620231119024) (lf 139104127393965) (lf 13087703092))) (node (node (node (lf 1122439) (lf 131955757547606) (lf 1122439) (lf 1122439)) (lf 128105521160359) (lf 62127843385361) (lf 16980599003)) (node (lf 14161191059) (lf 132503030800529) (lf 1153045214564909216) (lf 3277079)) (node (lf 6789122479188201341064) (lf 137451705614506) (lf 7047258153) (lf 100065759117336)) (node (lf 1351717) (lf 55530236715013) (lf 140203773485287) (lf 13893025846))) (node (node (node (lf 110511187370117) (lf 139654083887216) (lf 110511187370117) (lf 110511187370117)) (lf 1053937981860438178) (lf 14430134419) (lf 69826438225983)) (node (lf 172037) (lf 12282388627) (lf 1876069) (lf 3227973)) (node (lf 499725) (lf 12953575599) (lf 1080992019110461640) (lf 100066832859176)) (node (lf 99517413531813) (lf 8486430125394151096454) (lf 9445818464107210014896) (lf 126456722931776))) (node (node (lf 1216014783430770704) (lf 12819243183) (lf 9076798001593970114710) (lf 141304358904033)) (node (lf 30238650327059) (lf 1499191) (lf 4353927054535982596166) (lf 3277151)) (node (lf 14966579355) (lf 1581121) (lf 200118633341034) (lf 12886310976)) (node (lf 56628540153895) (lf 8560226109437932765320) (lf 2056439) (lf 16107044931))))))
set_option maxRecDepth 524288 in
private def p2480165 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28a62538449090212ea15cc2b9054e0232513c255067d2896324833e8e13112c25e46eb881616c437587150e11045e31a81170631288e30586709443182c18b4a1f86ba0e7250ec11308ed286e16d804100860c5250cc0690291285e16d8a158c92096419f4a1381b6048a508c60709f1283e2c884fa941b05541a04a0b81b6220a504c337074d281e24d88ae940b134c2a584f0940718b433b4a018b22078c27d49ff887210d4261447d83fe169c282447788ee180c23e49fd8c620f6c23e49fb8a9a13c236bc6d700fd1ad638586b493f311ac28149458af609b21a1c5b9128a26e219ec3430c160cf2443c617110d27de0e4878e93eb0b2444749f38c3618743e049f185920c221e7c3b1079d27be1a483a293db038444149eb87b611d24f4c4d309e5279e0e482ee93cb043423c49c183ea270227ac1e309a613d2485c319062e043c48549e3806e03b24b8c61712e127862d088a093bf0d9c1b2808c93bb10ec21c87bf0ed620ac3398349111d235615d88d493b70de41bd808c8ceb112c26146738cea17fc33949d988ae11c24ebc2130b8214624eac55709e12546030895093a717bc17649d181e211e24e7c4d309aa171a4e6c1d304aa098a4e5c2550379272615f89c780ce092a4e2c3130495270e389869300091b7e38886de93830d2418449bf81fa04924dec215137701a412546a78e221a9a4dcc62b0b72145a4dbc62b09b6184a46bc32711ad12c623d847d08ba12c24dac32d05f926ce1a387e48de31bc420549b181aa0bb24d7c2c90619236618d8319051223624d6c2d505f526ae30685209353031c09449a781b604a24d2c5ff062d268e1dd8466934301a4200499f899e134443e499d81f203d434d499b839222024c0c3bb1301266607e86290615265e1e985028da70ad4152808c853f0a7c369807e932b03f409146b18d6201fa4c9c3d31323132427f498f80fe1bcc38986ae931b085418b498b83b21e5a4c4c1e7065a0bd24c3c1ed05f526162a584f29307045418d48878c3a1f32376c6ed08151ba620588870dd1260626484e492ff044c23d497d89d217dc233497b8776232a4bcc113063125de1a4831692eb01540944973855e09b24b8c61910b525be089832b063125b606d846692d7036c17749698262090a4b3c55d0bcd10a61e3803308512596106831692c7015409249618c0e193a4afc3c909ed2576078812292b7175c1f785a107a21482135c25904d500c60f4824909e613dc2128031079922660cc889892b3044c18d495789a618c41ed854d0a39223e313888e92ab036c178495385b60d741a0435b80fe0d6c36bc6b50e161b5a4a8c1e90491253e0888478929b128422e84749297043c0464949869e0e2a155c2ab0119251e2dc82150a312516303866e92870ee446548f38c7623ca156c2c1055a02324a0c0a70502023234ac6950dd2102a49fc4c909cd24f638a869692770f842aa83dc92730d0424886769223195c32985830b26244249bc3db11e2183428e486f8c460d3c2d3853110dd24d60498091071d15ae2b3856b09c924ce0bf8491096124c622b846e925f0fc404a83ee925b036c334c2ed0ccf17ec23345e98cd217a4333492b8bde17d433249298b7a0aac2f249278d0a233a48ec253123924963038654924718d418c492187b611fa48fc6eb081524761b7833e9237077c44d487986ea21e248cc67b122f129c3168670920b0d241a7834106c31904323886086bf0d7c1b0417382e60d041a28177120924561b98318922708441b78314922318fc20e490f86d60db4046490d86ba0c62485c2110119242612a8264920f0acc0f1824c920b0a14046490383ae0922480c34705e123fe0ec82fa91fb07b447dc59b09e523e60ec82f491ef18bc1bd831891eb085412448f38b7219ba478c3db0c6211ea28ac5150ced23be2ff834091db077c17a420b8416091a475c20d05ba0c6a474c3690c5e19ba473c4c90a4e13a2472c01911c70ec41d9840091c30b4c17a436186c2023246bc21111ae0d9446fc6050639237610682dd0629236e13f88d982ee023246bc36506292356154808c91a7075417a48d185ae0bd2467c5950ca123362018401083e0f3a465c45708cd2326224868b0bcd231e3168478918b0f6c28e48c385b2230607282f6917f166c32848bd8c16195245dc33106661e6a45cc449080522de33d87da916b156c19881e7049122ce15e85e48d971c2c36548b182fe0552457c07f08161ac438a86ea915b18ec32848ab8c82184a454c4d30a9e1462453c17b01820462452c5a70ba5228e0c8839091431264330489f83fe140244ec1e711370b5417a4899833e023244bc07f00b21abc38986a48d73189c28085f906191a8e03f86a30d7122560db822091270adc1d148918336068c046488f83fe0c22446c3b908cd222e2c881ed09e52226313886e910f1a54382857e8d37001403f86970e2a1ac234cc0050d361a62442c6510b2a1e12441c2c905d9220616482ee90ff031c17d487d800a102c34c87110dd921ee22782bf0bc921e61bb808c90ef0384176487580fe0a84369c6af0e261b4a439c553042a092a438c1b504be106620c801890df07fc28085f9061121b607e847090d7080c2d4850090d311bc2fd830a90cf1f1c29687c890cb2194427852d10a1219629c852710ad218e3e285390f91) (ReplayFast.packedGroup 6 0x2ada498c61b12612b763c9858d0f1d05ce0b9877e95b71dec2cf858b14a52b6630e879895af0d5c1aa86b095ab07245164ad38386139a568c2d306420bd2567c16b02452b060278ac091df1d2c31e863f11dd2b360df822a959708ac010822e959309d43314ac780aa08b2562c2d306420bda561c2fb05fa0b4c19c4ac1832a04a255fc67d0d12213245bc8b70fc92af655d885f0d0a213255dc67b0cf2212255cc42d0866175a55bc59b10a12ad61da83b70c252ace149827704f608ac27185d2956301240158230955f20d433e87d4955b00ac34b86c695571a24343884895530eb41d4846694db18c42a68a6c954f2084342882c954b2a943f286790fc12a9633e868710bd2a8e2cd865495431bec24e4a9f831a05b4091493d88ae116449e8108953b1abc35886db0d2e11641e1846682d3059c0b48664953710cc2188660953316ac3314a97950e1ada492c92509f12a463b58a90952b18f432a4a9383d60bf2548c00d002e00543854a8f844a13a2546c36705592a2e308847e84131b241044a898b4e187c3304a878afa132c2734a858b4a15f42e949d5878a27524fdc3c513f52a0e31e85870ca92a061d383a106ce1b4a53fc1f501e20c7a520c7d7148129f6290882a94f711142f34a7986a20d4c34f4a7788861a8437c4a538f4a294a53ac56f0b8529ce3df8017001a00543944a7183da0bd2537c5170a3a0a2c2e24a6d87b6134c4ab85170516171410d856f036613ca535c3bb09d128e630f8a3894d31a7c36e83d694cf189c0ff852b14cb13242814a638a8229861dd897c94bf165432b4a5d8af6195a52dc0550a8e08c24d5c9ab08fd296622c80f5017128563c487930b26003450a4a57802a1c4a52ac7a50cae194c2c185930c7e294e00b8015001a1c92520c017002a003439041738ca618fc32b859f0b161f5c520801702e5294638685b0949f0b5c3954a4d89320f4423b4a418ca6195c31e863f0b3e003250ac015002e1c024cfc3db0a2e24ee3068474923f0a641c748ef802e005438b489583f607dc4ce480989ee13cc21283cc900b18ac2df8516823b05ec060811c90031fcc410869a847b07d418680f1028208f40a147fd85b609540e9820d037a180418d8317021e0dbc04680630562090a3fcc35d06521fd41ce82a50da6043c3f847f5855e0ccc1ce47f185b60c5418c85ff0c660cfc12a821c8fdb0b8c50a80148fd7192c0a984a1092d1f9e23b84790c620f7a3e8c2cb059a1a623dcc64b0e620d023cfc2db06e6191c19f478380b602b23b2c60511dd1d16164830a8a37146c300851e8e63054c20b4173802a1c82042c08502e51cbe3148a4080331ccc00c472d8e5a1f9a395c7350fa11c5e38b87448e531c7c3dc47218e421e7a392c71d0f051c6e39587648e2b1cc438a47138e5e1c4a388c7370e211c2e38c870a8e031c6c38046ef8e4a1bba393c43712751076394841c8db31c9c36c43b3808a0eca391c04311290f8621b83e087bb10dc1ee43df886e0f7a372c7290dc90f6621783d887af10bc1eb43d5885e0f521ecc3ab07b10f5e1d583d687ab0eac1ea441d8e46107200bc01708390036006841c802b005420e4019900200623f3c7f500311f4640280188e8b1d1400c47b98f7200623cfc7d100311e0e3cf80188ecb1fc400c47158ffa0062389c7f900311c4640480188e171d9400c47018f060062377c7e700311b963f680188db31fac00c4417882e00621d9c3b300310ed61da801887630ec400c43b7876e0062350c6d90d411b3e36c86ce8d531b64354440b8e02102a03fc70100fd001638080048dc71c04372469d8e161a72364c7110d911af638886bc8dbb1c4437146b78e2a247a34bc7150d2d1ace38a86dc8d5b1c5435646af8e261aba205c6ef081501fe35b807e8d5f1abc03f469f8d6601fa002c69f00091a7634e80048d431a84002490b8656242a018c00d00611bae21986ea92730ebc4cf491187622442471c64b127105ce0448172919b238c46649378c6224da435c62710d527262ae89c893af18ac4eb44f58a9e13d2135c58b04d524fe293893e92770ecc49d491d85b62472489c2db122523fe16b88fe920f156448348b580d222d22d9c4330b650f0e1d483c28b6310cc2d8449d8862127224fc431093d11062168440888710b422149cf8876273a51fc373147d250621d894091f30b5c47c43cd87620f32035c03f00d5114621a845088a710d4229411b8082046a08ec041023904660208118912b0a0c44a421f8086087a10ec0430439170e21d85c28437010c10d422180860882231c3b508c5171621d85c489bb0edc26e44b3887212ca257c439095d0f861d983e087bb0ecc1ee45c78876171a1efc3b307bd24ce21c8932914f01044534a4b88960232340c3690d020e92524c5a7148f13242804a458d06129c25f4a438c620f6c28b4a4188ae03f423749a187b6268235ac6b500fd24f6002893d0d7528fe31786470ced1b5e33185d305261b5a51ec4590bf91b5e33085d302de0a6c1acc6d706b1274e06d89d28d2f1a5c0024a3b80b6090a51cc5a70cc528de0ff822c946b14fc2a28850946717442ec85a5053622ba12bc25704c928c61dd83ee91b70eec27540a7814e236a26bc4d7037928be30385188d8717e42734693800a074434987130d85145628a831e945b139c515c5f905dd)) (q (ReplayFast.packedGroup 6 0x2afe2c58ade916f161c56e4805957e22da393c4d9100919263248bcc87c3011439343df808a0f8212bc04507bd076e0ed825697cb20dc0068be4984706dc10e4c218a620a641154b87809e01245c34c1f8bfe19442bd898094d713242948a6a983b039c60dc1e505f130662c5865096230bb417580dd16212e160ff8b8497cb20dc00b80150e211ee60a982e30026002420d87b917ca0d1260bc52f07a62d465a88470982b18042794c13842a18cc5a44a118576284251dc2bb147530461ae82db062d30360f08a3a97c718d40bd48c58aaa18cc10a83db118a147415d82a91819231610a855517c623124a8c55b12a12f8e3078601042a15545f14b498a9e2d22446c4c70bee223427b4c0f838a1bc2606c60f022d0f7602283dc822f277c08b808c80d70294035824898170b6c108836f062d302615d805b049900b6005802d16d600e412684f704fa134c1104a658a522992603c45f022a11fa4cbc5290992265a1dfc3bf10f9301618d8181062d300e32383730cdd3006231861297ff0b7c08d4bfd8082010c18d4bfb84220de418b402f848a00bc1254bf98562016c5fbc1e10499259616e896496332c642384bf580c20f241ff4bf3842a0c6a0bdc0c102f52f8e5f183170496019c4ef49e187b6290c4f0847497e3187c1a885af0cc52fbe0308bed83d20932210c42108a52fae0ea81e50e21234e16b88d297d319045e74be787b610025f2c28504bd2f8e01f804304952f8630f899297bf10ec21c866c97bb15bc2e34bdb80d20932508c067049924462c68911142219420bdc17b02352f6625186450ce12f5e16e821706352f560a1802d028d2dde16e83b28a8315045bb41f38012004c0f940a5848a02941244bd3868e1f8a4c1c2df13052f4626981e903ae0ecc28e4bcf85aa0d0246fc29907150c5646f83148a3f18c42aa83db0a3d2f36320864b15c92f2e142828903792f26322862d15ed23460ee88d091830b6419788c0892f118405e8496971b2e341864bc783920b3406582ee978b119c2fb84e4978707d41214bc189962c525dfc5a70a010c7619982bb0552277c046810f06392ef63158bbc929718cc4a54bbd8b820dac33748f5865623d25ddc09306b52ee6195810f028d2ede0a4817502892ed60708bb3877619a25d8c2150c660cac18b4baf8636184446348f38cf218ac4794bad868e21da5d4c1c5039a1f445d440cf819e0bb25d5c1c50d312ea617680cf0d2d2e9e31d8ba58cf2194a5d1c0e112f52c862a58b208b6b16d426c8a429743134c2c881e309e52e7e0498a23812a17624a0c3690c5e0e841cf8a2312812e76253867f0cd92e6e2dc862b0cda06143374b9987a611b2496c3bb12592e5e16482ea972b0acc2ef4b9383560baa5c8c6fb093d2e3e0fd81f70d352e3611381248307060c08c4b8b837e13da5c2c62701fa0f4c5c24b89894e11d423b860908be04640c08670970f2cb43584b85861a17ec2384b838c4e03f45c0c3d313b12dfe0928b7d819a036434b4b7b965a0c325bcc6b10d3e1a5c3e880cb05d9288e0ba817914452dde1dd8a2a96eb07d42834b73853214ec0e4822a96e32c040df82f096df0d441a988ae96db16ac2d288ae96d700b401b824896d307d42824a5b837e296a1f9c053087e0fca5b3c0b102090fce29783d307e52926292861f0b4e26424c9c5251491188631085a713252d961c885d9032a1102511ca2306312d8e16e8633042e0c7a5b0c34707192d7e51c85f109fd2d761e98504969b2d342784b5b8c7222ba5acc45708d92d5e1a88295071d2d562be86ec96a703c423b4b518bee13fa5a7c4d90c252d3601d83cc81df0f4c27f40eb81d600240774a2b81b628aa5a5c58d0ca2244430384f094b70a6452d4b4989a614725a3c1e713692d1618683090d3a05ac35f810696871a5c37083d4967f0a0c59f4b41839a0bba513c2e1144d2cf63118b3c967f06dc12f42ab857e0aaa59ec2c9069e0c2a59dc3e70bad2ce601b80e8921b0b6c4864a2b839228ac0e484e8966f11242024a4b897e13142558a4a81a701240698128966b17d4331494b8652277c18b83190432252a599c2d3064a0c6a598c2dd05be0ec2597c0fb01ee1a6a596c2cf05a21a5a595c2b7074d086e145821a9653035c0c88974964f045422f88f0964b0a6445143f989820fe425f4b2390220f6c41c4b2189a6222a58fc3a1074e0ad44874b1d8996139258dc96302ca25d258cc5f70a052c5e11581f5062d2c5637684cd0d312a6635b8ad7153222ba589c29106a20e2a4bec3c1039625f2588c1c10d2d2c3e14b8b0d832a0e42585c5a50cc52c261ce81170da52c1e02a83f2960b0b643944ab195620f0a581c42d08661742569c4cd15a52c06269854d09e52bfe55488ae95fb031c4464afb904a1fdc4574af986d2245a57bc45d0c252bd6320865295e7014409449218c622482546c321074e2a341d04af1832a1a7a093ca7f024d2bbe11881ab045d2bb617a81ed0f2929fe53f822e95d70c843e540f3819a03cc09146f18afa138c37886a108b203342334ae98ba6176413c8ae7931e1102572c833002e003400a872a91df18fc31e874b001a23ba571c58d0c9d295e56e8a5695c3013c0c78128942b285456fc5950b3e20ba56ec58d0b3220be4178017001a005400c4a5790a2209c2c98017001a295a55bcadd0b2a) (q (ReplayFast.packedGroup 6 0x10343248099103e05a41a4843b106e0d3c3df8add05b628320d6c9b112aa17ec0d6846700562de4372c29d161910ee21c843b140510ae31a82db12dd05a604c881f087210ec21586e50f7e28fc3f4882701c2285429c843b08721b943df8a3f106e31e43eb838b05da05a42fa85f90cc6173427247e9906e285461c882b14721d2e2fa88768dcb285463c87d707160a5414e8b9714b6220a215cc79068e1f5a04cc09901c210aa21ac29d071d10ae22b8c790fae119c1a3816998f21f5c50a87e9085610e421d888305da0bc41c5838d0f7e17d40d682cd00560a7414a8a3f0d321a7c0b488368133115c206864918f21f5c4198a150fd210ac21c843b069203842338789144e2a8c413809907821b94171833f049e0d1c44182ed05e21efc2fa85f90fa2138c51f86ed106e16942b6409988ae119c1dd880d142a14e441183b90ed6026421b842b086a10e421d801b00c20ffc1fe8555090e20ac3a58b6507060e044d3812302d603f43df8a3f106e0d442d3889718fb02542eb4b659046203421a843707721dac03083fd090e1d2c00d8a150fd210ac21c843b11060bb417887bf0fa2138c51f86f7106e2d9414e8a7898f70a741c84c79904620cc63ac68915e9319635086e698af07946394c49867a0cfc1718154987b0c9c6084c398ed610dc21d863109a6153c28b4be385aa29c244ec32d11392db61938314839f001436281ce9623316c3c4476b81321daa53ec1e705e9296e01387e908560e343a289f10162059434dc1ab0d35284e2358504917b10e421d86170c3a315c41b44ed83220e3a04cc823106602643eb86890ca61904419441581c2266a09dc31717c60c5204cc83301321efc45e8a130f120d2420984ed106e105416d864106820e0c09d87a5086e022421c8a5b103e2b740aa4a5b942a15141a48641067e1fa42158655154615ec130882705f6036456980c7158230f209dc11f06fe088c04582e50275284e50a87bf164a10561a482230e96105432082db0682104c04580890f1205541a380c10f4a0c943f84415869213b441b864105b60cfc1a08a1505320e440c9874b082a104c1a983510692088c3f4842b0116022453c86b102aa004c05780c104be1fc419287a5184e2c444d5cc3905e122f641980990f7e285445e874b1293064448f48bd887610e451f88370c82208c50a85450446172421b891f0f1222f42418487103e203455188270aca18841dd882b0c66145c2638c7509c922f60c38435087212f2276c439087618ec317867682770cec3c487f101e2284a04cc83312921e9463c883710460d3c50a8299071e061c437882b086a10e425e89ab103e296c24384ed013215ec32a88bd0c1604ec17a4099942a0a642a287e9085617642e980990b5616945038c49126113b650a82990a8a088c2e481bf045607d453e8b6d0caa13b42b24a5b83221d2a4d5c61d05fe0dfc1118a1518ca26ac240874b06720b1c4068a5b05e931e6419882318ef18ec4eec67b0ca5252617f883304460b244118949106e19ec31d89dc9293285414c8347129131d62bd8655106531ce07382fc98e303c42394c6f82160c6a631c2d318c531b62f8850092f318d44bc4c6b8d0a31a63208650942b20cc50a8bdf8c8219524eecbdf13b9319e0f689ac98cb10dc21c843b090611dc078830703ea07fc4158631127724ec2904c63864a0bda630c1ff060d317e0f0803304d929f62ff8607086e10ec0fa81ff14f926ae21b84390876223c184830b105607d407889aa96732b4459c8ac498bb044c4864b898c5a2e2262dc32312353166058830c942b104c20a8a151065315e51f87be98ab0b4407a830c97bf18ac5ef49ab8c6226aa629c32d11a531466028c0b011928d651a8774989f1de43b988a50ee9313613e821e989707fc610430f8bea0c22090c121045d0c1e18785ef060d31260b288ae988f129c1ee486d88ae21b2622c5f90bd60c22104c20914f1102e20587070b01310e10789ca98831ebc14c875c987f1dbc14c88488a4b149461f884f0a62214261fc52b0a76215a292c7710eea14943b94c3d87060d445978122917b22f417d4c3b85aa0bda61cc0dd0fa1303e06d8b41181e0bba06cc0d912f930de07b80b8986b031c0df82fc986714f4618c3bb17892c1616b8b04985f199413d8660985b01fc3864a2584a6098a2b9c5731449279622f89e498571ad435f8108985321541a787c4984f071c0e08698984b0ca418c4c0d894e120c25f4c0783b207ac3954bfb9256223a4e5c2e109b6074c4e545978592189c0ff830c8b0b165c2c28ae497a314e42eb4ba18b2a1e5a54cc623153124f61d6893c8ffb00443fe47b9819a1ee2325c00f0c952db621b843b0a351b5e54d86d6953b2aa454e4a9995362a62519cb0314652ba655c8ae893c318c44f04ab38a762aca1dfc3a9077d292e2198b6c90d318a44344a078862281a4ffc9ff14952d463128b50918b0c9c46249518a962e823fec32b0ff923665fe88d8806325440184a598a9e2f42310c5250c410d0e31583428f730b4452c41db8b12076a325c64b0f712fd61588c0c930314a44c04bef8ab62fd25e6c55b17dd2e763178bfa95bf18b45ce497f8c6a25fa4c2c4d3130927ee26989fa93ab163c4ea47eb88be1faa042c0810109260e31a898295bb18d460345b58aa216d2502c58d1409) (ReplayFast.packedGroup 6 0x85408b8a02942b221c1b98b49142a044c45f8b9d0edd28565a4888706e6283630d88bf0eda085419588870c2a2e7450d89650216043c38d8a1517ea1e2a481c8fb0e7522fe45f89030c3a1f2a45fca0d0c3622fc48183291082185462e4a0d80d61d5c481c887161222fa463c00d002e2dca45fc8870c3a01ac45f88c717ce120c39f89150ead231e30d85ef175a1f6245fc8870c3a186c30a8a0d17ce22fc3ec88c70f6922fe30e8a0d117e2f9c3e58615110e240c463c4a70226145646384770c2218241b985149207186c42048bf97ce283444386150c7619ec45f84a70cda17045ff804112052ffe253867b08ee0114481c7e9181922fe5f383470c3622fc481883a917f221c33d863b0c3622fc3c54be797161f6a481c1c9120528360358be70ea201ac30e873f04460b9419d8741110e18543ab837305b623cc18b8a0d0ea92f9e03588871692191c3ab873b172b19ec45f4b4980d61d3a443cb950c2e01ac3ac861b1086221c0898615065224320b4c32b042a05a45a485bf06352e76195821506292e5630b87e5171717bc5d648f7821e23da18ec21506392e260ce819701192dde2a98b9491f7078c47d4b73802a1c5a5b2c34b052a0e2a586c00d002a005c3894a818f1a162c57b4a2f855621ca50ac2150656207c046860f13cf170429049db8fd219d24a0c5dd0156177a481c5ef05d5085e10b851c903f2ff4415881e91d30834481468180ca02320b4c05d0656085418a831b005e2dac053813e822f153c018409980ba2f540a280a7006e090a035c61502d201ac4a086190c3a276c341868116961f1c2538369064e19c433989650c16190c04c81168d03250403589db0c3a05a408f86150d021a0c25389e70f961a0c31d88e88d031a0c30a8a1513e5045e5ce81170b861f5c15d8680944312045864a15842a0da419389e7062a0c5c2558bfe93cf08541b48327144219c24e9c63b0cf619b24d9c5b90aa626ca290c52107c214624d9ca2f15bd25064e989410c3a2d924a0cbd300d605a430b811f1366191c33d8a8113cd01ae0b4861513b6186430e8a1500d61f1c1b4832712ca026442c87158cfa18ec4a04099801e001c38a406b942a187430d89db02d2047c30a88390f8608541b48327062a260c02088c5102201ac04c4b65868e1ed2526c0f114992d2e30c861b107900be30782150a3a00bc2df49e78c3618644f34a8d951a214429e881695f30dcc16d831e951b150c29c8812940708542df8b4893cf18544f9883d1082085431d837305b6279c1a049eb842202324f3c17b063d276e0b48615110e25c410a8c3d0c2e280c3f245bf85be2dda0b4c61702d216fc3bc861b0c3a1db43af836913ce1a0c32389168b7f279c0b486150b7e2be434186190c36187454687cb10b221041b484a7122e18244f589da951b1874341863b151a129c48b836906da0dac3e2871f0a821f5c04687bb08962c7e24084c2951b186c2f78a8d10752c361ed8b8895f305a44f385bf0c2e17bc42a8a8d839225aa2dfcb0d0c8e1a0c30e861b15f21a0c54685bf11d30d8c48b45bf8d06186c30c861513e620f41b488e917b216fc5884af98f962be44204b11801a005400b871a961b185c43086890c8222fc3cb49e793ce05a44258b098cfa18ec3294af7802a003400b872c95bb005400b800d0e292a362cc88ac887316e456f416982d2285421c861b0eda18743af8777122b18ec33d8a8082d3285421c811f05ca0cec50180db02d21f4c30e87b50c2a258c078878985b624520b4c61b0fb2120430a84a70c321f7c1ed84750c1a036c3c487dd0a9a05a24f5c48113d52a061b9891694b72a8c3be4a2b8cf619fc42e4a1594061f6a506c1f516e5280e2f78347136127de2a889b88b6b191c2da45ed802e1bba2dac2db0c2510ee2a48545102d10e630b87e50ef2279c21d85ed10c2185c4b88439157a217c2a588988877185c3f288610c2e186c421848112e20f6c44386150c8210e442f843b0b6a0ee442a853f145516d62da8737140a134c4ea83c917ca2cc457b49e78c2e21324efc5bd0119276e3bb89db103117b62f6881a9283250447449db8a82214a2f6c7790a82215204cc5ed01322112442c885103125be0fa894b86920c52488c9f70eb5243e171872c8307060c23a490b85320e42044c08918a1231604488c491ab022446a431d81120c7246cc0891221045e0448116917b022458f489981122d2a448c08912950aae04482aa90f30224584487781122a3241bc08915010036044800c802b022400a47ed81121fb2369c0890da51ff604487fc802f022400b47f981121fe2419c08913bd029e04480a6905702244ed4827811221e2411c089121d207e044890a8573022415c480d81122362258c08909610ab604482ac8fd3022444c47d7811222421afc08906bd0236044808c8f7f01841e38be6879716740f783cb09f501ae2a784d314b200c403547a589a62a0c53747898bde279a3b5c53b09cd10ee2a8844907f510e61a38b24886f2adc3ca859110b9104e41d859b0f15103616d831a82d317b42f780db12da0bbc1dc8b8a81330eec4b64089917a0222045c2d31311022663c80990f4a05a4419876b0826022c044840d0c920b54329878903be26b421b837d068202f40aa4437906619ec411416996221daa04ccc790fae10dc20980890872)))) (q (q (ReplayFast.packedGroup 6 0x59643787ca812f059404b48b9842208cc2f285e70b06171a3fec631133d1b2e46181e48d1b0f7c45c467589920f4c22b82ff0bfa19d45328bf105961afc36582048cb717c432d896e8ceb115c17f896f0bfa276424d897087f3121c33a4143890e1fa40a18149021e00fa17cc60709b6307455a41459136230c645412b913619540df857b127d010e27e865900820f7c16988531032121c0348145117221742d389930bd207d424c8043183a0be40ea872a8087121c03488b90d1a051439a80e700861cac0ea87fd07f22d24095404185a6120c31a8113190201044758c8680830b4c2418635022632044bf804111d6039c07283b48cb7196c27f48b98aba22e266dc483143933660ee81f1003131c61d583af09fd14be22b8b98817f22ac44d8c3b017e00dc1da425b87a6169c29785d709fe10fc26788ae825f31c429983d30cbe2d42096c757187619045f48037067e02f40da87168257286c16980e701ca1cac106896511ba1804097810f025604b40de824304b60aac162868d01561312645c1e719152636319898c83cb33640ef81d503ca1c0266cc75b03d60764385427584ea21d266bc1950d611a3e3c6837f0cb21a3a558c6a500b11b7e36f8ab099ab316c39d4cd3844e04a2668c7cb06461dda667c0350799273e2c8888b0bc2099412989ce999b16442f34ccb8c662162664c31f0c6618d441e40b5816a17f2564cac910e923be477859f0e75331e13b8500998b167c52046a98d521be2661c58b04b209922b6cb5b115e292c265856c962f167c32a40b186920e0458b4097804e1d14058809698e7039c0f882fc97d70cc446988c317d631cc388469b81ca039c388409787160e344f8809704e21a6a660ccb30f1932fe0c58ba896bf169c5af4cb98f520cc465c4cbd85b2039417c4cbb91861cb265cc2d511a6230c60e872c98af0cc462b4cb78a7a15aa65ac58b04b209ac13282b100e92ea6358869f1752253a0beca27068a2f2c0be837c9967077c17e45ad8b5a15b24c8c527132132c60718b4098af234c4618c570e4132be198891a995b10cc21885e8944b0a8c512472986620b5446982f7183a03943944b7396e60bf2466c0e1110116be1a78535119a16ba652c33f194a0d12528c30b061231841c7810303f601fc14c8a50877f08941df4cab879213ea644c5a7191132a65258b5b0cc5329e52585e8994b05f40aa4ca3836a1ca2549c0e7152532860888476993f07fc29a85050d722d4e1e88b52993b07fc5234c9b84e209d464ccb350611261e16a859b130e242407280e70e1524260ec8908992f0bec07280e70e51274630289d0991b072c64643bf8bea17e416782d10d86198c2748567077d2746163861113a20c2a02bcacb00ad24ee1ed89fd01e224ea64ac1eb0e2524ee3188307061607d42fa892b0cc612642d0893a94db0f6c318854d09a629b410d8be698cb1e34347c68f1095318614b8193071d23f62a684d311f91a3e320868e97f731941eb49f98cc617d42f88639061613a408083c110f9086e28e85170366086a466c1ff0a6a2fec6308c4513f122ae16a88aa8b5f0d3c0ff888f17f6318444482cf05a205b42d781070d761afc46686969927166c6344c9186120c2c0808b8e991f16840fa851a991b0f042744c8b83e2077438548cd8d6a0a5c56540438656051420088cd065622d447483c900860ec2644c5010be22a2253ec2d3065629f20a2c0e50216051247ac2150c66153c52c88f4966301a4195855b11d2100c20083c911ca2cc4085814701522032020c04100861032638c53307a625be638896e990f039407383b2990b05ac2374c838926118a50ac0cf1429320631a8113028a050c051880c836f0b6c0db45bf8c2216fc4bf4c7f83a6090c15182b1011931e61a387a698bb08441214c5183aa07943964c3d8d2e1b1c1024c3981ca039c38d496f88da17cc2fb866512de140a617c7fd0f1527ae50d89eb0629308e2f8865b0a010a0e1418c22820b1afc0824c0d868e033c50a8a69962629a20dbc1b7175d1a061b7831505060cfa01fc03f0d012f9e2c6855709e506de18f81b7067d2f5e1a3877a975f0c7c19f828304392e2e07280e70e412dce0f5872c969703c449849cb86560854319877b13960b6c2068bfd0112042c5fa87249693029c12149778656085431980690aaa23d412581bf051e0bac1c582c712ed29a65228391071a0a5c53c4a458316064c34f4a15984e253a067c2cd019d28360e48a038c822114371caa30f191b3637186cc93b70d1c3d449b38996159c27349ab885e29a24b8c2cd0209253e4d582ea922b1a7c53c8291071d1a3e32986550b2a1a3a45fc63317ad1bae047808c8c2b30bc37586608a2b18cc10c836f063d085e31e8b4e80d7136c10b40458a2a186442389710c2a01ac3a98b4b090618743e38113094e11dc12b8859094e044c24184790c1211dc022867b13a6245c14689db1055221e0e286968a2b18740358887140614544f9873f090622fc0d08a448513120c25385b90aa619fc21c89b310f619cc3048289129e023245fc61d0a2a2e2c3da45159406221c30a8515042a283425388bf02260cac2418bae917f01ac3ab8a03141a24544434515940622fc443861b00d6185439c876d0226129c2418514941b221c1b9806b0c3628343a64a03942a18743e141178c1e) (q (ReplayFast.packedGroup 6 0xbb42fa8a390cc616842e685cf00421e020e8c0630485008607082ed05960bc41c6818b07160a5414e822300fe291436288a903a2008455187f7109e253c4bb83f5102522a64cf8af08f031e043c88ba9042a18cc454878e94b7088c20587fa907b2a8c3d547fb8f3a1ca66568ca88d971b2c1a3872918821af2394c40b05321af2365c0030c8232b41c582990ec61d6c2058c4115e22a8c3b8440b864a1b2c44d412f88161ce409783470d93335439e412f8e721d241c5838d053a0a540c5873b0d3e04bc62d873c8d7b056c1c74205859a0bb2096c34f000604b439f82050e521e641a38aad068e0d3c32087b70f7a0d4c1a886591752296c6144205869e1edc3de873f06921d7c60687990efa190416a833f144e325c320815384c21952096c12d02a60d1c1a482db0d7a10ac556834902a60cac4c6834701c20bb42fa8a9b0596088c1a8834f14f21b241028ac30a5a1fec41e894f11952b0e07082ed0bf22b0c4a788cb177e20f2561c3ab0a061fea35ec0e1068e000c17685f515362ab412d46678a8a08ba12dc34701c20bc4320835306a2096c3b18ba90ee22a8c3ad425b8c8230340e484090f022a8c57d4153868e2ab43a4834714f204be3a180e105da253c333412d8006054c1a9835106921a3c16d812d065610ac50d898d02ca1e743d187a70f5a04bc14e825b0f42121c384877a825f14b43d1879d06a60d4435e8381070a04ba35ec6af0de6169c12d81438882175a097c35306a21e8c35886ad14f21af41a48a1b05b619041a7868f0ef624741a0814b004a031c5b38143025e1e82012c8cb02c20094036412d85b61cf4191812c82a70d24001864105b6054c206871d18822b0c047877b142e24745138341011a053c0a88725162e0032561c34902a60d4c1a8840d0eba1514320877b10e31e8c3ce8aa3115e2a143d5440d85b619045f4832518c60cfc4618a1b1136039c0da841702aa021c08787f110e1054e16d864106920dfc39c873d17d20cfc39d8a17123a103404786550b3e09844638ac302a6054407480070119103614c83530a8a1d0c3208655149610325a9c6b50dfe2d6c24e8a4b0cc104b6096889a967b174c59dc57b0ca92ab614e819307211c26034832b05b6190448e83410fd2050c5dc80bd02aa02342488708929f253c4b882ec800721740208003155a2cce0c88b60955b20c4401835106a60be2206c57b0ba506b606d81ac85f3036c0c88347134e0bb44aa80211675000e020885d1062200c00187b105f210343e58939886a06443a58b5701fa03e435a86ff093a329a206c00300820b4c191840d10b2085431988bf06351036001885d00820be441885a70a5a28e42f48c2303ea103404b8840881b0c8c31a840d117f03c43a5c19101ae048a17cc223069e334448d8794812f064406b88cb024604a407b846b004624e427f404190ba000c1bf80410f622f4c556883110060be43e58b3d071a220c04b8b9685f320c4556804310b21d5c401868f065608541c68977030e0be41ee8c1315e2214a17cc4830226260c45f8bd50e55010e2d3874b0cc50106001885d155a1d5c34780410f962ccc2d3852d16be198c2f485f509320c2c235884109062d4a020c00310ba1d5c556837f0d1e2ccc198804105f217a433188410a5a196c61183d303ea206445a8042975f1b745224b49947217a45af85f5061611ac24e4b3390b21e540ef833118860bf4290c0e701ca1caa17cc2d306621cd42d085a710b208543198b330a42042c17c4aad8eae200c111837f06920d3c3e582db08560cac420898d10b205943d88bd30a5a169c1a8834f01c22ab20b2c32b044605924f4c54f13d11fee3a18bb10ff52cee1658b48955b115c17682f10bf20b2c1668501040a2ab42334aed953e2bfa21ac195086926a607889d890df18cc18b41658d962382001c003024f1ddc048c83110063032001c1650eee217414c809109da151414c87b110b220c44018349069e0d441a987cb05aa18cc592838301a6049c027805510321c1442984d30a9a214c41880d7153a048c3ca800303da30ac4a184f68e0b0a642a283490706049c0278a8516dd02463bb885d0f6205943ab809108170a64058c38f02b60e2a048c545053221641a4834f06a20d4c3e582d5064a18cc0588319062e0e44078811303ea2104117893113b2024432f8b3b135502c61698633064a23840df80b082cb059426f886f0eee200c418885d0f6214c414c85a70ba6264c31c840a8b031c142c049938b4e14c414c85d7023e0dfc51c8bf106a624fc4b781bf164a0e0c4d48ac290df05943bb885d0eae1ec443787cb05a60c94576416582ca13f42928777100620c4429885d0532169c06c8993150a175c2e981fd03f21bb435b86f10d323084079896e8c430b4c5d7817b179d0596310877702ca2172310c4fd0a4a1584347877710a621743ab87b10532169c16983251326175c0fa843d0c4221044acc63512b1188652483d108ae188440c848707f60ee44738c3508cd31ee27988090b3a16240064b5396be2d4c18546c78d6e1b1c1034c21831a335a5a4c7d116f2299463d4af187160e3414e8295197d221644287850c7a18fc57385ed802a00342f64ae78b3e195a532c18d15e1267e1d483af09c925fe02a822e92e300ac3e8496f8a620a64610823103fa24fe027805515cd) (ReplayFast.packedGroup 6 0x15b40a886ea822b0c8c363863505ea0bdc4698a1b022a00dc55a41bb8aee06ec26e412b8c820b5419f8be90646149417a82f711a6286c01b80bd0831025e01080d71552025c1a78cad1271025e01080d7155206445ab81710d7a025c656843502561f1c2d385aa812f1af404b84690042185c3a580f101ae2aa40c8812916ae0b542e4834906a61b1c3de88670f8e169c36f85d7012a2d4a36fc3530c2e008406b8aa903222d5c14e8b528d8f0c8c49146bd812e00843a580f101ae2aa40c88b5702e2190405b875f0ed21dcc31a85a7036e0d2421a85ab947217a454f8b5a812f00843a581710b56025c09585c910ce1f1c3e089bd0b4e11ac2f4412b8c820b5462d83230f220bd409581e70f1d025e010874b016e1db407d80968b5700843a580f10322035c0948b5702e2190416a834906a62fa419f814b012e16ac14e838102c2007432a806d0ae61aac29287bd0d5d16ae1a9809702e219041a480210e9603c432a864105aa0cfc2e4857b0ae6149443388a50f8d149662d8323167e0c5204bc6170042035c554819116ae05c432080b70b9219643b4876d0ee6169c2968655012e15ec5448c4f053a2d6a28fc1df135913b63118b35133105f62408256816f05c4010811f06fe088c14c80b7067213b41a4834f17d20b54320889b18760cfc01b80bd194502de30b80b71292008205bc17d0c660b4c29284690a8a0a640108ab906a20d4c17f80d7164a2ca43a58ae115521c1428f80b7185514961a4817117d205f4319835106a60b4c0108299023e05ec18f81f50a8a08ac0df82fb045e2ae40638055009e2aa435786f3028616945b740c38186320a1c3c0d70e962b8411581c3165d073e0068017156905f60b8864104460d240be8635036e03c43a5802082fb088c1a4817105a6190419f828317d2008414c811f02f605f40e784df0a8a2ae41c38cc908ae035c28fcac108ce1b7c53c43878a8a0a640108ab906a20d4c16982230b4e31c42eb899312de2d6c0df887f1581073e0be8349044605c41698641067e0a0c010811f17d205ec1a883530532172429281cf105233244278a8501ae115c5608aed135611b20e7c35106a6008414c82230b4e31c455c899316b6035c560417d965200820b8c5c902c7185c00140218c2e0082096c0e1068e220a021c5ab03f63262010c5c9025a058c1a388df0b9204b4656834701c200842e4812d0006010c441877d0f6e1d7c3e38af10d961f120b1c9870042172409681630d7a1724001865906fe0a3c14a82990e161ce439d817101a2037c0be87990f3a1b1c49586650bd20c242f885cd09ce06ac0e741718b92000c14782990e760dfc32c87390e160e1c14a815702fa1e643ae879d0d8e24ac2f48171061216842d385cd020607d43d68c310a3e31e239dc6410ff62a5c41e877a8a3f147c3d0417d8c82196454b875f0ec61d6c36386650bd217c42d385cd0ee6139c0df817c8d8f32b40b6830b060e17d416786631472169436347398a5a14e439c87810eb91ce63208a970eb61dcc3b881ed02f9058e4c3816302b62d5a0b1c5c900061cf439d80210e7e1904096868f0d7a0a3c14e82990e721d0c0ef8163135a330c0638aa30caa1d442bd859f0a72231c61887470ea61d3424d810312611d4e3f584a108ba120408c88f108ee1d4c1e889bc8d7b17244c3812d0d7909ae13580331395261e01085c9025a0e2c1c6829d052a062c38587428f031e043bd47fb8eba1d6c4c387708e170a5414e870b0ff62a5e16a878986621e2448d88c311a61c02385ccad0b92000c14c8295053a0a3c320865906fe1d7c3ae87630eb61ac435189870e061dc429c8b490ee605f40df8a9682fb0b544d680e501ce1c2c12a84db02f92d262d38b488e87172409687430e511b2e2a786ca8f03148c29685390f01010e2e4812d008500862e4802095e30d1c578496f885a25ba45cc627193d14a62948c1e846f08dc45c4b05885a24fa46dc53d11b505a6319816881130b6c044452b8c4e14aa40fc62f103d265e2aa899695f31a1c44c4ac38c52324249dc6231275253e1d4894e9173085445c4a8d89062ffa43cca1b10f12216342888494b71a1457a49f18c3e32224e5c411196926f630f8b5e875f0ebc5e04099800e0262144c62d051105a62a7816881132ff404449af8c4a305a016c1e90059238619288e08a5714ac64e49a1802231fa340c2db0d01207e195881e863b18cc18e402f8c0a00ba4cbc48513411efe2aa87be920701144d743f9833e0fe2454c325118514be312852e90cb18944cb47898662307208bc605022d16d631785b48e8b01143a246c9808a27c228ac2db0a291b163178af88b0b18bc3c4406b8c6601aa21bc4df086d05162ca8584825f0b4c5824021804205141a3812f04461b24205852d13961eb2097c12f0a8a102c3ae4145804204b400181450d8a0e2c2a1852d0a46190414788a915460cac2918865137a2a32454c28f06561e444de87848f031eac3d686cb89a623ea362c5230a5a14e43a9875109a6240a0a2c12f0a8a14b429c85430ee61dc43b381450eba03843ad859b16e105161928144825f151439c4021825a1a3c09786cb044600841a3840b13961eb42d38b5f0bd20f4424c8cdb0f4e126c0ad838f16ae0a7452d4021800604b409786cb0c8232b41c5838d053a0a540c58a5b01c2))) (q (ReplayFast.packedGroup 6 0x1fe039868f0d1a1f2a002c68f01d6049c30b853f195a0094630868d0b9a001433185e90bea17c431c830b061232340b681fb0d6a01fc37f8707093a2b0c2bf899e800b097c30b853f18c232b401285f50be218e41858309191a07ec0fb85b10e1e1c34351818b01fe0e3c0028225075213a212fc617077e0094332849904be1c143ff84090dbd1c163428885090e112425d46df90ae19d441f84871275102630b853f0cca3184656802508ae126c0ad838f052201fc358870d0b62132c6468b2d0bf9097e29f8c61195a0094589838d03161ad403f86b10dfe1c342d8840909961274646825e8d1b00940b8465f8d0a297a2e6c6170b5e0eac53341278c2e010465688030f9616bc09383bf1032121c22486170a7e21641df88190aa2200c65685cd0bea18e4185830902b603c40fa81f7071e24dc112884114a227e22e6c6170a7e21641df88190aa2200c6308cad004a198c33285a109321ff4420849b02b624541c786dd051e0a441eb85e100fe27642bd870d02022b4c2d88699078215aa1dfc6170a7e318401283bb01620a441df85f50be22a3c18443bf8c2e14fc65686630cca15ac2d8870f0d4605b418583bf060d049e30b8cad10061f2c2d78c6100820094589838d024e061c0c5881900fe121c224870d097a126433285e90c7216c212fcb2d1585049e30b838b195a200c3e585af04bd03ae01287550d1e296c3ab40738c2e03ac03980250122049c41285cd0f5603841a382ed07160e342fa819303162b222e6c0eb00e6102c093c8250fee30343d5878f05a60c9447c82f511863252039c0730d1e296c09342e9877614f446d82e917891036070890084bf0a441dd8c610a7e00941c68a6903161b7410483d90b9a0fba104c15912f5049e048802501d632b409387af041200943ba87af195a03841a3838b071a1b7c1768193031625dc2fa865f10ad08263ff8c0c824f009416983250f260bd40f588c30d1903ae039868f004a03aa039c7570d1e214c30b804105b601cc07083471766206439a88311006121c60687770412157412f407380e61ec2048c091069e1a3c012812702e3296c3e441278d1e0d240488127081a009416d87050fee209442887ab02e2204c1048c0d0ee105c630b88250fee0b6c1a480e1068e303417687710bf20cac215898d107605c442747058d1e0d240488127081a1c1416d802506921c2c07083470e120824178868514be2442384c4870ffe20b4606877506561e4c50d87088e170d2420680250dd51c16012868f0e0a0d1c375c6eb0f5d1c16320868f0dbe1bac0708bb3124e1e12375c68514a91b7e0128675176a1eba206c325143630ec5f4840d1152234c07387310256043c0aa4127804a024434780eb94b61d52048c68f0dbe02443ab834f0f96185c02083490f620b6c10481268123214c1a787cb0dbe1d5c1a486eb05b620643d880910eee0cac215898d108203ac42c461595361adc55086148dd70b6c293853f0a7a20545d887668dbf0d3c363c0730f951af6169832512f10806184830b040608044ce46a583be0ce2346c01903b21e4a340c371057119d601288168cbf28e45f888748cb729fc09245cd8d5e1bcc22145ab899e13fa276c0fd09da323c18342f98c822a8a12fc32b06e20dbc15587e9011a018c4e28146842f134c2a5898509e201ac01dc03b07610826243832b00d210ac4c6868c82e30d241e989d90a5e03c432f8b750629041634e810481f70d4410440eb87a6011432d867480e71d5c3ca88e11152301a02cc633042a0c7a012c1710c82025c010819101ae03ec111861716ae04a45548025086a0e3c5998cad0f021dec0398a9f0cca17a42f986390b9a119c34a80230d4a2a8c02c8c310f5501ce06b8aa90e51009601080d70c2e2aa40c88b5706a600941a381ad05da17d454d402586a60d3c1a480210322035c094804716ae03ec04b811f01d605c4320871d0f320b6c0128381067e0d043c0877b04a6096412a8871011e014404687a1029e05443928a5303c20f1c039803c804b025c1a7879905b61e8c1a98349004206445ab80d702e219041c8829d0d621ab41a0814b004a1b7a07dc0210322025c07d8b33123e1d7207dc021012e035c0c881710c82047c1bf8349069e0d4c1a8833b02462aa407880fb0eba1da417c40fb92160d1c3cc877b0d021fc205bc3231319025e04b81710c820b5430b80210d1e02dc2e4819101ae1d2c5ab8aa901e2085c6568435071e24e414780fb04be13743be87c10d96077c3e28863198619542bd859f186229cc3dd84a10aed1376191863317e5097e320875b0eda19542c5825e81f703ec39442178042185c3a580f101ae2aa40c8812916ae025c0b8864105aa1a3c1a4834f06a62fa419f821702561c7c3de84dd0f821df41298b53011e014404687bb02fe15de24089fc89bb0d3c0b880210e9603c41a4821702561ef432082d5067e093c5f4814b06a6035c554819102522d5c04b86550af6137414e83810d621ab401244dd8f7a17243be86cb0f8a218c511856c842f05c41a48be90c820b5419f8353069e00843a580f103222d5c06b80970d1e02dc3af851516c618cc10b875b142e097e32a8aa30af6167c3b88a910a722f141dd84a108ba24843b342178e321da412780d71552190416a80c3042e22ac12f84d30caa167c3b8857b1522) (q (ReplayFast.packedGroup 6 0x1ec416a83510cfe170c2bb88190a86175c1f6846708aa184c287847e835f129c42541218692245c425406d80da04840d787a900da04840d7829d0f3218bc3d18641069219ec5ec86710cde12641f283eb0f5d0f9630d845701ae32140c886e502e2228c139812911960f94011890b112d0fae33d85b707d6294a14ec42900d906be23181af18ee06443c68c5b053906be317864108d20d2463b8abb0ce219bc24c884911e616f45a582d306320c7c19181ae88c72bd433d84290f8510762ba82870b850e1e20e8386835f087400981b90c26123c231412180da0d243d884910c5e06bc3a582d305fe03c418c831f19a207d414c890b0a8a0482257c5a10b72291c42c41af8c8e2174248861b0e6a115c1a4884b05a618bc23481af1456020c338866f17b212642dc846f01e20c6418f8323043a06e40098c0089231f2c214c0fd0e950fae2c988ac870f00540e743539576194a036c647069201b43d880b78f4e24643d4406d86a602dc0368839016e0644323834905aa045414ec90b0edd01b60c88353070e0d245f4814b016e035c41087c306960d341c8829d0e9604a40b0801d803a01b21c3c84b016f191c1a483e90c5a245c25383870cf619dc16a85c9067e15d414385c3016e2c943bb43e993ba21021c3c0d70692191c48b867b094e047c16a8341114e17243168677067e15d414385c30aee1f2c40c8191069a0d2c41883910252048c14e804b00d90d4e1a4835110920d241a88647174a212a1a8c6471456245c4208ba7107d05fe0bf8491095d0a46218825a80b30b6c02c8290861f05bc642416782ce2b3a150c16b02de24c2148c33b0b0909d6283850107d20f52059c0b30bf9033640e80cc84b710bc5ac881c835f19fc338866f0956277a0b8c61b16b1054e24888b0829b25742c240fb8c5e28fc47188b0819b1fbc45740b58aea2cfa03bc07704f617542e983eb088102ce2f581af061902464b8895480e70ebc274400380e6000c012819101ae0e341c8812910620d4c1a8809310ea000c0c880d7071a0d4c039883106a20e4409480930e96034c036c6af0d561ad4360806d02c202cc0a64073816a02441118003004a064406b838d072204a41a9835101260a8443a86d500e61e8a05ac09100061a3c01281910e960e340788349069e04ac0b84091816a0244001819101ae0e341c88129012603343ae876904b5033606b81910252000c1c8822912aa1dea05ac0910c82000c347819101ae0e341c881290126249c012882d04b61eba048c68f004a024452d879281231904001868f004a249c4168775161e2c4c0c880d7071a034c1a4835317d21ac40a586ad00da0582001c68f004a16c40c880d70e96000c3208091016a1e4c3428652816b088c0948617124e316c41687c9069e03e41c7893510ea09d4138830e812316c400180910d1e009416a864114b6214441687930eea28d41488349016a054c19f40b5823e0dfc00185b111360ce417f82d505f600943478a5b0f2619041a4835306a22fa408f80bd01d2006c0a580030c2e035c55481910e9602443478025124e21444168775146a2b0448a8b5b019a1952001c74b01e2035c55481910b620244418885305aa03ec3bb800301a62b0429f8387037e0d241a7835306a20e0411587cb16b607d405a831f03f2332a07dc7950122214c41880d71552064409485b1004a088c07d838f126a09d42f9863908ce1a541dd83c1156109d630b866304ea199207dc223069e334448d40038f2a024442988310c2e000c06b8aa903221d2c2d8868f004a047c3bb8b2901a62b0429f881908920e1c1a4834f06a60d4453c80fb0f962d6c0a58a17135a02f40748429019b2aa42bd8ad30d3224f4066442980661cd413684290572054457243878122214c29f88310523035c5548191025200941c7822905220e1c2f886390dd2139a1c3c6170a7e2b04331866513662bb207dc6170eee2ca440c809110a614fc06b8ac10322034c2d882d50f2a20c4001874b01e22aa43478349069e0d4c1a88381179e1d9419e87cb16b6181c304825304aa0c7c0fa821d070e1544420848113c102d61a983510d6229e41a7861716fa03ec34c81230992116405a4275953e09d2066c0b5153617e42fb84cb09920ebc30a80cd186d16c63478025068e1bac12f40918122097c30b8091000600942d8819101ae04a421b87770f2a011c2ac81e70566246c590824704ca0c8c39145b18c2e0244001868f004a19641bf811f04461d2c5948735086e1e540788819164207b45f184490aae17344e78c150b620ce22e6c60713aa19222d8c681036d024626f8025012116be3bb87950ab216440f182b304da283c213c427199d15fe53d8409969a13ca020c025000a01041d4c4df01232adc5ef407f8b1a31aa020c00500fe20c440187770f2a010460687b08083200c418861700822c8442c85af0d8d01fe30b804101d600143ca809100fe1ec2048c55903c6283c1dc80e10cd101fe1988be280e703844a78668800b009400288510d1e1e3c32f8852800b0ea40488073000a03ac012868f00fe0d1c32084090d0a15fc54b8a548aff249c3ad44098eea049e54b87ae80ff01fc0488073000a009409343bf81ce30ea1d4c07f012201cc00280eb004a1ddc3ca8127195e097e1a387b0824f32b430b838b071a064c0c58c9b10e9) (ReplayFast.packedGroup 6 0x1dba08ac2db068204540bd812a80b7064402c805b0296276a02dc01d071e0a3c08f837f0046052c0a6878d0096031c00e891f05aa19043e1876f03be330c3a5812901e203f402388390c5a054457b84ad1792117402d81af08fe12341ed83f7048e06e411041518b3e2f7a0a6c14b004619043c681951091052e63b8022812314e40da404b98761a944d640238c8e01641bf8bd3003a047c3d8819101ae1e54011804b0eee247c42e829d1095012e3d883230299008e02c837f17a61e5406b81910f62200c418801d023e1f2c30e802306721ddc5f1891f10a6217429f80d915c21d2c44a80fd095e210456f884a8047212c02c837f17a61ec43ca81df04461f2c30e80d70322200c418801d012210d41c7874b02520a3c14a80f101f203d407e80470d62210431684a702a2008c5968697112e0a0c18481ab14c2214a011c0d70096008c40c84670aee052a141c80310622cb4184820103ea0a0c42c40918f961d2c42e80fd0122210214ec373144e18bc33f89170cde16e431042838a9e091a0a8c52d0a86054442c41b58bb2187461981b5178909d60e38880836b2ba41e0844106122cb437a41af86ea0cfc1438676835b0aac159800f000e004438041958cf2233a0c6c0db181e2f1202dc45d095a11e201ec05b03c200f20bec91b0f2d0586226896682a315dc40c405983220162048c6470872216456f85a1012205442fc861d0a661404181874a8123200c41880d7032200740488151817a2062048c61d0121052e22a814b02fa11e2048c0910251052e22a88bf08fd048657b85831091042645b8a570b062142061c06707fd02f633f8a28816f19fc22484a7163d0246028804b040101b61b9831680b30e3400ec01d07060e0405b800300b221843208349054201b406b83470e96195409488cb0f661e5c07880fd157a0b542bd859b0b161f3419f88550a4a14e43bc85d915662c1200ec059000600743d980c30af60244036401d8322016400188610c82195400e80bd0ef2316c3cb40b780b2000c08487b300da030c2bd83470123036c0018059100e218441a82ed141619a404880b70dee299455e838500ed042608483830702000c02c8861018615ec3208737106a0d2406b879717d20b5419f8573154616542cf825310aa217c5f2853902a2048c046816b011e30c42ec85d3088209ec4c741098006016443080c3108619041a48191017a1de400e82d30229007606b819100b2000c430883506921f341a5834d07222fa40a5874b02520584049801c818701640018bdf10c102f64858ba110bd01b602c800315ea218202cc19100b20d1c0368059141602dc05ac42f086205c2036c06d0c82016406d8349023e02d41c180bd0cf6246450582ed0f820b1c3178bd90cde0cfc1a0857502f62c4418f8ae7167d02f61a4806d000602d41c28383032a063402c80db008a1fcc41082ed0bf217ec16482cb059a25b41ad8955077200ac048827b04ee06fc34e86a10dee1afc3738109024a09d442388f3109201dc2bd84e3124a211205ac05905ca02d463c80b5103a016450580b6816b016405a834705fe0d2403686411232208402c80b781b6000c05e40b5869201b4320891900b21f0c1a38a0b00b101b6323805906fe01b417f8bd3016a011422b830f032220c400188a304e602da05ac0b5109502f61c8827302ce02de5dd89a6816b210431782ff100620c402c80db0692245c2538a2b0cee0bb42d085fb05960b344b6895502ce024401581ad0dee1a5c4e1827300ee1aec36d84e302120f0c092854307da175a036c05901b60dfc3e582c917a60bb202cc0b500da016416d84290f310166036877b016a11a4090864106920dfc08f833f06820964129817b0e9603f43d487990cf6295431780590b8619ba036c121016a01b41a4838308d2190408f89dd0916035c3a58be901fa1e34465812901e2030c3e18c5b144e0ee402386c50b6a18bc3b786210a162ca42898401102102d60908641069202dc16a8349024206bc41c80b5069201b40908641022a0a7431782ff00060d240d7864107060e04410876f01ae15143c6812302ce034c560897501e20d6c40881b704ee23f4115884503862acc49e8466816b0d2409081af10720d2409081af0f8601b40908349035e0e0405a8383053a18b41a68be902961ee455c86410ca619e419f837f023e1e3414183390ede0bdc05e81b485072fa40ef82fb017a054c33b85a1167902d631683490c82194c33c8be9067e148c14e852d0a8614e414180b504b2094c0ef82fb017a054c33b85c30d96211205ac7850f221e3c1ed895709a602d428b429d8c820d4a141c52d0a8a150c29c87730ece1dc447e875a836b0b541bf811f0446034c19c82f71136031c01b81bf036a2aa45608019171e151411541af8c8224641f441218c8e04843d8806d109611a41c1834901ae1d2c465812901e203f416a833f06820ee402387cb018618bc18c831f19a20c8c1418b291032184c28885130a1619dc33784b707fd0486323806d108204843ca83490f620b5419f825304b2035c316838307020dfc1f281150eee0a7434881af0cee16e44ae81b6853b1ec416a88410c5a0d442538545024603c414e865a87cb01b442081210f2a0d243d882d5067e094c12c834101ae0e0c1c0811f114e04a40d7884b053b210431686770b42))))) (q (q (q (ReplayFast.packedGroup 6 0x4c4214413d87760ccc121804700c60fc41af83d1073a0d0409e893308ee2e8c41c4743837e233239fc3330e7b15fc608473b8a721ce642287378d961e3207dc84b01f6280a0ddc08f011905fe19586e881f703ec001874f01c20d1c20689ed176606fc0e487c310221dbc195821507ed03ee425868f109a19e439b884b0d1e1904426812d0f8618bc16d83730f3e0d0420e81bb0cee184c0bf845f01f51cde17c878c87cb0ad41f281970da5006607388c100311cd6009825519491cce2bf831e88530d7c3fa4007800e10a215dc007057512be00384ae8267001c09942b5800e0ad2239c00708e506460038190875b001c1d64323800e0c8a01dc00700750f9600383e4839f001c0e74217800e085a05fc007017d1cc60038b308e2b001c38a431d800e0c72394c00717111b1e00386c68513001c1444169800e05a2352c0070d491c9e00388d48e47001c45e462b800e18aa38fc00715691c7600388768e33001c41b4717800e1cc2369c0070da50ec600383b0876f001c1db4417800e105a387c00711c910660038418876b001c1da470d800e1f9a385c0070ff11c260038832814f001c0534707800e20aa382c007104d1bfe00388228573001c15c42ad800e0ab227ec0070fd10d7e003835e811b001c046444d80061c5a061c55d089a030a23dc3d30a66169c4d780f1129626f20c1c18308f510d619683a682c313f40b041bb89fa06ea20ec4fd08390d4e1a9843484d709ac21a46f593d210d21fbc3f708690a0e1418434836b06d421a46eb89fa29d208ac115086913b62768434842f085c21a44dd89ba10d2374c98d08691b9660984348d971b2c21a46df91ea10d20dbc4fd036d086e10d84348db729b421a45158a2a10d218ec31d0869045e08b84348dab288421a402f805e10d2366cb7708691b1e51784348d8b2e7421a46c193ee10d2144c289086901ae03584348d7f265c21a416982d210d235ac4fd18991ab63df84348d571e9421a46a5918a10d2350cc4308691a7652c84348d232ef421a468d964210d2340c951086919a6521843486870d0c21a465f94de10d232dc985086918ce50284348c632e6c21a462b912210d2310cb270869185659184348bd727ec21a45d5960210d22e6c7270869171e4eb843489eb13d421a45c3936e10d22e0c9b9086916ee4ad84348b7324dc21a45b592ae10d22d9c8f10869086610c84348427084c21a450d8a1a10d2107c20f08690f6e1ed84348b6316ec21a45ab8b8210d226dc4db0869085610a84348b2b18ac21a45838c6210d22a9c5530869153e2a784348aab155421a457f8c6610d22a6c54d086915462a884348aef13f4391421f89fa087a10ec4fd0439088627e82208a37146c21a45198a3210d228ec51d0869145e28b84348aeb16e421a45098a1210d226cc4d90869134e269843487bf13f41ef456389fa171a2b0c4fd0ac1157e27e855e84af13f412b454b90e610d2285c54b086901fe27e856280230e8c1d082af066d003e1a48998800f142c0088007001e15d4390873500fe1cd4008800f000e142c63b871088a3108c22845758a1631d439a40938456024c1164573865e30ea292c055146d144e01483f08a230f5c36682068a1f182c32940418006010203fc003004a001403f87328a170044003800f0e590aee19983e507420aec1af44cb8b1a2584464857e895f19043fc891d17110cee19d833706ba0b6c19f43af875e1daa099cb890266235a24fc0e30cd200ac178449180d20ccc126448f9102221c56b448b94960a842e942b5874e0e8415a835e88e70ccc1f24161889a020c2ae85e517ba0582231c05d17d9008e1068022886b10d4423445581ce0bea21ac8590c8210d43ef8791124e215c0128c7710b5010e1aa8042834b020c04381a4803b1ad44d586ff003910e607c8189024510d642c8791108e1a2457386530c7e18f456e4429874e0e841b388d483a30cac16e820d03a2207a102c5690bf9032e065820487ef01a42aa824887d7117423a894d095a31921f4c55b1955043622f810d08f50f961d3839f033a0d7a083c30d061205ac08343ad8fae27fa1c2c3850efd07f62d481fd0a09014e02983ab853608ba1c2c58b19890e0e07e845708e21cbc186899903ee07fc0fd816f13560f5c0278b7f0dc10e0629b897e86a70b6c437435182761d92036c62f00d90ce62d185aa864718bc18b89c910550c3e2bd8bde8557115c498846d02022fea150c6610bd209cc5ad429d841a268214ac55919990a0e3178553128d09ae10989e683730b4c1918c1a836b190c5a741af83ce156412641ab82da1d120c8c19f171231920a8c61b07a614cc281414d886630b42d9414b87560eb4238412b8b1e179a08ac215131a183c28e40598c1619da011c1d70489007624f84728007000c0118059003a0d1c3d9404b839a2eaa00ec02300062134001802310c21e5c1b08191003a249c42f891f0ef2316c01180030f2e00744308361124e217c0c8891f0ef2077c06b883506fe047c3e6804b04d60e3c21a874b02520a5407e80f902a2210c5f287eb17be0be4074857b10aa006c619889681230c8c659405b8fe61954551857b01222112011c1150046190402d82db00b20dcc1a0862f17ae276c33d8ae717b219c43f68152822b064408f80230c82016c1b981150ca619ec00e814d123e) (ReplayFast.packedGroup 6 0x10bc21984fe83770cbc54941af85620a8c04641a78e5208444b488d6834b0cac0cec10b0b09065e2ae8bda832b0b7c63741618ab6257a07ac19d0c55028e3058c2480630ccc4dd401d803a1f6c42580311556212452f878c810b03d40cb82ac80b7142c57c403180b6212c018884515062bdc31f86e28063016c42581610c7e19542bd884b00621ea4051876f003a1f6c042878d00b6058431f8653032a23e40d288c1044e2dca0d2c0a30ede15145698617003a1f6c01887a910421d3c06c81a50f862b4459c81bf015e0eba0d2c0d70fe62084021818d087224fc51941958c2e1fcc410832f06420e543a787c305aa0cfc06b8043049e2b8421c856c82c3212c57b8a811529016e425805b0b3e1e32042c01d0fb6212c584884c80b72f7c425401d80b60074408878d109600c43d48c67135a21140df830f11b500761f180310f52212c3c680a30ede000c3a7868f109a19040ca8849187e15140b087c30c3a0214242883905aa02c41a4833f04a600740c18a270e59060e0f58454803b00c43d482d502c21f0c482834d104203944d681bf0456312c0fd8305003a053c0dd408580621ea4425878d00b623fc001874f02c21f0c3478641109a065442480a30ede26b40df81eb18961cb42ca8085011f0f6c086408581461dbc42580310f521e34001868f0c8221340ca88490a8a30fc02d89ad037e08c4023874f02c21f0c11581fb18960b5430e83e3104220e4042814101e204744ec890507ae2ebc1c7408583f618741bf8821030e02140d3891f011e0d34182801c80b71e34001874f02c21f0c051884b00621ea43478641109a065461f88490ede031c07380e50e5a289c1a4838f18c2062c02d416180621ea41928c6311f2089a090c58d0cb502a62ba866c8147028c0188cb88147028c3ed80030e9d028e42580310f520cb4629823b044e060c4248aab057a10d41cf81a502ee023405180a9035e211411f82d9017623b417a81bf02421c543638161046e2044294831a8243023442482bd15560b042a985e70b26192c09042c1844229ac4e48810847f00c43d4832d18a608ec1138b3901d231446048a3b0442154a113c0310f52039c65d4183844e1f0c01887a9065a08ec3a7823f108a2624302861105b203a4016854f0ab62044246825703062e0c41c423f80621ea411d832d047e15ec3c682af11da317c16c80e8847f00c43d4832d0a7208ec063889b178a0f043f98821037e314454384e7015e2c5211dc0310f520cb4660422780621ea462d878c84031ca40a3418d825204940c7899c82f318bc601413d86e610aa09dc5510aea19bc4a0870481f70d7c1a0403180622bd442540f581260e7c1b2872881270ca41d083a705821c22018c84b01f600c43ed80930e9e2834070888108521f0a049c84b01f6201401887db155601143f9882101b6024c1648043110207040e38b8d15c22672049c0fb0fb6212c402803115561f0c0498a0d0b4e036c2a2804510420bbc2fa85f9147214040b3827715c20d62049c2db0fb60d7406d809303ea1ccc0788123024a089c07a409381b61e3409d813d0a8a011411582ef012608b414985f505960b34024880102ce05b4332413d8392080209dc78d01b6258c408813b037e0724422859b0ba904ee06d812301eb056c4aa4031909603ec3ed8aab100a1dbc01880f50f861f6c193874f008a036c42581790246061c320835d12a60b6c1ce813b0dd208cc11d81f50a5a04f20bcc04501e20c9c1ae82db121a0c54374863503ea14b42d389f1142620e207ac76f00621d3c07a8047134e056c505413d8b4e2f84280888d108903d63b780310e9e011416482ff109603ec3ed8aab100a04f40fa8309061a0d2407880fd1072190407a852d0b4e15dc4f88505067e12641e88605151503d6018874f059201140fa830d01fa20e407a80f106120d2442580fb0fb62aac33e88050fe620840bc818d047e303c39c418d9072160c06d8881037e0b2455586870cfa1fcc41088110c2a1aac42285391962063424783b90f1a023c1ff842108a6108c4b9423f9416212c174873882f3160c11f823b0aaa14341ce848d08ee05e4258413d8e9e036c44081bf05921dbc3ed8aab100a1fcc4108737048e04f42a78555108a20446078c32827b1d3c16487f310421e3409e8c0f04030be4422413d8f1a169c29182c9008a1fcc41085d30ba2026c17c8845099232c4435820106ae0a7a018c84b01f61f6c555867d100a04f423d87c30c8200c439b87db066613e4031805d06be1cfc1ce833f0e52094c3c64031808a1f0c16481f50aee2f841848845069200c419f4737855e1e3227cc7370fb51226078874488f703ec3ed884b085312bc3c6439786660e5c393839b821e0c5218ec5a70a5a0f4c5b4847a8063184430282c70b4e14b402282e105c61cb401881f513e20c34282849908d603c41e8847f107100c60f4805d0c1e0ccc01882430ab60a3c1cd87270ba615ec27c8039027e05240888488827b1f6c09e831d0f860b1c3ed80450e7607d410983090e5210a239dc78d0e76017439fc2e1121d1cee3ed82af0e6f0ccc3a18242863b0ccc16e82df042a0c74396805d048607843c6413d8fb604f40fa821504261f0c39486c908530d243fa878c827b1cec39b88450fb60ccc39f87c30e860fdc40886410f1a0abc121813d00c6)) (q (ReplayFast.packedGroup 6 0x17e418185028117007c289407d88960ff2035c5db00d501ee211848e80f3124c24a861280d710a4339405b83ce32f2018c83100622a9c4168a5f0f0d00c602d806b0b9200c441a863b0c5a0c6c1fc86710cda0a3437586508063016c25587d50062025c3d1406b903a016c3128431085e2d6202fc4490bcd016e02d883500be202c203807d00f601e40358afb011619e409a8aae8117101c03c807d00f6017c405806b15f6016c41a863b0ca215ec571823b1059016e02d805f101601ae29e842f085a28c202dc05f101607ac3d1840700fa01ec03c8afb09a6016c31f82310ed201ac2a481f103ba105c23082d90c26160c1ee825b02761f52035c40700f201f403d8afb00b6017c4058121105a08ec2bd863f0ca9016e203807900fa01ec57d84d300be202c0f587a300b61da42a781e709ee1bd4212858703f5016e02f840700f201f403d8afb01160f742c1880b03d61e8c217842d00d61f5402d80bf105a0cbc2a381b480d7017c203807900fa01ec57d880b03d61e8c2a480cd00d620b205fc4d300be202c0f587a311a202fa05ac6170cc1022e32c805f101607ac3d180b50faa016c416808b0ed2151c09dc05f101607ac3d1865901161da4217842d02760cbc0dacb070e9104ee02f880b03d61e8c5f187868117016c269832d13122d1c2a78c530116181416c802d0832197a05ac05f101602d409ac82d0a86033655c829904621da205ac05f101607ac3d1806b8d1a1e1a02fc40700fa01ec03c84ab0faa017c3d1806b000602d43a480cd0b060f6c242808f07d604d432c8005004a137c36d882d0212085a09ac4ab0faa000c3a4840700f201f403d80b5019a12142c183db07d620d409a8afb0a9a0a242e681fa826b12ac3ea805f0f4601ac3b480030e92101c03c807d00f602d406688350c8212142c183db07d610cc216878705222afc41683430275017e25587d5086610b40da805f0aa215542a68135105906d625587d50b2a15fc11f883480bf017c25587d5080e01f403d8079012e000c002882d016a1d242698be70c6603340ee808f0075017e25587d500061d240da805f090a0eda0dac4ab0faa000c3a488350c76039407386d905ae170c0da83b7816a20720dac4db09561f54219842d07b6117411385cd0d8207ec107882d051204d63b4829917a2209202fc4ab0faa000c3a48835080e01f403d8079096204d416c82d70db2017c05a80cd07b611d42e68401095a0f1c0fd4135906a12c425587d500061d2431d840700fa01ec03c81b50c26170c17b80b5019a0f6c2d9808f08ea04d41db84ad0806100420f800c896312ac3ea80030e92101c03e807b00f2183430880b5019a0f6c22e85cd0d8207ec4168289104a10cc21682910ed21e1c19888ec89570b0457a44a9811a0ab42d885e4894f11540d0848089172c0c24542ab8c520aaa18ec61f063901de1398076894b14dc29240438c46010a0d3c333034d02161948084894718945cc41fd8a6207f2029c54700a5023e242808e800f0c9c003419181060642250c55914010076261801c891f12f400e448d89820072243c4bf0039120e25d801c8903131400e419f833e00720d1c1a3003906660cc801c8337066c00e447b894200720d0c1a1003911de241801c88db120400e4455890e0072223c4470039113e227801c88a712e400e444b88960072224c44900391116254801c886b12dc00e442989560072211c4a500391086251801c87f3129c00e43af888a00721d6c67f00390e5625a801c871f1a2c00e43438d0a007218dc67b00390ba6341801c85831a2400e429185322f42144c5990bd508c6365878683f7005c00a800d0db101ae035801c839f0af4239406b806207ac4058555086210bc02281fb18ea1f541188a9b0f7a18dc2f9857f042a11b440e82db07b612041138621129a01ac26c86d90d5a073a12dc57f047f08c43de42278b060f6c28e41fb886210bc0fd822702e22072113c1eb10161f540018749106a19ec31d84a712320fe438241fb83d6202c41a867b0c7600c421880450d2207ec12d86a50da907ee41a867b090e0eb20f5c1fb0a8607ac3b48031160615ec3c3842f085a0fbc1dc83bb09ea20920fdc01d03d61da41f18031105a154c11388350aea19fc43d823f0dfe1f540fd83dd0b82146c30382130c6202320fdc28903f508fe33f85750686311c339422783d61da44168431085e01144188aa7044e1f5411887bd153632b42f9834908da207421581fa844f00c40f58769003a20c42a9842f085a089c15e84ca8477150c5814227904a14f451841eb885e10b40228549017a1d241f783b907760a44412801d006210cc21688310c6620b40f580250faa17443448a5c83d700c42c188350c82129c48c89d306920a3454680f102261d143de40bd8a922c1a05bc15b02b20bb2018c01d016e20d401884c9104a1e1c4188647172902de01885f1086210cc02286608063011401888250a4e07aa018c045006220b429681ea8063089c3b48559086610bc02281eb0a0e14cc0fa880b017a1964418823b016e00c4632423b8e922be400187d4817b011441a801d017a0a42018c2bd006102de2ac848700d2112459b840307be02dc41a82370faa0af446484ef092108de1a38040816f112433f892909fa02da118c34f1959089e022853503d507ee001874883d7) (q (ReplayFast.packedGroup 6 0xfdc01781e10589053e034832b029e04f610a813d0495053e034814a818700cc195814f103e0c8c06183df0429053e03480330c1e0a0c0a5c3df08aa1002062c0c50f4d04f6158878a826700cc31780070fb20cac16d8373034a207c0bf896507be1c6c0dc87a7005202ae5e680ab17dd01b65fc878a8067001c3ec8843023e00cc3d38a7d000900ce00387d9046e210a014c32b046a1964062813303aa0cac5d6803300521612019c0dd0fde18bc30c832b058e17e43e8881f06e601b44b281f50e36140432383730c5e0cac2d0867702f200cc20b83ad0b5213aa019c34707220a3c0cf8395086a0524019878281bb017403184fd0e35022e1958149033e0234120878a8053088c17f834701e2022c014832b00361c6c16e820d00d9022e30c83d3029611c42fd845b05da03740e840298c320bfc1118807068e053c42183d3019e04f4388802901e211c40e885fb01ba0bb2014c20d03520d1c06783d3100e0cac08f82ff04462374475834901160e341c581bf03160a3c121804707e200a408281d0827b0d1c06783d30c32201c19582ff0446006c02e819103a203c409f80c705da17e4165813c83a3186458c8b5108e209e40e84191868e033c1e98619100e0bfc111818707220e341a48273032203c458c847103a330f42fd8b9283230644195819913d5053e1a3832b022618d447580e10e220bb423b82c7088e2f5209ec4bb02a209e461e40c582660cac11182df0216074440f813d05be031209ec807015e04f2062c913029e023406283710c060c620e8c13300c6042c057832b044606944038191027e04f60638347081a0bb424f8bb305961a4a099c1330279053e0a78913011904ce00387d3023e069440d8005004a04cc40b413d8626206c119813d0dde0b740e8881f05621e1209ec78504660c4c40d85030656090409e41b981ce06e2120c2a318b904f617182330626206c120813d01e2043c4078931011a06bc24c806f04c6141e20e8a3e8a07017403186ef09fb0b7440f439785ba01b2189c0070fa60b8c33a42bf85ba074415f881e85c72064171878484830cac2c2423582261612119c503072e1bba100c05d17ed075629685330a4e205c40981338266078c3c24133844616bc1a188d88263084404640378656083401181ad021e0dc418a4007800e00dc120832b046a04c41894037806e044c23b8200806f04cc01b832b000e06840a48201021607544f14037800e04cc19581a1029200dc100810b01f60f7c119850d0e4e06fc01d85070e2629ac37783fd089613f2283c007006e042c2834133826608cc195850d0e4e287a289c44f0abd13e60f0877a84670d7400382110e5208cc27c450d86ce0e6a100c32b0401141e0f187008a07074c3c2439783c21e12100c8d7040108d6003832b046a018c384831484731ebc2ac87aa834f01a422a8146800f08e400382a9034d0c7630c8b188627018c27e4239863a0e5c108872906560c4c0a38063047213f6384839c86270e5c10887290656043c189872707390e5e19583970486018c38484fc89ff018c5e1431d858211541c782e908ee03ec195885d10c2206418e884089fb069c1ce44f986560e72278c19f03320232277c3df097913ae42e86410ca608dc55e44d989b6083c11344cb81e2240a240c4490901131622a8a188987068425bc2c105750b9622485dc85530aa4394416183d20582171c34314bd0af619382c1000e12dc0cd8727073d07ce19382bd03e60e3c1cf41f3871e12da07dc327042a1cf2060c3af079901c617180fb029e0232009c01300120d7450b80710bfe1d9438b8be5162e2182038c35d05c601c43d98321063202ec562407186ba285c171801300120b94430836105f2254c48e8717029e03040468be50da60c64038859f064e07cc13644c191862a4c47c87108757013c1d5408b82fa1ecc0228223100e0bfc2bf86350a66210c1e982eb0bf20b2c17884bb0a0609e40458c3c84fb09f4110417d97d61d6400187e5065a05f21f7c38f165505361e984c9077614bc4ec886509fe260449783ef02da09e42b585cb029912fe29e83bb09ca30c42758b1d099a009c068842c805300ac01482f080b70cc402d44bd82d2042c36f44bb8a6603ba20fc4f1083e1772054c421015112e616988f6896f1c240d18006850b0cb41cf83a103361c9a0bbc2b312cd027e1368265013e05dc14244b588da120a259c1ff0a6a03f435c44b18572178a256c19b03460232254c44908051256227801c8927113c2f14285850a023202fc55d00bd123631683f90ce1019e0338246856b0ad41cf81a306bd11862c6834318d1111e0cf880c886711242a8846d090210c61c781a3033612a20c6c85f0006190455288cf0f2d02a62ca80a8806300c40c6442f80622d52150c031054110b6018887c80e700c4039442580622bc2211c031175110660188b5a86b300c41ac441780622912203c031181d0fae0188b86853f00c414f43c780622e3a1dbc03116f10d6e0188b2e860700c437842d780622a72144c03115ad096e01888ae847f00c457f423b80621a52118c0310d6d085e01886a283f700c435841eb80621aba0eec0310dd906d6018869e836700c44ce413b80620d6a09ac031112d04860408447091a120423b84b2819b06cc10e40bf83461c22049c2c10cad02160428092812f) (ReplayFast.packedGroup 6 0x2b8411f413181a61904098824d06862b8a126c0d30576088c40b807f094a02b40df84c7086e13ca098c0d309be0aec230883f000611b43f082c1117211ec0848c6881a70aec00182bb0a56034c12687dc81a714d430e80d3053207fc0988c7107562b2c0e940d38a56214c3ee80ad03fe14d430e850509a217e43fb81ff0a6a187462a830d01fa0c4430e81ff0bf20c34622834909a20b043fb828f05260a6c0d983a3030e034a188c38115962d0a185cbe300090aee15d8756860f085c37c40cd819a2d12162ca5f0009096612c800485770aec18d82c10eb20afe0758740822f040405c406380c6045a15dc65711de194a15bc58b00090ac6224855108610abe60c800484c70f4c13142ad8b1e107a154c8ed000907c60f8854d12bd0a7e62d8004853b167c002428391f20012140c28f0bce09ae2c8800484c718644c842038892080a12ec4b10009078e2ad81e309210936429885104931a1c57a41ed83da001200cc32f1182234466c801905f9090e00187e2847311242534235802e003400a83b28467222c002422583c60012106c61918d9045e08b86e8840713c400e41fb942e00120fcc4d103f22efa0f2ca0f0009078638c800483ab188c1ab8289078e2dea0dcc3c7060e06e418641d383fe189c44f86b909a206ca0e8c2b7000906e65968288835f1b740da41ad8c22182422e845f067e289c38f8259079600320d2c32f03420b041d0419d85820e9c0ccc2af0009065e551800482071a6408181b4829b01040a6419584f6331a060c449018106462cd8004830b10fc2ec417f880e05e606d8c3282eb088c19689b505ee0b640f24169878e0c320a9c47305520aea0a7c63f0ca5041e2a285a7020d052e29685a70c3a28e42fa89bd061629342f4410783fe041a036c61d00d904fe24c8a88800b1e5400284ab0efd04f612e8578800b1e5400280250f2e04ce18d8af4826321ac101834b1889015e02b8666800b1e4c00183a9000a2e9c3cb4115868e10945568b65069a108a089c0030009041e4f884991171039e1b183a081bb05740ad8122804f1264251401f803e009c11640cd85a23162048c5d301221742062c0fd1205030e35d829b044a07ec0838103061902b630e8535113d02ae1688a3c8133198433183570939020e2a48ac680cb0e3c1d08099073d016622b84550106019402c8afd029102960ba808c8133066c1564063842a1554031409181360a7a045c2ad074502260e4840c810307d4523821480fb0cac2bf854f042a0654044869d014901be2aa84d880db14c423e406b85b60d446084063864e0d9c3848727138d00f601e88e080b3023401f819f00fa051c1e889a8807b318c4c5869a80670c94087808705a60dc418a83190afe033417a402389821e5a010c32b004200cc3bd803d004600ea01ec0330ef6067c03180210052115c3d5832b08aa1e84011813f018e268a011c0630656020414e81af033e042c0488725042a2fe40378023015900ce0198021023e00143d9862f0656207c383860b05be0b7433786710e4a10a402e808d042200f2019c021023e00143d9831b0f61008e22585128043022c01980230ab61e84014802100ba12f41e985230c4a1e74012806d0a5e00e619c816d04622e42011c0210012008c04c802100ba07a41958249042200cc2e484bd0102066409f803909f6009437587b308520162019c02103d2017400484df06561ebc11c8907004602ac087819917ae04fc01c803309f60eb41bd806a8043137c062810b021e00843d7823901550086061811f00410316061811f004200a4234816907be137c11187af0472037406285ae81bb01a422a84a8818b0d0c44c40c38f66030c10681a50e49030e19587b30c5e06541cb872480470cac23180230e4902ae19581ad006e118c3924099835e1dea02cc62f0e0e016440f4091821e042c195806317ea0a74392408b821e042c078802908d20cac03680690ab612f447483df0e4a07a40558131049101b630d846907ba1e845c086e4807b0a0427c8242806701043d9402f85a61372014c02f005218d4089832b08ee00cc2df89590422085401d880d011a069c0c28257143900ee031819f028d00ce0148477005e18d4089832b17aa02640cf8311101900be2158029800e1f640148223081631e2014cc2f00660cac0ce878b005200cc19580dd00760ec4017824317ea06bc383839a805f1e2c01980dd005e0854323837305b60cfc1a081530a0d00be0148035077204cc41d832b0566152c0cb81d5099225142724029805e01b441f85530aba1e2c019808b065600a43d382d3103e00f40ce871a807b039c01e40298066001c01487d88117074c15f406d8f1600cc317832b00da08540ca808b0c1e0b74135871b17ea1c1c046810f0d89022e019832b0c5e065406e881f180a2fd414e871a80db1724017813300660cac2af806900da1e9c25c829d1872024201ec06f007901b609985c9005e157c03483e100660cac22a83fd0896207c16382ed05d6031c0df8bb7011500be0198659000e1f64195802f00da207c040806301861e2c14e82b117f2093438d81df0189030e019881f00c60cac09e406d86560b7c16e871b00da0b4c3d3802f07ba00cc31780070fb20cac3838029022900be01980690186053c40f82df05ba1c6c0a5881f0c1e001c19582150b8e)))) (q (q (ReplayFast.packedGroup 6 0x1d64195802909e201ec4bd881b026f1154034841e810b21843bc87cd057a102a03dc02301c21eca01ec02908d2115403484ef0e61004e3e680230f662184009885f031a0d0c3ac803d10aa0724042840d0fc900f6430801308c2217a009c7cd10c2008c3d9803d068e1f941d5835d00260d843ac836b0e22006c03d819710a901ee01187b301aa151440381c905de17e43e8842f09cd00f601187b3007a21540e480e105e100f617c88608047218417c88610c82008c40d8855100e2cec25f402380461f94255886080472154001875902fa1de401e827310be0a64430802305aa060c320837f0a7e11541ea83cf0caa15ec15b85d917ca10f4130813702721a6c179807b080a0ff41b5837d0ac214245e5426185aa0b0c4d6871704c20d12139c1d310c105260a485d304e209cc3644431871e12b404541e3842e1c0a047c19903c501be2aa806900de023c387442b875e0972211c29d01250d361a6825a85d7070416582ea883f2ee402cc059011908e61c7823886cb0ca40f0872906ca0a941cf40f582420b6c07a42f785062e2c17b4413865a0aa20c6c18d10c1102e00187e488070d74045418d8b920632064c0f70192048a095c3af02550fde0b5826487df0e9c04f839e87cf00a43e043e580061d5a077c53701dd0f860938774801b005c00643df858615cc39082d50305003600a800d08990abe3e5875710822e1440c424d8c7a0aba002c24d0009078e0f180048403080400241ad835a0012120c24100090f5658b8004856b0ad4002417782ee0012009c0130009027e04f800487970f940024183830600120ddc1bb00090f1e39a800487671a8400243ab895e00121d4c68d00090e6e3668004802300440024295852a00121cbca2500090e4e250800485f30be4002438b98f600121c0c8fb00090dee340800486e3317c0024145828a00120edc1db00090dae513800486cf29c4002434f90f200121a0c7f500090c8e369800486272734002430d923a0012161c8ff00090ae64838004854f0a9c00242a5854a0012151c2a300090ace2c4800484c30984002425584aa0012133c267000909fe2ce800484cb0994002426d84da00120ecc1d9000907be0f78004847f0acc00241a581ce2172099c1a102431c2c00240e7847e1d5407387e10266217c1d4811281cf0b040d080e7034a0cbc16081a1074e09fc32b8653024e18f431f882f157e048416142798c820cfa093c23f0eaa049c27587e110ba08fc2618754847f08fc42e4269865a06bc44d42539212001211fc003047d08ee23b8486845b13d400241df878210b20dac047134d06be0ef80048357147c002416f8f5e13ac3f0416b84a600120a4c27904f61b220a3c16f035504263da80290ec1041e2d3801881a708ec2c040cd8c722c2a056cc6700090256460872a8117224c0024019803217e40564019835e07fc30e830d02d6022c083801908f61264066852b035e034c08f81ff0a6a187405685050be219844308805012a0422083c0d3020e0062066c0d3003211dc066408b8032022c1fc80d3020f11dc45c40e7865e039a045c107011606bc1a78af50fc5022e0da81070fca022c069801908ee047c0ff85350c3a06bc1a6850511720254222885f000a164463382b912121a6a083c0d301160cbc0d0801908ee07fc29a81af06920e94147822f008e051c07886b88117022c116879b020e034c0d0808b003211dc13481490f6509a6069801908ee187405688b90be22282083c08b01a6006423b838f05d21ebc08387b2845b022c069801908ee06bc1a787b3019b0fe445c40c3859227bc447408b8186034c00c847708d2047c0ff85350c3a06bc1a48c71015a22e42f884d109320fe422280cd0cc2217c1a387e503420e3c04540c381a6047c0ff85350c3a030c0d7834d012a1412061c0d3003211dc002852b020e22e41fc87e501860b0443040c388ee0684061886102930fe424340c38b9219046498855091a18b439183f90dfe0dac1c9866d003a028420e86eb04d101b66498004803f051c05d8148803314ac00c853503fe01b41178299062a0a4c11680d3023e187463880ad0d7217e426881010186007c34b406d8032034c08f81ff0a6a187403685050626175c1f380570d52050a036c52b00320a64002806d0fc60be43ee406d81a60684295801905320c5414781af069207fc29a83a3073a0b04174832f10c21ec4036859708d627c218ac8410fb2104c0494313853631f200fc01f026300ac465409586960a642eb822f012a0f9c0988056858b0ae400240cd85920bac44181c701990a0622485570bcd09362c4859d105d00661ef80d303fe14d430e8019108221745ae881908aa112429588530aae100c16280470fc608bc126828086230fbc00242c5871e2d7411c8818849b0eb40d7834f10c100660e9824d00321f8405685f9111e0d3c55e8af480331ebc06980190a562142126c4eb047f12ac3f041d386860b120dac52b10a906be29a888882631a9c0da41098c82042432a40f998e61caa069c2bb096604c429a82bb03fe0eac2e480d30446187407c8c71015a0f8c1c084a5098e01fc14981bf1012006c0e940f98a6a07fc1d5861d18aa31c405685050d72134418883d501f20a4c0d741318a6a07fc15d861d0262200c05684d1099e315444486b90a0a03e4188827301ae) (q (ReplayFast.packedGroup 6 0xf540ac807303861a6437b83a707120a5c114844307e90e9e1a4836108410dd60b484f1073e0dd440c401d840e00741d343c3875a0d24223401d88ee0d840b4801c874f0e9c14c83a108aa172442080b105aa0d840b48349042613c45e7849908160c644988155007e03c40a0c0e502810e9e10383dd07860e9c48543dd874220621d3c209074d0f0e1e18af510310f0e1cf83a795ea21021cfc15d12f50226103845101120bcc1cf401d89e20072044c451040e02243d883a18706194a1cfc0890f6109f61fc827c86a30f1c1f48432810f021c1a8437588aa120216fc6c312d509f61bc841e803b09cc00e8433087a168414840a9877614fc535822b09d20f540fa84c70a3a16ec1ee843d04e602a2130c361089901b61e7806c82330c9c003835d04fa0464256411b86d20ba419380070756066c256821111ae0c5c13082df08e609cc08d435386e60d4a1b6c2e9064e0b160cc82b4854f0a9c16283518816080a180c27314390bc61d383a106da0c8a13ec199064e0e72126c40b064509162b8856f0cd1054e0d0815281b7036c164838100aa26fa11ec31908e5081e42982070fba0b040a7824d08462c3211ac5a100320f92109c361083e0cfc214841d07a905a616a807a809f013c1f58168841f0e7c1d082a5095901ee1b0837500f5081e429811303cf0bcc57a40c9819210b20c0c61b0c3a00a43e5416188ee102c65040c785b2293a062c40b0e4d02ce1398428814f145c21983dc811f0da417483a480f705ac19f405b80162dac13e846280731ddc40c88530072016c03484bd116a01ea02dc4d30eee20642ad82271082186c3ab817d08ae018c3e580fd014e1cbc4ec83d107ae147437383d50d9e13b41aa865d040e0c04059403990a61ddc40c81f5042a1f2c01c8841018a058410a87cb041e084c02d87b109e2023c06387e282c3115410a87cb03ea03163ab80fd014f029c0be403990a611b410a87cb0072134c107816103ea16cc0be80f1014f240c44e87b0800314e429685450a86214c2698777103206043ab800103ea083c10a87cb014e1ec4062884108da058426585b282c3117c0b083b4814f14b42a28777030200041078543103214e442980a702fa1cac19682d906cd06062a188190a8a1ddc29c88530a5a060445a820f00b506062a188190a72214c2a287770a5a01a425e807b8f961ec4164808f175a1f8a01cc07b0071031e1a382c90c3a0bb4063823c800314b429c885309a6148c2a18819044e21042a287770eae06043d880030fc6018c3e580fd0c36134c06d88cb10da0f441eb851d0dc20f5435984ed07860d5448180010a2106060f3817d065a0664122405b80b6029c395411985b608441a88c0a81f30b2407d87ca8083044c02083470f62230c46880f881d70bc43b04015800603aa006c015046a09cc1d6847508fe11dc20f8181001a0da408c44a7879e0f1c2f6443384e60eb4219444d87561132252c75710a6206406b8c3289430f54210449f84d6044a248c77700321f2a246c4ad062112162ae8449071e22ca006c00d148111f601d89ea88e70eac1b4842888d70f5430383cf078e08d428b44618fc2074c3f144518fc620140b942e58aa20b92178c0e105e21f8c0e482f90fb911361b98420888f0d84214444587b224ba21fc3d107b621b43ec42638b42098c1f2403d81aa00f221dc6590ac510de32c85c4802719dc00944338cda004a214c671002510863378012883f19cc009440b8852004a174c2e900250dd61ba801286ef0ddc009436d86da004a1bcc379002510162d5801286c70d8c009436986d2004a1fcc5bd00250fa62db801287cb15d4009437386e6004a1eac59500250f3e3228012878f190c00943ad8c5a004a1d5c62f00250e0e31d801280b313c402c40578a8a015a1c0c62907050536312814c8133188c04c40a58afe0292077c62501dd080e22a820283f3187c0fc406b86ba01aa04bc5ef012d0b861a388de80c70c9c03141f185c20f1a073c1d301cd029e26981f0806f156401b409f814e027a14ac23f05290016135800486fb0ca428641e983d20fa21a2c1271469028605084508687074c07387ae8637040461343198842004a179c31b0025053e160814e858715dc133420b851e09b203cc07904150af61d6801284e70fe400942618c162692105c2550689075e1c78432817f0c841c7871d017e01920b7c1a502dd073e12f8040832f1524171843a831b05ac256801082fb0f943f1415388f608ea09cc47b096904d609a81130f3605e43e940a5862e0c6410c80a4826b044c3ee408b86be022a054c477091d01160228ad8810b1ed401287c880db02a4009403d887205240188023973e04d2009c0130eb22184001880515e9004e01187b3002600f4430812d100900f6036803d10a901b60368860807b008c3d980e1007a1de44cd8012807b00f4430407b87921afa037c1d7041500f6111803d07c22af403781cf0fc901be0098023025a1eca01ec2f910aa004c01187b3100e04543f2880502a500e6242858300dd004e0098039010a1d6201cc7cd00261de403d886100fa00e423083e080731f34009877900f6218401c881b0ab600f4300838080731f3400987790052115c01187b30a5a011440383d3094600e44ec407b90aa218432087cd061a004c3bc82bd0fca008c3d980450006) (ReplayFast.packedGroup 6 0x118417785f905960b3464684e70d3210ba03bc031001a044c03b85c90fc605cc0478085040e14fc05180af81be25f2051c00d0c2e081c29f87e30146041c3e780c9015e0b445ef864d07be0b545c581d904aa0dac26d89c1037903260068207085a1a5c0668a8505360a22051c207035213340e182cf03ee2e2c0d8830907be093c1a482d904f101de006811308c100c600681130f9e185c10382bf01ae00c43cd84610a7204dc0a68135145a2f140e681c509c21194079807701460b9c0ad846d0bfa1f6431c80c88147003408982070f9e0afc018879b08c204dc3b08539029a05e406b8a2d039a071401e87b50146085409a8555178a138430b846500ee0b9c06e85fd01e218e421685b901ee1f6203bc207001a14e408987cf0c2e26c406587d1085a1bdc2d280cd00ee0242051c207001a044c3e782bf00621e6c23081370a7205340bc80d7145a07340e2803d026a169c5f080a30ba2174c0a0846d013609c44d887d906b603720a6c57d080e17ec16582cd03be25b2051c207001a04dc29c80d70b4e2f8452480a307a205044d88407178a17441dc843d02b606d41fe41418bea0b2c1668a3904ee30f209bc53901ae036456a8bc70afa101c165842c8063003415f80d702261f3c30b820708c21f8c2e4853902e600c43b0829f010a10e409b8453072a19045ef81ab0af60e1424b84bf178a047c07487d30772155421f806107fd04de06b800d040e17240898761053e021421c87cf026e1f4c18784be826f00342e481130ec20a7c042820702e614e430b864117be06ac2bd8385178a0ee408f8555076610fc20083fb00c210d424b8720823f003410384c90b4e21ac0484031801a0afc103811308c2035c570853901b21f8c3e7861717be15ec56980f31496047c2e88043160a00c2079c0d70c2e06240b380f3019a10b208fc7cf14961b5c2e982930831047614d8184820704040814115900620643e58055008600c2088c2e3102d043e00e865681a3143c15440c782d614541b7817b0679031606382f481670a1c21d40b18cd20914113828b086d02560dd832f05060252051c3c1039a239a00ec29d0039023e169832505ed02261748473018a023a03dc405094100ce17483a0801b00cc1c1800d05d2194a039c2070a720d12036c2e9058900ee244803a80af0eb4059403380ae00341b6806d00ae003417482c505d20a14199836105d20634008833f0336181401982e906c206346244057801a0ba403980a3001a0ba4039836908160c8c02b407380e60034174807b06c6107c2d08491011101ee3e5811f0932102c1398323108203f4434834900f5028e1b0847281130f54223407b85d20e8c256836102d20ad40c6833a80af0d84186805680e701cc00682e905761f2c0d083ab06d20ca41d28323054a03d4087837d043a0b74612405987560da419481a100b101ce00682070eee0aec03984150f6101ce17481a1065e0bc2036c3630019017e1b183a30646102c2234059811e0c8c205810f014611ca02bc4ad074500fe174836305aa05a4256843107460934109402183a22822009c2e906c60042006c1e708a2000c15d82070026114401084690052200c3e5800d057a01ec093400d88ee09cc02b812700be003401f83f907ca023412b816080af11a401487cb030209cc23b83c313a211a401487cb100604543c487b0807f067c24a4021800600fc15e81270576015c54b80290c360cac0108059103201a4054840d037e090202cc3470a72053410a835280af27cc40188410f9604543d881af06620164039805680b30e7c02bc2fd077e2064072836102d20164395837706d500fe00182bb00ae00a4044803f024e017c036403f952e00fa054c4f100520cac09b403f8052200c30d845706560eac0108ba3084a20641a4803f088d02260b2825e80af21043e58089024e017c40c853d073e015a02fc23f08aa1124068805e8113200c03dc115152e1ec2039cb65155a12fc104857d069a0e32036c8190a7a015e131814d073601b40a2403f8052115424c840b08de03c40d3847d06f213c2019c3190851004e00981e70eed007615b8a908027114400182bb0112114400e82f3057a081c00983ad04e611dc4f281a500660b541b0807b007e0dac0c1872a807f13c423b827306ee0234225848e8067081c4018565103212fc2be80331216237c556818b0692096c35e834b0f9500ce40c8803097e10bc14c82d500f613c405481cb03861a640ae84591345004e0d282990a762104058803f12162ab40c58209103200cc3e5801316ca16840f586f3028500ce14c80b10692186c00182d3064a0eac019831704de07d420b86a700ad004e1a482d506c205a45e7836b002500fe0d28841053202c41a4861b073e206416a836102d22f3c1b5845509e200cc08e8013007e1684148843d091d00ce192803300b1004e3e5811d007e004c1ea818318961cac0df80e505f500fe278845508160c6401f814102a900760448451003a039c0b78073001a11dc13985a107f20f942488a1d0406095a006c35108ee09cc1d684330c120f3c23c8145001a0444215408784e60eb41b08433085216841f28373092101ce103884100e6206422a8449010e0564068825c82b3186c11a83f90f960c9402c40d1828a0c6424140738a7e0dd440183bb12f6053413180d101be))) (q (ReplayFast.packedGroup 6 0x29a051c121077e04ba016c10f020206bc051832d082605d414182d9005a0ec2026c04d011d055605880f280d71f8c0358162821306bc084406b81be01aa09ac1450332055409a40b1820203a405840ad815a0556213826c81e7160c08080e907b6086c07940a581260294572405f85d2017a0a9cbd301d5053e19b8363041d013e027812680b70b4c01cc3210241003602d800c8047008c01c412b82560032037c06f001905360f7800c828b0894006406380c600320a0c023062904e60c8800c826f07b40064135845a0032094c28100190016002800c81a7008c069412385f20032090c367001900de01b800c80fb01f4006411f835a003208bc2ad0019044e0118692821f153c00641098dea0032080c4d3001903ce2ea800c81d3153400640e78b6a003206fc50b0019037626b800c81b30dec00640d183d20032065c295001903261c9800c818b102400640bf8716003205dc1db001900b6016800c815f008c16b40ad83ca0032054c2b900190296159800c814713dc006409f8aae003204dc3c90019024e13f800c811f13ec006408189aa0032035c23300190196135800c809f1564006404d878a0032024c55b001900f617483cf047900ee1d4800c806303f44b1812507ae0124027845b08e100be056800c80570c2c006402389be0032008c04d07e1003e57081b2801b081c008853f0446003c01d8031001a185c15d80d701b22b84554802307c600ac0d280e703a20e3c05f84490f9610e40178145007a04e4420403d870203f416881b8805f179c2f185510b421242015c00d00760aec06b820700222aa4018800f005615ec2be8093005e2bac01e402b801a008c1f1803b0576035c10380110a7e2aa457080d9005500f6006803b0576035c10380110a7e2aa406c8031001e15f401787cb05a60d7401e839d069e01ac147884103ea08ac27188ca807b035c57084ad034609bc052825b03f203ca017cae1008610e412d402380760aec06b8207002214fc5548ae101b200c404783bb00aa298c4d183f50386008c22c8a76804700ec15d80d7040e004429f8aa901b200c40478a63097e070c18140118062003c008801d0eee008c19683e100ca12341468484803b0b040a780930a1e104c00e402380760aec10385390022035c018800f0eee0cb40d7802f178a0f0401181190f95008e3bb819907c6003408984390046047c1ce855514220d7a017c00f035e00c40cc832d02ea15ec1b880c4802300ec15d80d70062003c1038011005e14f453083e101ce06fc1c78777094a0a14196857b013e0c42017c207077600ec15d80d70062003c00686170a722aa425f897b134615ec2be842f0be6024c36e8777108205d4196819906e203a405d803d0f96260c01785a7010100f611886fb0872026454c85a70889004640c876705820cb4068400f80760aec00782070a7e035c0188011007a01dc0e48ad5133625ac4aa857b058e056c049812310ba1f2c07881d1071e11241ae85e308620c3414585ff063d00f600883e300760aec06b8207001a003c29f8aa915c203640188137014600ae56980f3149617442e9844105260c1a008c00f00760aec103809b00ee1504088400f815200ac1f0807703a61ddc018838f089205dc2bd81d3100600ec15d820703e61f2c164803d0a4e0ac40eb8011001e210201ec2c901ae003430b820705be07340e28a0b178a055c23284e10f7217f431c842c805702bc01d82bb040e035c554853901520f8c01887770f62053416f8119178a00ac0e2803d0f9502be25580308047061c256812904de008a054c03b0576035c018800d0c2e081c04d83e100ee04440e981d1071e24b429e83bb0eee200c2528a61073e119c0f9857b037e07340e282650be611643e5842d0d32063421c8cb70dfa0d2424e866a813700ec15d80d70062081c554809b1866268c2fd817f014715ec04987b0813700c4047c4ab103100ee018803b010b025419782c1079501de1a187b08077081c01d853f001a00c40d080770f621e74160834306ca195c3cc857b15b6041c25f8ad302a61e843d38455090e02bc24c82aa80ef081c29f8031034203840e4899b05de04842fc82cb059a1f2c3db8c8d09ce10b40e9857d0f9101ce199819906820d241af84ff0d9100ee018800d0226023c02580850076081c29c853d00e608e4088404b8342001c19487770582078201dc207001a185c070803100760b24440888308ae0e7c5a08157155201dc11c83e1022e012a047c1a10eba1ec445d819c810b06843af84b70f9500ee01d876d0986210201dc1a108ee02141998341069200ec1af40858eee0b040a9810e80ef1d9c2618818806300340898207006201dc042879b08c214e4070808f05922d0444188810fc61d843e7861702ae028c0258459017203c407f81010fb211dc2c1830f097e05243e980910aaa16cc1ed85a10c1a145a025c207038a00340258697085a10bc2d280cd150a174404d828881470b241038539001a044c3e786170992169c5f0886b0146116405580b90c7203fc182810104622a842f440a3840e13240e2800d009610b4368842f0c7209442d6408f801a081c08987610f9e185c3da8109065625ec46587d3078201a405482a30422090412581bf0aaa0bbc0a08be0810b315c3b04077801a044c3e782070a7e01dc3cd80e10392) (q (ReplayFast.packedGroup 6 0x86000881909221ddc42085a103fe004a00ac00b002a003200fc84103a620fa00bc3e103a61dda002c00103fe00642d0841f063209cc2058005002e205c009883e802f097422783af011a005c0098b1101020f1c09e4017894e17b4040813c802b0ccc0364013800214cc30c83d3063a025c1848151069217dc013841e801b002c15d8013002a0db41d58007006620640068776802b000401e83ab05d2001c3d8864103a6007c56d8039002a01fc06240138576002c17480330f620354009814e801b03544ba818700bd002e0058017000200842d3822309560032010c077095621740e8838f0956068401081330f9500860618000802f00040058223000e00842e4807f0002001c15d85350b4e088c30c825706fe12ac3d888190922005c0a0863501aa258c078835d023e06dc23f8637027d005e00085a718e20f4c00b83f3067207f45034021800e0444255885d09561ec415d838f044603544ba818708060082005c00b034212ac02487b0801712ac3bb8001000e00c40058619095614b42d382bb10320f4c4d789bd0a0a03c407e834903ea2db43e540318062002c01d81a1007e1db402383e68093012c3bb87cb008f0514039403f800212ac23b81a100961ddc3e583410692052a01dc4ab0eee0004255800b0a5a169c0188619000e0dfc0708c7110321d5c08c87cb059210e4026803b007e17cc04c403f8002169c05a8a39093a0d540f1403b831e2bca005c00107c2074c01d85330eee00040e88065071e013c06480cb028a177c09583b9087a113c1fa80470152091c193857705160884133800b00e900ee0e98007103100c625587b0802f000425185f701dd004605d8016800f12ac0188095000200fc01888030f6204cc3e580110076001c070884110ba1ddc24885a303ba165c18d8880807f00c404a8001006200ec42e85a7000e00360998490800f001c0064031806201243bb805b007d012613480318eae200c3d8803105d20d8c1b08057108201243bb80db0f960eac186812e80931d5c3d880d5002500e608d83270111004e174836106c6015c42087570232004c3e58187132900c600087570f62035430c880306fe00ec42e85a70a5a00c43bb810715c200e451c86d702ce034c1ac8569032900e600080d50bea08344b580b719a500c6000852d0b4e0004024822301aa0dfc01681990232051401c87cb087201342bd80d104ca00c403a404d82920242006c0010342115402483330019004617481a108aa09cc243400d80d213140068010808b12b41cc83f6808700041d58361036d00fe00087cb00762174083803e8077027c0874039800201240cc8145005a0c4c1cb86490442091c033806100e21caa018c57700cd00b60a280490126013200ac6070c1e02041c3400f804a079a000c123001e000400a832505fe028a00ac00f00020b4c01c817c8003003c17f8015005a01f401887b101c22f4c07580a702de200c3bb800105320bb41c885fb0326062c1708a1502761bdc13d82770bae050c33383ed08cd00c6007801500fa00b43d8823702a500b600a80f5001d00560be8015001e15fc1748261080a04ba00ac0150fc6003c2bf802d01f6200c3d882bb10321ddc070854900aa0b6c1ae8ae112ea2c6c09280f10a2a0c7c21881f510ba020c11781c703820a4c0ad83b6805b003c3d8835d057603840318777100603a400a86170afe0bfc0808ae1021e21740fd8001005a07d410c84370cd2145c42083d1119605c44ec80f709360ee452580310bea18e41778c2703b900c633186d706b215ec1498acd011d00b6074857f0202039c28c80c7086d008e04d814d011d007e320829d0c9d003e091800e8023007c076400f801e00441ea8101005a008c0be402d801e004401f4023826e0d8416a89ad0c26060c07283b500f207c2008c00f0202008c03580950f961ddc40186170576035c01d81a50002010c5708439042e1b9c381803110820f6424e8155103201544b180bd002206cc57785cf0541008e0078109005a1f8c24f8162801f1ec400787cb13da0f545e982e900f5003e3d88045046e008c40187cb0fc61ddc07082c9001e20640cb888305de06fc0e381c100a2217402181150eae068405280530282115c04c811d0206027204cc0d30c720812029c46908ee0b2407082ef038e06fc44181970132047404e80a1091e1264245835701fe033402940a1887a028410585d88133034c31c85670ad202640558c270df9029640c8043032e200c2bd80a5023a02740788103108211dc23d845d0e19027616480e10e8a075422c81570171014606f81d100ca02b2007c0e907c61f2c16480e10eee08dc3f18803021e21742a280e3110622040df81c10086003c3ab81a108aa01442bd80b102820aac0af8499028e123c21e815b015e0a6c5cf809c80a303a4079808f12860502007c00f1719008e3d887cb046e1f8c011881901f2200c111814501b2049c2a181350af605240288757034201ca028c54301c210e404885a5016e096c02889a68047088c1f18022814f037c09080a680f70d841b1807b025f12b402f40538462014c216412187ca0af403282e481c7038c13a4117877a038c4654053859e07dc0298289061100461de801080430e3c010410f871e11240e880650bcd029e053810107ca0af408b846a814f0f5408083e5057a) (ReplayFast.packedGroup 5 0x40018af50272001c002800d004a0bca001c007001600940028001026e0b5401781690006006400f825501b9001e091800700ca0014000813705aa00bc44d8009003d003609b82d5005e226c00d8009801a094c12a801701b900160008013005500060008009001e0012000c0090f620d1c0028011002a0074070840d05da200c3bb81c70bf21f44170890b0002105a00ec0090f620d1c067822301c204b420682ed10061f2c165801d0262044a001c8e10005007e2908002800f001c0b7401d8052000a000c1950001006e00180071715006610f8000802f1ad400040158c320002009c331000500462968000801b0c9400140098246002a002c007000a074c0b740058022002c00281cf000e000c0b78009057a0034085837300850046003800100160014004816f039e0af40098257001a004401087ca8023000c23b83ad0219003606480c10195002e00387e2800b001c0b781d3000e0004005816f000a0bfc30c800d002206a40e78077068e004c12b801510060444420845707a6128c4ec80cf022e0072009c003057a019415381288023001c000800b001a05bc002801105fe1864395801b0026095c0e7801500320d1c00b88030222210422b83d305d6128c4ec80cf003b05b40824019800e000412b8015075605bc15e86190f421e9c29783d313b21264078827d043a0b6c1b9831e802b000c23b83008023000c027823f01920cac01b820107610016003816f03a6004400a87770f96001c0b782bd00ca08d40028449013e177200ac00700060cd4020800d800e1182002c007000205bc15e8005069227d4003816f046a0af43d0800d0f4e0d84219401380ca027c0114011800e05bc032804f028a08fc06480130762030406585e1057a005400c802d002100660008427079a099c20880b2802b0004001840f08360f3421d806900dd004e0018001028a017401a82c3048d003600081ff046a004a001c00d00060aea006c00708a2001c15f800b8246090c003c00b00b6003400a8031002a0ba457a8001000e009c1118015057600742e4807f00321684174800b055e10cc30383cf026e02fa00ec00104460ba4019801d170a0924043801e804f00541748af5004d00760d2800a802b005409187ca802b000400a800b020e00740008107004f009c0054015895621741c780148067001c40c8249102d009e1348776802b00040058065026e074413283ef008a05ac12c808b0876124a006c0850017002c006801505d2016200ac00d0342002c17480150066009c139823a8067002c018c0330f95009e17480070066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480165 : (runProg 6 (evenMask 217) (s2480165,get4 s2480165 0) p2480165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  intro h3 h14 h22 h28 h42 h44 h46 h58 h60 h64 h93 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u45 := (R u46 (R u42 (R u14 Z2336 14) 42) 46)
  have u48 := (R u46 (R u42 (R u14 Z2342 14) 42) 46)
  have u38 := (R u46 (R u42 (R u14 Z2347 14) 42) 46)
  have u62 := (R u46 (R u42 (R u14 Z2348 14) 42) 46)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480165 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4096,(R u1 Z6 1),(R u1 Z6 1)⟩,Z932,Z1868,(R u121 Z2936 121)⟩,⟨(R u71 Z320 71),(R u71 Z1165 71),Z2254,Z3299⟩,⟨Z509,Z1352,(R Z2616 u179 179),Z3756⟩,⟨(R u71 Z748 71),Z1608,(R (R (R Z2778 u22 22) u38 38) u62 62),(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4118 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R u101 Z1934 101),(R u57 Z3011 57)⟩,⟨(R u71 Z364 71),(R Z1205 u22 22),Z2409,Z3327⟩,⟨Z551,Z1421,Z2646,Z3910⟩,⟨Z803,(R Z1655 u94 94),Z2806,Z4022⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4145 u62 62),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1008,(R (R Z2033 u38 38) u48 48),(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u65 Z424 65),Z1228,(R Z2485 u110 110),Z3446⟩,⟨Z594,(R (R u93 Z1496 93) u94 94),Z2663,Z3945⟩,⟨Z866,(R u42 Z1732 42),Z2850,Z4042⟩⟩,⟨⟨⟨Z183,(R Z4167 u62 62),Z183,Z183⟩,Z1109,(R u121 Z2109 121),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u42 (R u14 Z459 14) 42),(R u121 (R u93 Z1279 93) 121),Z2551,Z3644⟩,⟨(R (R u14 Z673 14) u142 142),(R u93 Z1582 93),(R Z2695 u124 124),Z3984⟩,⟨Z902,Z1817,Z2908,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4102,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z943 u3 3),(R u37 Z1883 37),(R u121 Z2940 121)⟩,⟨(R u71 Z331 71),(R u71 Z1172 71),(R (R Z2270 u106 106) u124 124),Z3306⟩,⟨(R Z519 u3 3),(R (R Z1363 u28 28) u155 155),Z2623,Z3820⟩,⟨(R u14 Z759 14),(R (R Z1627 u28 28) u160 160),Z2786,(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4122,(R u1 Z44 1),(R u1 Z44 1)⟩,Z982,(R Z1957 u110 110),(R u57 Z3015 57)⟩,⟨(R u71 Z369 71),Z1213,Z2415,Z3359⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1426,Z2650,Z3920⟩,⟨Z811,(R u37 (R u1 Z1666 1) 37),Z2813,(R Z4027 u48 48)⟩⟩,⟨⟨⟨Z155,(R Z4149 u48 48),Z155,Z155⟩,Z1020,Z2054,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u14 Z441 14),(R u57 Z1239 57),(R u57 Z2490 57),Z3501⟩,⟨Z598,Z1553,(R u60 Z2667 60),Z3949⟩,⟨Z879,Z1754,Z2859,Z4046⟩⟩,⟨⟨Z187,(R Z1126 u94 94),Z2170,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R Z488 u78 78) u106 106),Z1305,(R (R Z2565 u58 58) u178 178),Z3661⟩,⟨(R u7 Z714 7),Z1586,(R u37 Z2706 37),Z3988⟩,⟨Z906,Z1828,(R u57 Z2919 57),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4107 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,(R u101 Z1892 101),(R u121 Z2944 121)⟩,⟨(R u7 Z339 7),Z1187,(R u101 Z2317 101),(R Z3316 u124 124)⟩,⟨Z526,Z1378,Z2633,Z3854⟩,⟨(R u14 Z770 14),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2792,(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4128 u62 62),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),(R u121 Z3039 121)⟩,⟨(R u1 Z389 1),Z1220,Z2432,Z3384⟩,⟨Z577,Z1434,Z2654,Z3930⟩,⟨(R Z833 u145 145),(R u101 (R u65 Z1692 65) 101),Z2829,(R Z4032 u62 62)⟩⟩,⟨⟨⟨Z159,Z4154,Z159,Z159⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),Z2060,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u42 (R u14 Z447 14) 42),(R u57 Z1251 57),(R u57 Z2503 57),Z3521⟩,⟨(R u93 Z641 93),Z1562,Z2679,Z3954⟩,⟨(R Z887 u22 22),Z1765,(R (R Z2880 u64 64) u184 184),Z4066⟩⟩,⟨⟨Z289,(R u7 Z1135 7),(R (R Z2194 u44 44) u171 171),Z3260⟩,⟨Z493,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2588 u122 122),Z3670⟩,⟨(R Z728 u143 143),(R u93 Z1591 93),(R u101 Z2732 101),Z3993⟩,⟨Z910,(R (R Z1842 u44 44) u164 164),(R u57 Z2923 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4112 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z961,(R u101 Z1899 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z343 7),Z1200,Z2382,Z3321⟩,⟨Z540,Z1390,Z2642,Z3900⟩,⟨Z791,Z1649,Z2796,Z4017⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4140 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1002,(R u101 (R u71 Z1999 71) 101),(R u57 Z3116 57)⟩,⟨(R Z410 u137 137),Z1224,Z2478,Z3390⟩,⟨Z586,(R Z1445 u124 124),(R u60 Z2658 60),Z3940⟩,⟨(R u65 Z853 65),Z1712,Z2837,Z4037⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4160 u62 62),(R Z164 u3 3),(R Z164 u3 3)⟩,(R u93 Z1058 93),(R u57 (R u42 Z2074 42) 57),Z3211⟩,⟨(R u42 Z455 42),(R u121 Z1271 121),(R u121 Z2525 121),Z3613⟩,⟨(R u46 (R u14 Z665 14) 46),(R Z1574 u29 29),Z2686,Z3959⟩,⟨Z895,(R Z1791 u3 3),(R (R Z2885 u64 64) u184 184),Z4071⟩⟩,⟨⟨(R u7 Z306 7),(R u7 Z1148 7),Z2219,Z3292⟩,⟨Z499,(R Z1338 u122 122),(R Z2592 u122 122),Z3696⟩,⟨(R u71 Z740 71),Z1597,Z2748,Z3998⟩,⟨Z921,Z1861,(R u57 Z2927 57),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4099 u62 62),(R u1 Z15 1),(R u1 Z15 1)⟩,Z935,Z1869,(R u121 Z2937 121)⟩,⟨(R u71 Z321 71),(R u71 Z1167 71),Z2256,Z3300⟩,⟨Z512,Z1355,(R Z2618 u179 179),Z3757⟩,⟨(R u71 Z749 71),Z1609,Z2781,(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4119 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,Z970,(R u101 Z1935 101),(R u57 Z3012 57)⟩,⟨(R u71 Z365 71),Z1209,Z2411,Z3328⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1422,Z2647,Z3914⟩,⟨Z804,(R Z1656 u94 94),Z2807,Z4023⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4146,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1017,(R (R Z2035 u38 38) u48 48),(R u121 Z3142 121)⟩,⟨(R u65 Z431 65),Z1231,Z2486,Z3488⟩,⟨Z595,(R (R u93 Z1497 93) u94 94),(R u60 Z2664 60),Z3946⟩,⟨Z868,(R Z1735 u38 38),Z2855,(R Z4043 u48 48)⟩⟩,⟨⟨Z184,(R Z1123 u94 94),(R Z2112 u106 106),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u42 Z460 42),(R u121 (R u93 Z1280 93) 121),Z2560,Z3645⟩,⟨Z705,(R u93 Z1583 93),(R Z2698 u124 124),Z3985⟩,⟨Z903,Z1818,Z2909,(R Z4077 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4103,(R u65 Z22 65),(R u65 Z22 65)⟩,Z944,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R u121 Z2941 121)⟩,⟨(R u71 Z332 71),(R u71 Z1174 71),(R (R Z2272 u106 106) u124 124),Z3310⟩,⟨Z522,(R (R Z1364 u28 28) u155 155),Z2624,Z3823⟩,⟨(R u14 Z761 14),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2788,(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4123,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z992 u28 28) u148 148),Z1958,(R u121 Z3036 121)⟩,⟨(R u71 Z370 71),Z1215,Z2418,Z3372⟩,⟨Z573,Z1428,Z2651,Z3924⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1672 1) 37),Z2815,Z4028⟩⟩,⟨⟨⟨Z156,(R (R Z4151 u48 48) u62 62),Z156,Z156⟩,Z1021,Z2055,(R u121 (R u93 Z3150 93) 121)⟩,⟨Z443,(R u57 Z1244 57),(R u57 Z2493 57),Z3503⟩,⟨Z599,Z1558,Z2674,Z3950⟩,⟨Z880,Z1757,Z2862,(R Z4048 u62 62)⟩⟩,⟨⟨Z189,(R Z1127 u94 94),Z2188,(R Z3237 u191 191)⟩,⟨(R (R Z489 u78 78) u106 106),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2567 u58 58) u178 178),Z3663⟩,⟨(R u7 Z722 7),Z1588,(R u37 Z2712 37),Z3989⟩,⟨Z907,Z1830,(R u57 Z2920 57),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4108,(R u65 Z31 65),(R u65 Z31 65)⟩,Z950,(R u101 Z1895 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u7 Z340 7),Z1189,(R u101 Z2320 101),Z3317⟩,⟨Z529,Z1384,Z2636,Z3866⟩,⟨(R u14 Z772 14),Z1637,Z2793,(R Z4013 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4129 u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,Z997,(R u37 (R u7 Z1974 7) 37),(R u121 Z3040 121)⟩,⟨(R u1 Z398 1),Z1221,Z2434,Z3385⟩,⟨Z579,Z1437,(R u60 Z2655 60),Z3932⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1698 65) 101),Z2830,Z4033⟩⟩,⟨⟨⟨Z160,(R Z4156 u62 62),Z160,Z160⟩,(R u93 Z1051 93),Z2061,(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨(R u14 Z451 14),(R u121 Z1265 121),(R u121 Z2516 121),Z3545⟩,⟨(R u93 Z644 93),Z1563,Z2680,Z3955⟩,⟨Z891,Z1773,(R (R Z2881 u64 64) u184 184),Z4067⟩⟩,⟨⟨Z292,(R u7 Z1137 7),(R (R Z2195 u44 44) u171 171),Z3261⟩,⟨Z494,Z1328,(R Z2589 u122 122),Z3689⟩,⟨(R u71 Z733 71),(R u93 Z1592 93),(R u101 Z2736 101),Z3994⟩,⟨Z914,(R (R Z1843 u44 44) u164 164),(R u57 Z2924 57),(R Z4089 u48 48)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4113,Z35,Z35⟩,Z964,(R u101 Z1901 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u7 Z344 7),Z1201,Z2401,Z3322⟩,⟨Z541,Z1391,Z2643,(R Z3902 u22 22)⟩,⟨Z794,Z1652,Z2797,Z4019⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4141,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1003,(R u101 (R u71 Z2000 71) 101),(R u121 Z3132 121)⟩,⟨(R u65 Z415 65),Z1225,(R Z2482 u110 110),Z3424⟩,⟨Z588,(R Z1446 u124 124),Z2660,(R Z3941 u22 22)⟩,⟨(R u65 Z856 65),(R u42 Z1726 42),Z2839,Z4038⟩⟩,⟨⟨⟨Z179,Z4161,Z179,Z179⟩,(R u93 Z1060 93),(R u57 Z2080 57),Z3225⟩,⟨(R u42 Z456 42),(R u121 (R u93 Z1274 93) 121),(R u121 Z2529 121),Z3632⟩,⟨(R u46 (R u14 Z668 14) 46),(R Z1579 u29 29),Z2689,(R Z3980 u22 22)⟩,⟨Z897,Z1799,Z2889,(R Z4072 u48 48)⟩⟩,⟨⟨(R u7 Z315 7),(R u7 Z1149 7),Z2220,Z3293⟩,⟨Z500,(R (R Z1339 u94 94) u122 122),(R Z2593 u122 122),Z3752⟩,⟨(R u71 Z742 71),Z1598,Z2753,(R Z3999 u22 22)⟩,⟨Z922,Z1865,(R u57 Z2928 57),Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4100 u62 62),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R Z938 u3 3),Z1870,(R u121 Z2938 121)⟩,⟨(R u71 Z327 71),(R u71 Z1169 71),Z2258,Z3304⟩,⟨(R Z514 u3 3),Z1358,(R Z2619 u179 179),Z3810⟩,⟨(R u71 Z751 71),Z1614,Z2783,(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4120,(R u1 Z42 1),(R u1 Z42 1)⟩,Z971,(R u101 Z1937 101),(R u57 Z3013 57)⟩,⟨(R u71 Z366 71),Z1210,Z2412,Z3351⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1423,Z2648,Z3916⟩,⟨(R Z806 u78 78),Z1657,Z2808,Z4024⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4147 u48 48),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1018,Z2051,(R u121 Z3143 121)⟩,⟨Z436,Z1232,(R Z2487 u110 110),Z3495⟩,⟨Z596,(R (R u93 Z1498 93) u94 94),(R u60 Z2665 60),Z3947⟩,⟨Z873,Z1750,Z2856,Z4044⟩⟩,⟨⟨Z185,(R Z1124 u94 94),(R u46 (R u42 Z2122 42) 46),(R (R Z3234 u64 64) u191 191)⟩,⟨Z469,Z1288,(R (R Z2562 u58 58) u178 178),Z3649⟩,⟨(R u7 Z710 7),Z1584,(R Z2699 u124 124),Z3986⟩,⟨Z904,Z1822,Z2910,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4104,(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,(R u101 Z1889 101),(R u121 Z2942 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1175 71),(R (R Z2275 u106 106) u124 124),(R Z3312 u124 124)⟩,⟨Z523,(R (R Z1365 u28 28) u155 155),Z2630,Z3824⟩,⟨Z764,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2790,(R (R Z4010 u22 22) u48 48)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4124,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),(R u121 Z3037 121)⟩,⟨Z386,Z1217,Z2420,Z3373⟩,⟨Z574,Z1431,(R u60 Z2652 60),(R Z3926 u48 48)⟩,⟨(R u1 Z819 1),(R u37 (R u1 Z1677 1) 37),Z2817,Z4029⟩⟩,⟨⟨⟨Z157,(R Z4152 u48 48),Z157,Z157⟩,Z1022,Z2056,Z3186⟩,⟨(R u42 Z444 42),(R u57 Z1245 57),(R u57 Z2497 57),Z3505⟩,⟨(R (R (R Z625 u5 5) u29 29) u45 45),Z1559,Z2676,Z3952⟩,⟨Z884,(R Z1760 u106 106),Z2863,Z4049⟩⟩,⟨⟨(R (R (R Z270 u5 5) u22 22) u38 38),(R Z1128 u94 94),(R (R Z2191 u44 44) u171 171),Z3258⟩,⟨(R (R Z491 u78 78) u106 106),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2580,Z3665⟩,⟨(R u7 Z723 7),Z1589,(R Z2722 u181 181),Z3991⟩,⟨Z908,Z1831,(R u57 Z2921 57),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4109,(R u65 Z32 65),(R u65 Z32 65)⟩,Z952,(R u101 Z1896 101),Z2999⟩,⟨(R u7 Z341 7),Z1191,(R u101 Z2322 101),Z3318⟩,⟨Z535,Z1388,Z2639,Z3868⟩,⟨Z775,Z1639,Z2794,(R (R Z4015 u22 22) u62 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4130,(R u65 Z68 65),(R u65 Z68 65)⟩,Z999,(R u101 (R u71 Z1988 71) 101),(R u121 Z3041 121)⟩,⟨(R u1 Z401 1),Z1222,Z2467,Z3386⟩,⟨Z580,(R Z1442 u124 124),(R u60 Z2656 60),(R Z3936 u62 62)⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1703 65) 101),Z2833,Z4035⟩⟩,⟨⟨⟨Z161,Z4157,Z161,Z161⟩,(R u93 Z1054 93),Z2064,(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨(R u14 Z452 14),(R u121 (R u93 Z1268 93) 121),(R u121 Z2519 121),Z3547⟩,⟨(R (R Z647 u69 69) u78 78),Z1571,Z2683,Z3956⟩,⟨Z892,(R Z1787 u3 3),(R (R Z2883 u64 64) u184 184),Z4068⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u7 Z1139 7),Z2217,Z3262⟩,⟨Z496,(R (R Z1336 u94 94) u122 122),Z2590,Z3690⟩,⟨(R u71 Z736 71),(R u93 Z1594 93),(R u101 Z2742 101),Z3995⟩,⟨Z917,(R (R Z1844 u44 44) u164 164),(R u57 Z2925 57),(R Z4090 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4116,(R u1 Z36 1),(R u1 Z36 1)⟩,Z966,(R u101 (R Z1904 u69 69) 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z360 u136 136),Z1202,(R (R Z2404 u45 45) u48 48),Z3323⟩,⟨Z545,Z1392,Z2644,Z3904⟩,⟨Z801,(R Z1653 u94 94),Z2798,Z4020⟩⟩,⟨⟨⟨Z87,Z4142,Z87,Z87⟩,Z1004,Z2011,(R u121 Z3136 121)⟩,⟨(R u65 Z418 65),Z1226,(R Z2483 u110 110),Z3425⟩,⟨Z590,(R (R u93 Z1494 93) u94 94),(R u60 Z2661 60),Z3942⟩,⟨Z859,(R u42 Z1727 42),Z2841,Z4039⟩⟩,⟨⟨⟨Z181,(R Z4163 u62 62),Z181,Z181⟩,(R u93 Z1064 93),(R u121 Z2102 121),Z3227⟩,⟨(R u14 Z457 14),(R u121 Z1276 121),Z2537,Z3633⟩,⟨(R u46 (R u14 Z671 14) 46),(R u93 Z1580 93),Z2692,Z3981⟩,⟨Z899,Z1813,Z2906,Z4073⟩⟩,⟨⟨(R u7 Z316 7),(R u71 Z1161 71),Z2221,Z3294⟩,⟨Z503,(R (R Z1340 u94 94) u122 122),Z2594,Z3753⟩,⟨(R u71 Z745 71),Z1604,Z2754,(R Z4000 u22 22)⟩,⟨Z924,Z1866,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4101,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z940 u3 3),(R u37 Z1880 37),(R u121 Z2939 121)⟩,⟨(R u71 Z330 71),(R u71 Z1171 71),Z2267,Z3305⟩,⟨(R Z515 u3 3),(R (R Z1362 u28 28) u155 155),(R Z2620 u179 179),Z3816⟩,⟨Z758,Z1620,Z2784,(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4121,(R u1 Z43 1),(R u1 Z43 1)⟩,Z973,(R u101 Z1938 101),(R u57 Z3014 57)⟩,⟨(R u71 Z368 71),Z1212,Z2414,Z3353⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1425,(R u60 Z2649 60),Z3919⟩,⟨(R Z808 u78 78),(R Z1658 u94 94),Z2811,Z4026⟩⟩,⟨⟨⟨Z141,(R Z4148 u48 48),Z141,Z141⟩,Z1019,Z2052,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z440,Z1235,Z2488,Z3500⟩,⟨Z597,(R u14 Z1512 14),Z2666,Z3948⟩,⟨Z878,Z1751,Z2858,Z4045⟩⟩,⟨⟨Z186,Z1125,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R (R Z3235 u64 64) u191 191)⟩,⟨Z480,Z1293,(R (R Z2563 u58 58) u178 178),Z3651⟩,⟨(R u7 Z713 7),Z1585,(R u37 Z2703 37),Z3987⟩,⟨Z905,Z1825,Z2911,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4106,(R u65 Z25 65),(R u65 Z25 65)⟩,Z947,(R u101 Z1891 101),(R u121 Z2943 121)⟩,⟨Z334,Z1182,(R u101 Z2313 101),(R Z3315 u124 124)⟩,⟨Z525,(R (R Z1366 u28 28) u155 155),Z2632,Z3825⟩,⟨(R u14 Z769 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2791,(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4125,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),(R u121 Z3038 121)⟩,⟨Z387,Z1219,Z2430,Z3382⟩,⟨Z576,Z1432,Z2653,Z3928⟩,⟨(R u1 Z827 1),(R u37 (R u1 Z1678 1) 37),Z2824,Z4030⟩⟩,⟨⟨⟨Z158,Z4153,Z158,Z158⟩,Z1023,Z2057,(R (R Z3205 u110 110) u122 122)⟩,⟨(R u14 Z446 14),(R u57 Z1250 57),(R u57 Z2499 57),Z3506⟩,⟨(R u93 Z637 93),Z1560,Z2677,(R Z3953 u48 48)⟩,⟨(R Z885 u22 22),(R Z1763 u106 106),Z2869,Z4065⟩⟩,⟨⟨Z285,Z1129,(R (R Z2193 u44 44) u171 171),Z3259⟩,⟨(R (R Z492 u78 78) u106 106),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2586,Z3668⟩,⟨(R u7 Z725 7),(R u93 Z1590 93),(R u101 Z2729 101),(R Z3992 u48 48)⟩,⟨Z909,(R (R Z1839 u44 44) u164 164),(R u57 Z2922 57),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4110,(R u65 Z33 65),(R u65 Z33 65)⟩,Z958,(R u101 Z1898 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z342 7),Z1199,(R Z2325 u110 110),Z3319⟩,⟨Z538,Z1389,Z2641,Z3896⟩,⟨Z790,Z1641,Z2795,(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4131,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1000,(R u101 (R u71 Z1997 71) 101),Z3105⟩,⟨(R u1 Z402 1),Z1223,Z2469,Z3388⟩,⟨Z584,(R Z1444 u124 124),Z2657,Z3938⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1704 65) 101),Z2834,Z4036⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4158,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1056,(R u57 (R u42 Z2067 42) 57),(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨(R u42 (R u14 Z453 14) 42),(R u121 Z1270 121),(R u121 Z2523 121),Z3610⟩,⟨(R u46 (R u14 Z662 14) 46),Z1572,Z2685,(R Z3958 u62 62)⟩,⟨Z894,(R Z1788 u3 3),(R (R Z2884 u64 64) u184 184),Z4069⟩⟩,⟨⟨(R u7 Z305 7),(R u7 Z1146 7),Z2218,Z3263⟩,⟨Z497,(R (R Z1337 u94 94) u122 122),(R Z2591 u122 122),Z3691⟩,⟨(R u71 Z739 71),(R u93 Z1595 93),(R u101 Z2745 101),(R Z3997 u62 62)⟩,⟨Z919,Z1852,(R u57 Z2926 57),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4117,(R u1 Z37 1),(R u1 Z37 1)⟩,Z968,(R u101 Z1932 101),(R u57 Z3010 57)⟩,⟨(R u71 Z362 71),(R Z1203 u22 22),(R (R Z2406 u45 45) u48 48),Z3325⟩,⟨Z546,Z1393,Z2645,Z3906⟩,⟨Z802,(R Z1654 u94 94),Z2799,Z4021⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4143,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1005,Z2030,(R u121 Z3137 121)⟩,⟨(R u65 Z422 65),Z1227,(R Z2484 u110 110),Z3427⟩,⟨Z593,(R (R u93 Z1495 93) u94 94),(R u60 Z2662 60),Z3943⟩,⟨Z864,Z1728,Z2843,Z4040⟩⟩,⟨⟨⟨Z182,Z4164,Z182,Z182⟩,(R Z1072 u69 69),(R u121 Z2106 121),Z3231⟩,⟨(R u42 (R u14 Z458 14) 42),(R u121 Z1277 121),Z2541,Z3635⟩,⟨(R u46 (R u14 Z672 14) 46),(R u93 Z1581 93),(R Z2694 u124 124),Z3982⟩,⟨Z901,Z1814,Z2907,Z4074⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u71 Z1163 71),Z2222,Z3298⟩,⟨Z505,Z1341,(R Z2615 u179 179),Z3754⟩,⟨(R u71 Z746 71),Z1606,(R (R (R Z2777 u22 22) u38 38) u62 62),(R Z4002 u22 22)⟩,⟨Z926,Z1867,(R u121 Z2935 121),Z4095⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480165 ok2480165)
