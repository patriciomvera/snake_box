import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (lf 1106053) (lf 1581121) (lf 11543830572) (lf 1106053)) (node (lf 85771907383428) (lf 132506252353681) (lf 15302312036) (lf 85771907383428)) (node (lf 53328528777241) (lf 60480119693382) (lf 139652339056726) (lf 53328528777241)) (node (lf 4228243495) (lf 4132570630350539702318) (lf 4228243495) (lf 4228243495))) (node (node (lf 1122313) (lf 1630279) (lf 12483493912) (lf 1122313)) (node (lf 2147688470) (lf 119311374549144) (lf 17047175294) (lf 2147688470)) (node (lf 123705863938201) (lf 7047258185) (lf 123705863938201) (lf 123705863938201)) (node (lf 288257317273960464) (lf 132507192074417) (lf 288257317273960464) (lf 288257317273960464))) (node (node (lf 112711552966797) (lf 972891882211819656) (lf 105563585773596) (lf 112711552966797)) (node (lf 102815008792731) (lf 53332690001951) (lf 15436636262) (lf 102815008792731)) (node (lf 12282355879) (lf 16040943787) (lf 12282355879) (lf 12282355879)) (node (lf 132504104607889) (lf 17249050861) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 3288604689) (lf 647239) (lf 13892943916) (lf 3288604689)) (node (lf 4228128799) (lf 6510223393) (lf 15034081376) (lf 4228128799)) (node (lf 129205167055019) (lf 132507057823949) (lf 129205167055019) (lf 129205167055019)) (node (lf 12550750362) (lf 141304359002337) (lf 12550750362) (lf 12550750362)))) (node (node (node (lf 1335431) (lf 4362469408) (lf 13422878792) (lf 1335431)) (node (lf 5771608087) (lf 6308945942) (lf 17047142526) (lf 5771608087)) (node (lf 53328528744465) (lf 60480052314150) (lf 138553498501216) (lf 53328528744465)) (node (lf 11879702695) (lf 132507192058031) (lf 11879702695) (lf 11879702695))) (node (node (lf 10268778629) (lf 127008023060679) (lf 10201194520) (lf 10268778629)) (node (lf 101715094462613) (lf 794715) (lf 117660629778496) (lf 101715094462613)) (node (lf 106113677861009) (lf 16175145191) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953460911) (lf 132507057660081) (lf 12953460911) (lf 12953460911))) (node (node (lf 42884040736784) (lf 876635) (lf 117658213859356) (lf 42884040736784)) (node (lf 837756402579759250) (lf 3542202753600629358622) (lf 13422420040) (lf 837756402579759250)) (node (lf 12416508041) (lf 68726792478821) (lf 12416508041) (lf 12416508041)) (node (lf 101167352037526) (lf 2089087) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 10805715085) (lf 1695943) (lf 126455380754476) (lf 10805715085)) (node (lf 6375858207) (lf 141302345490641) (lf 15436734566) (lf 6375858207)) (node (lf 97318390292621) (lf 132507057627309) (lf 97318390292621) (lf 97318390292621)) (node (lf 103916399599773) (lf 141304358772929) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 9463472261) (lf 1153027620096901296) (lf 15301927012) (lf 9463472261)) (node (lf 100615985504407) (lf 122060287959190) (lf 1523791) (lf 100615985504407)) (node (lf 88521357631641) (lf 1071984270166769830) (lf 138553766936676) (lf 88521357631641)) (node (lf 16040452263) (lf 1974385) (lf 16040452263) (lf 16040452263))) (node (node (lf 13490069641) (lf 1646665) (lf 125354526933016) (lf 13490069641)) (node (lf 119309428007061) (lf 8389353501) (lf 131954281152576) (lf 119309428007061)) (node (lf 8264866511433774596240) (lf 15638241481) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 11879686289) (lf 8892402629997261095088) (lf 11879686289) (lf 11879686289))) (node (node (lf 1695903) (lf 1794255) (lf 131951865233436) (lf 1695903)) (node (lf 88521223397525) (lf 140202833862871) (lf 125357748158536) (lf 88521223397525)) (node (lf 127555161342088) (lf 68727060930605) (lf 127555161342088) (lf 127555161342088)) (node (lf 106115288719513) (lf 8523595838) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 10134659219) (lf 62128917192721) (lf 1523894) (lf 10134659219)) (node (lf 10671579287) (lf 1153045214564909216) (lf 16913129596) (lf 10671579287)) (node (lf 1062952877965025450) (lf 8855504637150434525356) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 139101174472877) (lf 141303419248833) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 1122439) (lf 9445602263833815416992) (lf 17046757502) (lf 1122439)) (node (lf 6715326495144419672198) (lf 123709622509721) (lf 15302344804) (lf 6715326495144419672198)) (node (lf 123705863954585) (lf 57731273498697) (lf 139653412798566) (lf 123705863954585)) (node (lf 35737416605713) (lf 508967238012370992) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 95117487743109) (lf 5436416009) (lf 139648178307096) (lf 95117487743109)) (node (lf 7969822186296669536392) (lf 1024029) (lf 1695939) (lf 7969822186296669536392)) (node (lf 819244) (lf 7449976939) (lf 819244) (lf 819244)) (node (lf 132503030833297) (lf 2072805) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 3288473613) (lf 15906513101) (lf 12483657772) (lf 3288473613)) (node (lf 846764701413228684) (lf 1843297) (lf 139651399532616) (lf 846764701413228684)) (node (lf 1400875) (lf 132507057873069) (lf 1400875) (lf 1400875)) (node (lf 12617998506) (lf 17181958366) (lf 12617998506) (lf 12617998506))) (node (node (lf 86321931657363) (lf 132506252353741) (lf 1491023) (lf 86321931657363)) (node (lf 35736342749209) (lf 860261) (lf 125358687682646) (lf 35736342749209)) (node (lf 1433647) (lf 62129856897071) (lf 1433647) (lf 1433647)) (node (lf 69823350956079) (lf 1157564758318907584) (lf 69823350956079) (lf 69823350956079))))) (node (node (node (node (lf 1204357) (lf 35738356162593) (lf 1491079) (lf 1204357)) (node (lf 85772108734596) (lf 8855446076609906966672) (lf 15436529766) (lf 85772108734596)) (node (lf 35736342732817) (lf 60480119693350) (lf 125359358771296) (lf 35736342732817)) (node (lf 7449468967) (lf 132507192090855) (lf 7449468967) (lf 7449468967))) (node (node (lf 4831969289) (lf 56630687899719) (lf 105563317338136) (lf 4831969289)) (node (lf 1677901832) (lf 778331) (lf 13087801408) (lf 1677901832)) (node (lf 106113677893777) (lf 7584161865) (lf 106113677893777) (lf 106113677893777)) (node (lf 504430099387744272) (lf 141303419363505) (lf 504430099387744272) (lf 504430099387744272))) (node (node (lf 253969) (lf 1044949476249747592) (lf 13087506460) (lf 253969)) (node (lf 102814874558611) (lf 69825498701855) (lf 16107724912) (lf 102814874558611)) (node (lf 15503646887) (lf 1941613) (lf 15503646887) (lf 15503646887)) (node (lf 101167352037526) (lf 17249050813) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 5436088337) (lf 778319) (lf 117659287601196) (lf 5436088337)) (node (lf 6375612447) (lf 53332622835744) (lf 15301640271) (lf 6375612447)) (node (lf 129205167022243) (lf 132507057823917) (lf 129205167022243) (lf 129205167022243)) (node (lf 106115557187757) (lf 141304359002305) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 1597587) (lf 141300197728433) (lf 1695879) (lf 1597587)) (node (lf 87421443301523) (lf 5839044630) (lf 12886425664) (lf 87421443301523)) (node (lf 53330676293657) (lf 130857454854342) (lf 139653010145376) (lf 53330676293657)) (node (lf 16040468655) (lf 140203907735727) (lf 16040468655) (lf 16040468655))) (node (node (lf 13490004101) (lf 7896134315035445444742) (lf 13892780056) (lf 13490004101)) (node (lf 119307280507029) (lf 8389402715) (lf 123158187999296) (lf 119307280507029)) (node (lf 123705863905425) (lf 15638257865) (lf 123705863905425) (lf 123705863905425)) (node (lf 16174686383) (lf 141303419314353) (lf 16174686383) (lf 16174686383))) (node (node (lf 1302673) (lf 7114276942) (lf 123155772080156) (lf 1302673)) (node (lf 981871590655615122) (lf 123710025195735) (lf 13893173320) (lf 981871590655615122)) (node (lf 15637880999) (lf 68726792478765) (lf 15637880999) (lf 15637880999)) (node (lf 101167352037526) (lf 69826438225983) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 11879587985) (lf 1827023) (lf 131952938975276) (lf 11879587985)) (node (lf 10805829787) (lf 123709622460577) (lf 16107044943) (lf 10805829787)) (node (lf 130303739125901) (lf 139104127590605) (lf 130303739125901) (lf 130303739125901)) (node (lf 139100906021037) (lf 141304224686305) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 10000343173) (lf 1153027620096901280) (lf 15436144742) (lf 10000343173)) (node (lf 118209782161559) (lf 118761685827734) (lf 1695930) (lf 118209782161559)) (node (lf 106113677910173) (lf 1908841) (lf 139653278580836) (lf 106113677910173)) (node (lf 1450033) (lf 508967238281003088) (lf 1450033) (lf 1450033))) (node (node (lf 13490135177) (lf 4899528713) (lf 126454038577176) (lf 13490135177)) (node (lf 6789122479188201341064) (lf 1024097) (lf 138551351017536) (lf 6789122479188201341064)) (node (lf 11476983971) (lf 16175145161) (lf 11476983971) (lf 11476983971)) (node (lf 16174686381) (lf 9445818464107209818288) (lf 16174686381) (lf 16174686381))) (node (node (lf 1695919) (lf 1925327) (lf 138548935098396) (lf 1695919)) (node (lf 88521223397517) (lf 140202833862815) (lf 126457259802696) (lf 88521223397517)) (node (lf 127555698213000) (lf 68726792429613) (lf 127555698213000) (lf 127555698213000)) (node (lf 12416639129) (lf 69826371108926) (lf 12416639129) (lf 12416639129))) (node (node (lf 10403094675) (lf 432390099683573776) (lf 12886392896) (lf 10403094675)) (node (lf 14966579355) (lf 1153045214564843680) (lf 17046683727) (lf 14966579355)) (node (lf 1062946280693907596) (lf 1957999) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 139101174472861) (lf 1157564759124345056) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 1237127) (lf 1630403) (lf 85772107743256) (lf 1237127)) (node (lf 7895918115861830975622) (lf 119311441666201) (lf 15436562534) (lf 7895918115861830975622)) (node (lf 123708011454623) (lf 7584161895) (lf 138554572243056) (lf 123708011454623)) (node (lf 62126769446957) (lf 508966138500743216) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 95118293082253) (lf 468418346611163144) (lf 94568469331996) (lf 95118293082253)) (node (lf 7969822190145161576584) (lf 68176164110364) (lf 14362894422) (lf 7969822190145161576584)) (node (lf 1368103) (lf 60480388161578) (lf 1368103) (lf 1368103)) (node (lf 12953460881) (lf 2064612) (lf 12953460881) (lf 12953460881))) (node (node (lf 2214731785) (lf 129756332400780) (lf 105564659515436) (lf 2214731785)) (node (lf 846763051944411276) (lf 6510338129) (lf 14362001487) (lf 846763051944411276)) (node (lf 102816082665643) (lf 130307900350637) (lf 102816082665643) (lf 102816082665643)) (node (lf 12617998490) (lf 140754603065566) (lf 12617998490) (lf 12617998490))) (node (node (lf 86321931657349) (lf 132506252353737) (lf 1695926) (lf 86321931657349)) (node (lf 53328528793625) (lf 893029) (lf 126458199326806) (lf 53328528793625)) (node (lf 3288719399) (lf 69826572574767) (lf 3288719399) (lf 3288719399)) (node (lf 69823350956063) (lf 1157563658807279808) (lf 69823350956063) (lf 69823350956063))))) (node (node (node (node (lf 1335429) (lf 4362584112) (lf 1523847) (lf 1335429)) (node (lf 1237015) (lf 1761367) (lf 16107618416) (lf 1237015)) (node (lf 53330676293661) (lf 57181517430822) (lf 126458870415456) (lf 53330676293661)) (node (lf 7449600047) (lf 140203907735787) (lf 7449600047) (lf 7449600047))) (node (node (lf 84122371432581) (lf 47284235075655) (lf 13087473688) (lf 84122371432581)) (node (lf 2147688456) (lf 14967070875) (lf 109964048269376) (lf 2147688456)) (node (lf 123705863938193) (lf 132506789404901) (lf 123705863938193) (lf 123705863938193)) (node (lf 11879702701) (lf 132507057856721) (lf 11879702701) (lf 11879702701))) (node (node (lf 385041) (lf 1044953874296258696) (lf 109961632350236) (lf 385041)) (node (lf 120409073885339) (lf 69825364451415) (lf 16913031292) (lf 120409073885339)) (node (lf 8486322024707295297670) (lf 62129722712165) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12349530278) (lf 16980484285) (lf 12349530278) (lf 12349530278))) (node (node (lf 5436219409) (lf 909391) (lf 123156845821996) (lf 5436219409)) (node (lf 4228112407) (lf 123710025179345) (lf 15302516836) (lf 4228112407)) (node (lf 1053937981860438178) (lf 139104396091597) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 106115557187741) (lf 141304358904033) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 1597603) (lf 141300197695649) (lf 14362402902) (lf 1597603)) (node (lf 100615582834835) (lf 51682885550102) (lf 1597626) (lf 100615582834835)) (node (lf 53330676293649) (lf 130857454854310) (lf 126459138850916) (lf 53330676293649)) (node (lf 11745452199) (lf 8855513644349823500462) (lf 11745452199) (lf 11745452199))) (node (node (lf 10268844169) (lf 8486430125394151096454) (lf 117657945423896) (lf 10268844169)) (node (lf 119307817394327) (lf 1024091) (lf 125357211287616) (lf 119307817394327)) (node (lf 123708011454617) (lf 132506789388489) (lf 123708011454617) (lf 123708011454617)) (node (lf 132504104607919) (lf 9445818464107210014928) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 1433745) (lf 1695949) (lf 125354795368476) (lf 1433745)) (node (lf 1286173) (lf 140202833862875) (lf 117661166649416) (lf 1286173)) (node (lf 101166882275464) (lf 68727060930661) (lf 101166882275464) (lf 101166882275464)) (node (lf 12282282134) (lf 8523726942) (lf 12282282134) (lf 12282282134))) (node (node (lf 14027202705) (lf 1958095) (lf 138550008840236) (lf 14027202705)) (node (lf 10805829783) (lf 1153045214564909264) (lf 16107823216) (lf 10805829783)) (node (lf 130304007577741) (lf 130307497500845) (lf 130304007577741) (lf 130304007577741)) (node (lf 139100906021021) (lf 141304224686273) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 10000375941) (lf 1153027620096835744) (lf 16107233392) (lf 10000375941)) (node (lf 118209782145171) (lf 122060220711062) (lf 14362820694) (lf 118209782145171)) (node (lf 123705863954589) (lf 62129454243941) (lf 131956831289446) (lf 123705863954589)) (node (lf 35737416622125) (lf 508967238281003056) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 7379382255801213173892) (lf 57729259986953) (lf 131951596797976) (lf 7379382255801213173892)) (node (lf 7969714099905612644488) (lf 794653) (lf 139650862661696) (lf 7969714099905612644488)) (node (lf 11409866915) (lf 1080992019110461640) (lf 11409866915) (lf 11409866915)) (node (lf 106114751766673) (lf 9445818464106941382832) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 927837191354318982) (lf 1925339) (lf 139648446742556) (lf 927837191354318982)) (node (lf 103914386186389) (lf 140202699579551) (lf 131954818023496) (lf 103914386186389)) (node (lf 1044936280432230536) (lf 132507057873125) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12953526425) (lf 140754603065566) (lf 12953526425) (lf 12953526425))) (node (node (lf 10403111059) (lf 123709085556937) (lf 1597622) (lf 10403111059)) (node (lf 1318945) (lf 1153045214162190496) (lf 17047347326) (lf 1318945)) (node (lf 8707709976289488486540) (lf 69826572574827) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 139100905906333) (lf 1157564759124345024) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 1368199) (lf 827465) (lf 94568200896536) (lf 1368199)) (node (lf 7896026205551422750854) (lf 123709622395033) (lf 16107651184) (lf 7896026205551422750854)) (node (lf 88521223381137) (lf 7047274569) (lf 139654083887216) (lf 88521223381137)) (node (lf 62125695672337) (lf 132507192107241) (lf 62125695672337) (lf 62125695672337))) (node (node (lf 95118293049477) (lf 128107668906183) (lf 12215091228) (lf 95118293049477)) (node (lf 7969822190145161560200) (lf 1826911) (lf 15033983072) (lf 7969822190145161560200)) (node (lf 376871) (lf 16040960235) (lf 376871) (lf 376871)) (node (lf 16174817457) (lf 2072701) (lf 16174817457) (lf 16174817457))) (node (node (lf 3288473609) (lf 1695823) (lf 13087637548) (lf 3288473609)) (node (lf 846764701413179532) (lf 6510338081) (lf 14362992726) (lf 846764701413179532)) (node (lf 102815948431523) (lf 139104127639725) (lf 102815948431523) (lf 102815948431523)) (node (lf 103366643761306) (lf 17114710238) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 85772108734610) (lf 123709085524113) (lf 14362787926) (lf 85772108734610)) (node (lf 53330676293663) (lf 15839592677) (lf 131955757547606) (lf 53330676293663)) (node (lf 4228259887) (lf 69826438324327) (lf 4228259887) (lf 4228259887)) (node (lf 35188600324126) (lf 10201653272) (lf 35188600324126) (lf 35188600324126))))) (node (node (node (node (lf 1597573) (lf 4362584096) (lf 12886007872) (lf 1597573)) (node (lf 2013462551) (lf 6308945990) (lf 16912924796) (lf 2013462551)) (node (lf 35736342700049) (lf 495453140528185382) (lf 131956428636256) (lf 35736342700049)) (node (lf 11879702699) (lf 140203907735783) (lf 11879702699) (lf 11879702699))) (node (node (lf 9731907717) (lf 56080328097863) (lf 109961363914776) (lf 9731907717)) (node (lf 84122774184073) (lf 14899962010) (lf 13893107776) (lf 84122774184073)) (node (lf 123708011454621) (lf 15638257893) (lf 123708011454621) (lf 123708011454621)) (node (lf 106114751783085) (lf 141303419347121) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 647215) (lf 8560262142083443769480) (lf 13892812828) (lf 647215)) (node (lf 120409073901723) (lf 69825364418591) (lf 17047249022) (lf 120409073901723)) (node (lf 12416589991) (lf 68727060930667) (lf 12416589991) (lf 12416589991)) (node (lf 12349530262) (lf 140754468831420) (lf 12349530262) (lf 12349530262))) (node (node (lf 9731940489) (lf 1712335) (lf 125355869110316) (lf 9731940489)) (node (lf 6375596055) (lf 141302345490649) (lf 15435874383) (lf 6375596055)) (node (lf 1417261) (lf 139104396091565) (lf 1417261) (lf 1417261)) (node (lf 139101174472891) (lf 141304358904001) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 873787397950718084) (lf 869298094524989600) (lf 15033491552) (lf 873787397950718084)) (node (lf 118207768879251) (lf 122609976533143) (lf 13423296584) (lf 118207768879251)) (node (lf 3541923497434490798096) (lf 127558852591782) (lf 131956697071716) (lf 3541923497434490798096)) (node (lf 16040452267) (lf 9372022478413690945710) (lf 16040452267) (lf 16040452267))) (node (node (lf 110511187435657) (lf 8486466157489704943750) (lf 123155503644696) (lf 110511187435657)) (node (lf 119307280507017) (lf 745501) (lf 126456722931776) (lf 119307280507017)) (node (lf 123708011454609) (lf 16175145189) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953460909) (lf 9445818464107210014896) (lf 12953460909) (lf 12953460909))) (node (node (lf 1695889) (lf 1679555) (lf 126454307012636) (lf 1695889)) (node (lf 17594132414476) (lf 123710025195679) (lf 123158724870216) (lf 17594132414476)) (node (lf 127555698294950) (lf 62129722662957) (lf 127555698294950) (lf 127555698294950)) (node (lf 12953526455) (lf 8523726910) (lf 12953526455) (lf 12953526455))) (node (node (lf 7674638256168252833928) (lf 62128917192777) (lf 139649520484396) (lf 7674638256168252833928)) (node (lf 14966595743) (lf 1013431976446263456) (lf 16912449615) (lf 14966595743)) (node (lf 846773498580123788) (lf 139104127393965) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 106115557073053) (lf 141304224555201) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 81373256810629) (lf 1153027619828400288) (lf 16912539772) (lf 81373256810629)) (node (lf 118209782210711) (lf 123709622509769) (lf 15033909344) (lf 118209782210711)) (node (lf 106113677910169) (lf 7047274597) (lf 138553901154406) (lf 106113677910169)) (node (lf 62126769446959) (lf 508967238280806448) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 86321394720901) (lf 7047094345) (lf 138548666662936) (lf 86321394720901)) (node (lf 7969822190145161576596) (lf 8389402653) (lf 13423370312) (lf 7969822190145161576596)) (node (lf 827437) (lf 1925227) (lf 827437) (lf 827437)) (node (lf 132504104607917) (lf 9445818463007429755056) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 1187857) (lf 1053962173398220994) (lf 12215222316) (lf 1187857)) (node (lf 846764701413228692) (lf 8265145767599913156766) (lf 138551887888456) (lf 846764701413228692)) (node (lf 127555698294920) (lf 139104396091627) (lf 127555698294920) (lf 127555698294920)) (node (lf 105565532897432) (lf 17181958382) (lf 105565532897432) (lf 105565532897432))) (node (node (lf 84672462880915) (lf 132505178579145) (lf 13423263816) (lf 84672462880915)) (node (lf 35736342749213) (lf 1876069) (lf 123159664394326) (lf 35736342749213)) (node (lf 1062952877965025420) (lf 69826572574823) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1135011022429847708) (lf 1157564759124213952) (lf 1135011022429847708) (lf 1135011022429847708)))) (node (node (node (lf 1630343) (lf 819272) (lf 12215058456) (lf 1630343)) (node (lf 1253401) (lf 123159866687688) (lf 16912957564) (lf 1253401)) (node (lf 106113677893785) (lf 7584161893) (lf 139654889193596) (lf 106113677893785)) (node (lf 62126769446929) (lf 141303419363561) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 112710479093893) (lf 128107668971721) (lf 12483526684) (lf 112710479093893)) (node (lf 6040043547) (lf 69825498701911) (lf 15302418532) (lf 6040043547)) (node (lf 12282290339) (lf 15906726059) (lf 12282290339) (lf 12282290339)) (node (lf 16174686353) (lf 1024108) (lf 16174686353) (lf 16174686353))) (node (node (lf 5435957257) (lf 663631) (lf 109962706092076) (lf 5435957257)) (node (lf 2214846487) (lf 53332689952801) (lf 15033172047) (lf 2214846487)) (node (lf 129205167038635) (lf 139104396091621) (lf 129205167038635) (lf 129205167038635)) (node (lf 103366643761306) (lf 141304359002353) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 83572884127876) (lf 132505178546321) (lf 15033876576) (lf 83572884127876)) (node (lf 35736342732825) (lf 1892455) (lf 138552827412566) (lf 35736342732825)) (node (lf 7449485359) (lf 69826438291503) (lf 7449485359) (lf 7449485359)) (node (lf 69273460785182) (lf 10470088732) (lf 69273460785182) (lf 69273460785182))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5922bcc1bf0af117962f282168ba30bc417a82d30ba118e61f285da8a6b0dcc18041b5836a14d20dbc1b700d518de08382088c6b0dd41e7425f84be09941c94633820e0122318c03d002d096e020825a8beb13c40068007001610921b5c36b0be918be1b3836f0c590dae1af836b0c5b13b400680070016003a2fac50f09ca0d9400680070be918ae09d83028c5309ec1794627810a071a312c10b0411188e07d862181ca0282138c39b04e2012230fc3e307de142a29fc53f0969187630d851d07d6142a30dc3e107be141a30cc25f04c60b8a30bc2a3057518561f783ed0a0d184e30984b507be12c2309c3e307da1472308c3b90a25039e07c80e70141183e15f80888c1b038407183d08c17099413183cc8c130ddc1e64607810a07322f9c4a70be50ffe00383fe8c0b0b0c044460383f207ec0244601810a028a19ec33d071917fe08580ff089517f623d800d000e002c23a45fb86e60e52246c007091917e60f885f786ce0f1a2f8c46108d60d9400385f08beb002c20845f3801a002c00384068be3002c0068400891b0034005848c87ff003400583fe8bdf0af41ec409d81e201d404e45cd89be01222d5c28107ca0bd2263c1970091131614083e5076d130e0f4853489830f4410380e305460b2209ac15d027e04d225fc1af0b9912f603981da851f0a3c17744bb804e01ba25cc15b02ba095c02a400f882a003a251c40f0979109620b84c487fb0ff42124475880611d2203c407094512de20684ba8887104c26043ff87fe110a208c411097d117620c84c68803100422e438f881212da033c26900cd086e00f821a803b00741c7422f84d208ba115c26904550266134809884af102c25c422784c2089a112c261044900360068256800f001c12b400b8016095a007c4c3001d12f625e800e898b13140074425884a003a23ac475001d128e251800e897712ec00744c18982003a221c443001d12fe25f800e898f131c007445d88ba003a25bc4b7001d12e625c800e8437086c007424f849e003a2d4c1e90b5115c60f485708b3b0ccc2d54573864e0bf2033c21b00cd15661978558870309941c042c984c60b22139c25f04e514ce1368572806b006401a428384ce0a0a04dc01b0135027600d809c871f0634299438d84da0e320a2c01d02890b5e13582d6845f086c117422b843608aa116c26d071d026610d822c80ff006c04c406b80fe01ac2ce45d184fa01522d6c3770605167615c843e80d701ac0f185d900fe0ae421e455f86e60f7203fc07f00d607bc2ec407f88f611c42af847500fd15be0e8820e8acf0ddc1e7455f8ba201aa0b4c2bd07b901ae2f881690ace101c253848b00d6175a0b4c5f10916129c0f484070ace05a406c80c10362157a2b3c48b057211042b38407094e07a415984ab024a15ba2b3c59d080e129c25182b90882122c03fc5ef0ace01fa2cec48b0be2101c25384a303d2175c01d85a70b5a16722f8c2b9088117a6168827b052e0bb22b3c1e90bd101fe0f4856701ba03640b780c501860cfc03f82570026096403745ef83d205c40bb815d007a003c2f6c0c303b505a60f4816903b117ae0ae81d88bd305ac0ec456783d203642b3816e8bcf09f41774097812e071a2f2c1c5028214c22f1c01b003a07322d9c1d30b6517861c583b28bbf006c00e81c28bbb07a42e145db870a0f5a0e5c1cf039517660e7820e8baf07a42b745d5842a07942e9c537038117460f785cc8b9f0d8c17e45cd83aa083a2e5c15b03b917260f182148b8f0e141ac83b28b8b0e2c1ed45c382be0762188c26d04d20c422e0c31b0646134a2dfc085051116f604281ca8b7700cc05e45b983ca10f22a3c1bb0a8d16de14c82d101260a422dac02d00dd16ce0e2814100aa16c604881c68b5f06f410b45ad82ba05ba2d5c1bf006205522d3c03b0b4d16a62b785710b4f047406e45a5877a0eea2d1c387061516860e7854a8b3f05040e2459d80f601e4007459b84460c120d3c1b5034e01522ccc19b0411165e11183008b2b03fc104459386de15f22c8c1430389163e08282088b1b03fc103429381260a4a2c5c10b0141162604981c68b0f024c2c2c1d3038d160e14e855c8b03005412d457f827e07122bec04102ed14e608c85388aeb04a40dd85748af701ac02a4579835601522bbc333076d0a3e1478240838307040d680548aeb075410b457380d6062c02a4067845e0cac1154011829e05440e9801100ce00d22b8c03b0add159614e85648adf15b429b80548adb056c0ec456782b6159a03bc0c300ed15ae1f0856985a20f622b3c0c100a9159609080b48ac70afc1e8456181d6076a2afc1a500a903560ec80d503c1157613a82f48ab709ec14e82f48ab306cc0ab4557853a048405d455583660d9c1db45538286054a2a8c1eb092d153e1c383d686a70d4c1df454d801e086c122454b8282070a2a4c13f0385151e0d480548a8b08a418745438a8606bc0d984b08a87116c0de846a8a8309ec123448d891a1014007453f87c212aa29dc53b09a114f60de83b48a770cbc26a430d864e0c3204cc0f100ea026229cc12b00a914de06081da8a6b00ec0bb453382660512298c11b025e0152297c10b040d14b614082f28a5706cc1d7452980c20122293c38b07ad1496292850d0636143a292c31f062e1452291c481063e1212290c19b0409) (ReplayFast.packedGroup 6 0xc7c27084cb04ce09a40158241053a10ac027825d04d609b417d83dd09ea19040cf86028703059427881370ba50d26027825d04d609b419c83dd0c0613d219cc10d033e0822188c13b0b790ac6158847a859301fc14a42b1809e059427886a509ea073c2c884e906ee0ac409d86690ba50ac60e781c482cb0594354425381d20b22128c1af00d505960b2804f08f6071409d814309d20c6c2d6416582ca129c0e7847a82e3088c14341658d4a13d40b881fb03f20594027825d098e08220b2c20104ba03d40b284e1021a01220b8c6a509ea013c2b384e908f6013c13481430d160d342724165877a013c1c8826704d60fd417940db807a036a02dc2bf0511014e01e807b01b9013e029842b04da099c33b84ed009e0ec402d84e102e2064c312405b80a610ac13682670cee13b402783ad0762064c12e83f107ca129c27a8209020e03e410281f90091014e13682670cee13b402783ad0762014c1f883e5094e13d40b28299053a1374265826d04ce19dc27683b103260974104860d040a07e423d804900b6018c18884e904460c7411d4165894e064c133826b041203d4177405380a609b4133867709da013c1d68165076105c60de84a682cb09ac13681bd07ba0fda029c493009e19dc276826704da0ec41d683ed07d61384253819300a61894215405389da09b41338677075a0fb41f583b102e207640d9847b00a6094c0b2824d83a615fa0b8c4e1094e064c1288253049a019c0f6858f07fd013e34c804f09e205c4133867704da13b41f583ab076509260f683c682e31a64027847b09e205c427085d1010a024c2c5842a82e3138426e84ed0cd613d415f8289010a01460e6814b038d013e276804f08c204dc357404f8d32165c32984f5077e11ec27683ab05b20c4c33b840b04d20944028804f04a609ac12680670672092415882a307fe1a7c1e681e9070204f40b8817706660c1401e84cb044612e42cd84dc86730974125833906920f3c1e681fb0591165e27684e1065e1a0c272434986260ce41a484e5065a0c94265859709d10eae133826b03260eac10480f505e5194e276826b04da194a357c32f09c91a6633b84ed04ce09b4253832f037a13941d983f107da1384278868384ba1a0233bc4ed0d0609442fc86770d311ab60cc80488d071184341825104a61aae09b836a8cd70f7c33546a989ea1a96135826d07b91a0e33b84f086230ca40a183108ba70ee4272435983ca1a0a106c2b30a0d05760ae81e903b105d623881db02ea174c1ac820d078e121c09386a286b3174c201847b02260704093821107da1a920bac5d3018a100c23d865d022607040ba8457067e17f41b0836509020d4c243417582b6077406280d302ea0da41ac85fc8bab04dc24045d388e2100c23d85d5090e174c10a83f10d451a9e06280d88bab100c23d83ed0ba91a9624386a3856611fa350c357078d1a7e1e88185079905be0ad816e8d3b03140ed433f867e07622fac36106aa17d234dc1e903b518ee31d81cc8d330da41ac85f48d2f0314153469584ca0dea325c2630c950a3e14b828e81e3073c0784687839e1a0a33dc4eb0091190e0e78686862b0c54321465f86d2197a33cc3310cf518be19886788c3f0f9c29341b583de06d22f8c5f10bf30d74317453f8c3e14fa246c3ed0bf1019e249848c803f007c033422f803e08ba04cc01f01311a4e0f480dd01ae00f4061845c8d2313d4003869083bf057c0ef469189ea0034005845c8d1f088c1454283866219ec14182fc8d1b050c345423d852a08f4148454582860cac2a2468b864e0c3a344c1e704251a1e0a081a9029d08ae00f822a812f025c02a468583e60f1a341c211042606a432e459b812a0a5218cc3190b351a0624882aa8cff11240f784628cfb06c401381568cf700ac121467386a20efa2f2c0750bc903c60f281c7038a050433981bb00aa03c40ed437f83f20dfc1e746798056055a141c259050519de1a183be8ceb12bc0cd84688ce7079432e820e8cd709b413583d48cd30c5418146478062055a2f2c0f1013515ee16683d887ff111c1ff40eb81d615ea2e8c26904d60a52248c349077d05ee0bd82b5092d05ee248817b093e0efc1588646880b04dc22c417b82f6122c1f78493080a04dc22c81af08e2073c2f2417b8cd2126c15a8497062e19ac118849102f611c415c849f0ba2108407f80a50412017401145d1892610142488033053a074c339860309420f842d9804d025617422a9c1d30aa505ee0bd82048ce7040c1048193033e055c199849c8ce30174024466f83a6024405d466d817a03b405c417b840e03dc081804902fe05ec181466b843a123a334c471028619a421080ff0c0e0282334c4710ccf050c332c1d30389198e1ef854e8cc30fac2aa465d8246197232fc1b30af9197608980548cb70ee424c405f80ba017c1cd46598426084432485328caf0c942d1465585a2194e1f283d48ca3017c02d82e28c9f0d2c1df434d869a0efa263c19f098d0aae155824a8c9b03d4107464b8582012229ac2bd0a69192607681c68c8f0d241254347868e0efa1bdc37b0091004e00981528c8b04ec183464386ee165a320c2090736041c139463f84de0b8a0c5c3b7075a062c1164083869e0e5203ec07d0006020a080c101014114d629a83d48c7b03f4103463b83220f5a099c18d0266)) (q (ReplayFast.packedGroup 6 0x137c2848571855a0efc17d824b0c9e04e2119c233056610da2a9c1430619152610e8022821b006c2a4842f09be125c08685ff040e0824052805d0c05043620784df077a033415d83b90546140c1e881370c060434232454980360ad41198549083508ce08580a50b16154c1194549803610840f683b9086204dc2a4841c8467087c11c823305c6163c3024553843a008c021860f0ca115262ee8447018a15240ad41df8c1a043a057c0f70091006e00d847f03be006c05740bf818a02fa2a4c65f0ae10f4e132826307a5077e00d8403056a0a3421e845703ea11c40ae81df08ea01ec01e829b81ba169c088805502df06940b7428d87721752141c1950d5908ee0fa85f683bf07b42f640db8186077c00540b9856602e205fc07b01b501de03c807681730ee4259406380c6043a057c2b3090d006e33380b90a1614642c385010036008401984d9063a088c14382db0475006e05c801b096a142c15a84550b0e140428c81d30b2e0acc28f80af00f61174250813508de0ee42e640af83a6106405780bd0cda021407a811d05160154111814109b202fc237863102aa064c10440bf8832059425040b98cce02fc14685090a0a103c00d82b90896161c27b80b9058e0a6c14184ce85370b1c04f8223010e0a2a146c0bf051a112c28284ab09be0a6a1bec08505150a6e157837f0496099c1be813d0412081c1818603062e066409c428d8036161c05f84f70a0a103c05c82c7051a0a0e14d82830a050a6e18b8658851b02fc267821d03930ee428140b983a605c414484cf010a00cc05c8653053502fe0e480ab0cce07242a381c90b0e006c31282bf0c6e05c42e880330a9202141468261017d15260e985490aa5174615984d68aa7174405c41c983a607242c8801b095e161c2548553056a11022a9c2bf02e2129401985bf03a6165c2a480b900f6101a2a6c3270aa5072633383b903a6006c2a686830cee024c14981c9044204ec3344683856a11322a6c3b90036161c2a682bf03a619aa2a6c4f903a6177c2a6821d099918f631e850c84ff0ccc13f46778b520afc335c627051119a62e98317060915360e9803309f612542cf81ed0a6e015408e854d01751956019863d866209122ebc08d038d153604285d68507074c01985970662129c2a6858900f608bc33682828b2f023403c80b884ff09fc12340e581ca0a22086c05702c902fe15f837f0b2e0124086820900ca0b8a055c2b30965006e00d850b0cce161c11781d3056a0a7c22a80bf015601ec03c854908b918c619885cd826e144a251c14d034a06c402a40cf826e11ba05fc033015e02340e980bf0afe117205fc091006610640e982830a2604dc318846e815f074c31e80b30222152a02cc1410299006e00d84ab09be199c2828585010a024c0468091015602bc11784f70caa0a2416282c70946112c1bf85cd04ce02fc1048059019d128e0e98659081e0c4c18b8503094e0a0c25146598956027c066865903f20f2c32ec13d06050a0e2498283067618ba32cc207040a0184087465589ee1a3c267429b80f60a6a329c1d30a910a6e03c84a28037199c00d8653057a0afc25480930536026414a4653803616140428093051212a2270c02900f61382320c057056118f6016811d016518de15985168c4b0acc27f44e18166044427045d1856614c200dc5d10b0a006c0488667053602142eb805b09f5175e31282bf04c6074c2cf805500ae175c27e86030acd18960e982890bae182427e45d780660ccc19d81568a97177c2a545d3856a113a2e8c587053d152e2a580548b67088c22245a9856a1122017c1c3031a076200cc019005d166e0bd849884cf03dc133459783f618f22c7c2bf050d15e613080488ae30dbc0ac4547856a0acc22945398302012201fc03f01b914c603c807b084914ae03c807b096d023e2ba84ca80ef023c03b44f58772120223dc5dd0bda178c223847b07f913a623681ef08a50ec62ef83b082b7001c00684e8816b07640ed815b01820152012c07b004a047405a44f1805a02ea08bc129022e0152276c3290a5513a600583fc89cb132402444e1823a015226ec0070016003420844cb83a612e62ef82b0894f04fc0a94493806e005a017c02f00a911ee0b280c50362164c00343b187c60ec2230c0550182111a078c1cf0bbe03c2190c4610a1e0c8426a446186460c7c268444783da076a215c0070016003425b440b8016001c00684a287ff002c006800708850fe61c3865487ef0f841f2851a87eb00341c742d587b20f5c16a838b871601521d8c65907ad0d661a184c2809f013c1ac43ab809e151a075c04f01d503c602780f0812f013c04b4381809e1a1a1a4c04f0cb90cee0278578800f013c003400b809e002a0d3c04f034d0036027800c8563013c2d9426d809e16a20e0c04f038109ae027857084d3013c29c425d809e14c20b2c04f0bad0156027805482b30fe41e3404f8562129c027816509e2056412e852108c207ac249425d8d520594278804f04ba07e40fd849303d607b4230844703360824133c1030091095e024819f0c6d05660ac82b1094e013c12e826b04da0814103819f032e0f74024860d09e905660b284930562129c278804f04ba09ac1368349070211842f583b909ca099c12b85ed03b2111c0ac82af05f60f7412584f506ea0cea133c21d009e) (q (ReplayFast.packedGroup 6 0x136a0efc3d9057a0b4c1448055010a18ea0d1c3e507b20f5c169838a81cf0d040994061808a06141cb8395046e09ca02ec60b00ba0814103806101cd01760fd81f90c160124319820900ba0292086c49d087e068c22c81370cb5039e1e783d101ce04320d1c3eb0475037e0bf80de8333057422b410f82ba110a071c32f0b9d037e06f8269015e068a06fc1df090e077c2778269020605640e98205040e06640ca8267040e0b6408780e301be0a242c484fe83bf09a40ac82d905720814103819903bd09a60ac81030d520a641348053065e0ac42e78456856315040e9859105620b1c34542b183a6177c2ac802d05610b1e22f83cb08d10a6624381d30b0e15042c884ff09ae0f2c28b42698c16162a081c10302ff0ee402941038206106c21b80af086a10a40ac84210c7a162c20e4103857210da07bc15d0be9014e02980f708f20b1a07bc05302b20b6430280f700a6138c1028207079e05fc13340f7869609a40298159053203dc10e813706a60da207bc205040e087408180f706a60f3c0bf84e486d30fac222823b08bd0d4e1f5820701ea156a14cc053015e09a41a583bd06a60a64333851485330564057845103a60b6414c80330aae021404984fd0c2e0a2214cc2ff015e056432980990c1a0a6427e4353815e0f4c103810301ee199c1b4851486970d2c134c26909c6014c1634269889a014c0ac826903a61aa42c385410b2213fc34c84d684d302bc1a981a3879e0814103817f00c2068a029c05302b209a424080af090a087423b827b026e0ccc330845684d302bc029815904d2126424e83eb02f610fc11d840484d3056422680af04d2143c320854109a119060e985870b2213e41e5850c84d30564029844d0c8209a42a080af08a207b409b865c84d302bc2a080cd053a04dc0e9846b0bbe09a232ec45108d604842f685eb0beb17d403d800e8c8307e40fd821d099210243208048889b014c1a5c159086202bc21a821d084e09ec09b83330cc21072029c1590696014c218865d0901014e1a5844d0cba11c4243835300a519762a086a8889b1aa421b842106a619da1a5c65d0a22126435482b9089a1a0c1a584668d0707a42ee869d04b613721a5c2ad077e138c1a5465d8cba1a0c20f8471090e014e22b82b9087a048402946838d061a4c26b81d30b0e164427f86998c1a145a349c491055a1a62341c6a90cba108421b8677883a0ae420d863d84b618f232ec353043a135a32cc207040a03e414140db88d2057406d84428ca702bc26a437f8bfe02921b4c37f00910d2e1a5824a84b709e41b4825a8a830a740e980330b0e16442a0463d83d2177434e815a8b1b13fc0498436815f163431e81fb03f202ba301c143039902be32980ae8b1b02bc301858c8ca7182c12b463d82b20b6431e83bd0d0518f61c886a4862b006412040af872202bc18a815905b2181607183d0815f0e4405740e3840e081403080e284b309641e3405383d2014a2fac1e90cb113860ae8692894707a432940bf83d202fa000c00109c1002600484a28927009c249457d83da1a9a13fc03104fd036e0f480da83a307442c4455386be17d2057c31507a602ba291c02d02990c56352815905b207ec3018315083e11c421e812103da014c22b85530772148a029c5ed0bd6014c23a455383360824031839b069e13d218ac3150842074c2c8865d09350c5630186a502b20c5418d831f0aa6074c2c38591045e170414e80330c79154e1dc8430862b07ec0ac82d90aa6074c2c385df0b2215f430281930cee17b43568121026a0ee40b2802d0b4e00ec037807b0a5609f42218411062a0e3a356c2010cba19d233bc65d089d181616c855303a6177c1048641021d15f60f581ed0876113c0cd83770ced154e20d81ed0bda1a7429b8553083a15b42f585dd07fa056c000836f00aa06c42be455383360824031839907360dcc1bb834f0aa5180e2f3860b0c05179e0cf8103041109a601981d303d615b40ed82690c0a19bc03980cb00aa0a942f346a582b20b64352851b0d521ab42c686828d5b13bc0fc81fb04ad1aa6352851b090e1aa42b385170cce10da354c437090e074c2c885170cbb0c6c1bb81f90cb919de33b82088d4b1a942b8c4eb0ae114a62c5813887971a3c18883ca8983021c14442c782b20b6426083d1079e081410382c702fe14a2352c2ad068e1a66305824a8aa710cc2a984308d1710742c384628d0f09ac0bb46838c2e0f4233bc063073119660ae8658815f0814103819f032e02ba1fac00b000e0fd2336c36f078d19a61b785fc81c7038c087463381f218ca32fc27d02c9196606b80dd018600f400746538186035a328c3470465191e1a8845e845b0ed41db8357045918c6199833b0c6205040a7463186660cec32380548a8308bc2a0460f805a02f2041c19b01051836111828705160b1c0434605853a09a405b80bd0122006214cc299052515061998540879705c418e822307960c1a2cbc27d00a905661e482010171025604a8290821b05fc02440b9821a12ac055810d09160434255815909620ad422081ed0bda02e4256813708b6150c1b385eb0b2e05da2eac18106050566086848b072212ac15a844103da02e40ac84ad026e111c19f845b018a17361b785f28b2f00f4203458b8c9e08ca0dcc1650372130a119c2ad04950436086801b0466) (ReplayFast.packedGroup 6 0x8420e6c02902ad06e60a4850c81e7080416c80f3079202e2079c51901e6011c21940f389060b642e9849b0c6e0f7c0f6844707b21a742c380f281b70ee4286404188d207a401e80410d3a036a079c0f305ad06561a6851482f3074c09f85230995057e0e7857e829714940a4c3b90c6d04361aa8361000d042e019832b02a5041e22d835d0b9903fe05c84b481f3076414c83d681cf018c1cd40a383d2172c1a4409b859a14b2004c13f0011019e076809a80bb088c18e830480a30b3434b40278bf217c41ab846a802f009c00b404780ba0144279804700ce073428e406780ba0144033810b0a160ee4289821d09b209ec1998661019d019e028805d04e6147a028c10b00ce080c086815f01ce019c05183e10bc60f6415e81df00ae0144023820502920a1c0cb80f90af1014615e85bf00a1028e02381ff01fe08140a4819301f2041c05181fb077e131c2358343082a114424e81e90d0d019e0a582f707760f7c073810b00ce057a0a5c1790216052c28183b90a11052e0a5815f07ca039c08580668297057c0bc841703460a041dd83e501ce15ec1ec8553057a16fc0a5417981ce043404f83bd037206541dd814907ca0a8411580f505e2195c2d582bd03460a1c20982230811039e086804709b6039c0e684fc81cf04340bc84ff077213e408584f7081a057c0d1805707ca12542a4860101cd05e6085810d09ee03fc0bc415f808e11e40af81cd0909057e085823702be089420184870472080404f81d707ae198c0d183730906087418b8477060604ec2ce4237821611fa0afc0ff02bd0436086810b046e080e1018506846f043411b856b03ff011c27781fe821b042c08682370a120ee428183df081e0b5402b81370a92119411d837e847313d42434237808e0ef41dd82f7046e08140a480f9020e028c09c4237821a06e2112c48707c211fa10fc295047a026207fc0ff0291080e02384df039907fe28d81cd840a065c10380f904ad07261f285e8832b08c41df82fb043d05e602382050326136c224840d092a196423183bf06b2068a0afc6a302f206540af4179808e081c07c8178832b10f4023827b07ca081c10280f501f2064c23c828308ae18a412d85c7059a17f20bcc047040a11e4242819704ad057e1f2810d0456057c32b8477043a12020afc09f054211f40a480f5090611dc1118287057a0bc20a4c047040d051e1b0832d075904361f285688217011c29740a38336065433d40478216017402380a30a3e10641dc8513028e142c0af810d0786052430e8225043a0d3c07a80ff09b211bc22a84a10bd609ac2e1857d0bda138432f845d0b021a420afc10b02be017402380a30a3e0f14244810b050a027c22a84a10d3a076c0ec833f0bca1a440e6836f0265057e07f82248217028c02e80470a3e042c1dc851305f6052602e80a3008e147c2798147061218cc30e820300c1042e051805d0a02028c02e80470a3e0ee428984f3021a0f14085805d0146051c285814901ea087426c84a1052e157419f82688293017405184f30611051e02e80a309e60d2a086c0a300ba13cc086810b82161152086c05d008e028c28f82490941042e07f83088147017411c804701460a1411b814701fe042c0a481ff057605e40c2818105460a2404281cd0286057c24b810d09360c6c181415f821603fc0e483e107be17fc0f6815e83930f5c073838d06820ee40ec852503da0c0c2274149828e080c085810701fe028c11b823908f210f423f847100920f8412482c7068601820a3c225014501461428603038e0734028822f0a2a052409d83b90a1e072418c84d480cf0f6415e8289010a0a140738067059a125a033c28507b20af4144808501ce0f5c1c284970bc6071c0e680510346051c262836500cd039e1eb83d9039a178c17182a501ce076a171c1c7039a051c02883d7070a0f64171814b05f20b5c20580f304b2039e0f081eb01cd0be626281a285c70d9c07383c503b10b1e23f8239090a198c241840308f208dc1eb81a306e6015c1dc8481062e14e418142258612098413182868393090c172824482bf07640e681410a6e1a740af80e707ba0f5c1f082d6814708e404f82c701fe028c1f0856b089211f424a857b07ae07b40ec81db0682179421581cd0cda04ca051c239058e080c085810701f2137c02481850302022405182250a0a198c283806105f60722163c2c709b60c220afc1d902be076c0608603038e07342f1838d028e01541eb83c109850b1e163861906110b1e11c856b09be0c220a5c1c7039a052c0a383b68473011c1638453047208dc07f804709de16540be82e2858f0b1c0668239008e08dc02e81ff030a06040be820902160aec1518289010a180c28b830302e20be410f4239808e13bc11c85090697042c184c20902fa08d4171c671014908e602384ff09de0b642b482d107ee0f741b9823504ae05f403082fb0112087c051832304720e62163c047090d0ac61cc82e306e605a214cc341031e0e320b9c03902e509ce250805d0566142c27982ad05721154328858b04961474237833704b607a4134c69d0d21083607982a505ad06e6159840f09be0ae424b844b077e0d0c2c5865108ca06e4106404780ba08d41df82fb03fe011c29441fb84c607ea11bc0e901c908d60708620844b0c241818235044907ee13081f9850e)))) (q (q (ReplayFast.packedGroup 6 0x28c069816e852b007413a825109550a0e00e82830a0e137c328428384ea038c141428f83d217b2143c1d30bad0a0e023842f0a060a0c0e9847e8507011c21782750366077c267847f038a1624136813b063213da094c1290c1d09d6232801d09be162a0e8c1cf03a109ce30f805484e302e41ea4187839e061a0bfc3910c3605fa00ec509003a09c4255804702b210bc285827304ea11fc0e981c50b3e0f5c116814284eb0d9c1af8465026e140a139c3c70772140c09b855108c909c623f801d0a12073c24b818783ce07640ed8213042203ae0c380ea8373079c0dc401d8a12007425586150a7e11fc0e781d1038a0c6c1bb862a845f0ddc18d82230c8a08ba137c20f03b6030411d420d83aa071200ec20d0a120ee400e850284db050c332401d808e10bc10e847f099e074c0a1801c841b14240ac850b07be011c21783b90786140c09b8465092e11fc2b681d30b86076c2c480f3041a0f72135c00104d3024402a41b780aa1584107407780ee06da056c0770159097603b8460814701dc051425180ee094212dc0770c61095e03b826c822f01dc08b40eb80ee03aa04bc077012d093e03b8348849301dc19d41a780ee069a122c077049d01ae03b806a847b01dc29941c180ee0702008c0770021059603b816480ab01dc02a423b80ee0eaa03ac075039e071a11bc3b90a1d06662388199087905d6239843d02ea1212117c5bd0d1d042e17f829881f30bfc07c401d82160072116c2ff0679087e17f821e84530bfc11642278c060072112c68d003908162a6801c83ff0c3400e41d18b2200720dac4ed0039068e1fc801c832b151400e418b85fe062a0bfc54f0039058e2b9801c82c3168c00e4153845200720a5c389003905261c1801c8287050c00e414586520072087c327003903ee195801c81e70bfc1c640df85fe051206dc30f00390356185801c81a30bfc29240b9870e007205ac2ff045d02a617f833481330bfc04c409d864a007204dc3550759022e0d7821480ef178c2014045808e037a020c04702fd007605a80450a0a0074257812d0082145c1f7849b00a307543444041816a0114282801d095e04b427384130b160944234401d893602d404f801d01be146200ec01d008a141405c841300821434197805100ee012c0d14051808a14141aa836100a20ffa03bc3e5067613141c583ae808302d402285050172048409b8469008207a408780dc803b02d404f80df0a32145402280b5013e026c28b82010172033406884690cea018c2e080330a0a0a74189812100ee035400e80db0175007605a807900f6110c01980a90116054c253809d003a078206ac0b500660114282829d0aca03ec045c0450a0a02d409082d10d2e0ffc13a828e80ef145402280b5013e026c28b82010172033406884690cea018c2e080330a0a0a74189841301aa01e406180770aca08bc0f0808b048e05842cb40d58172035407940fb845e091206ac0b500f6110c0b180d481e7145402280b5013e026c28b82010172033406884690cea018c2e080330a0a0a7409080bd01b7074c241406386a21484104839b01c2018a068c0450a0a02d405c812103d2043c0ae84a3088600f406e40b98136113c15c85168137126c04d846903d602d404f80450a0a037c28c83e1017217dc28a40b9893602d404f80df0a320e4404d8469008a14141f081eb01f1026e0228505016a027c06f851907c2026c28a8599090614842db80e109f60f6415e84c0813702d404f80df0a32011428283e1016a104c0d186390256026c1ff83b90b06143410e84d2816b10cc02384af040a10cc02285050826011c25780b507de0fc428b85150572113c09382510ce611a205ac0b90866011c25784130772145c15c80b4817302e42868433008e12bc022850507de0fc40ca8516817314342198047095e02e409b81af08d102e62198047095e011428284130906167c12e8216816b07fc227404f805a132a022c2b30a2e011415a844f0a2e0b641e480b903e60524286813708d206bc2c9804f06ba0ffc34e849a809f0ad422782d9079202e420981b5016a126a022c2b5089e01140f6849a808b052402784330a1a04dc15a844f008a104c234849b00820a6a027c519056a113c02384af0566145c0f9804e815b045c05685a080fb00cc0ea8156808b01142e9404f8826011c25783e30702120a022c04f0a320114209807d0866011c25781af0936034412885c907c6145a03ec10f0935013e16c83c901720ad4227848301e2126a022c0f30a2a139c234804f0296126c03e82b30a2e0f8c28c80db01f6011421982270b1e13ec0e88482808b0674022820306f6075e16d8392808b01140eb42038d2a0f320cec2c30c460f4207dc0f30a2a09bc1cd839304060674219869501f60b0c31f40db869e036a101c0f30a2a09bc159851703ce0e6c1c98193033a075434a82c30c9a18fa0a5c0f30295013e079814b009e01f6079851508d2139c257867504120ce429080e100920b840c28398809f126c209820300fa013c102c1cf0905080e20981d5009e174a0ebc19d04e1034606880a2821f01e403d810e816b07bc05a41b983aa0842079c48301e612bc0dc84e703ae0fb4340851683af03cc2578203089e03cc25781cf037a0adc28b81d70935080e0e7841303ff013c24d41df80660ccc0ab41d783ce) (q (ReplayFast.packedGroup 6 0x114280401583a6162414380290002013c0e984cb038a15fc09d84b70606074c1b983dd07ae00540828267032a0de40074015857a08240c9803f025605840fe80bd002a12ea01fc2b70c7e13fc00d800e80530a1c0e9803f015a074c1dc859f09ae00a4169845e80b3069402c40298052029c26c85850b0e021404884cd0512015403482bd016205cc11683dc8163042c1ee40ad8052013c0e980a909a2055c05685b100d102b609b845e814f00742528653005300a41c780a382f2024e0df84ca805300742528391012614ec197809f0052014c26c402983a600a409b845f036605340008587099a04ec18183730b0a02140b48288812f006c2f782888127074c25c802d037e055a000c01d03a60c4c18d831d062e135425284d1049a0a1c1c781cd049206ac0488001088a011417e82b509b204341d381f907b1023e27c807d826e118a01fc57f071d00de2ba8054803b023c1368037041a050408b8093016a007401f807d0a01024e0e9809309e2025a03ec12707c60a4c312403f803a01f401f84d9024e0f8c2e8403f806e08340a080ad022e161405381d3012208ec0ab8313041e0154136813f0276077c051812707c600fa051c285016a08da03ec26d041a04ec02e401d84da01f405b80850d1e00dc1068141015a02dc048811700aa09b403e813f02760234042809f05160a2402d82bd01fe0074130838f016201ec05140b7806e08340a0811703a604a203ec3c9016e00dc1068141022e04ec13681d3041602ec33780930476015405a84cd041e01f413f8313046f090411b82608417074c019802d012e133205bc037041a050408b81d3016e04a602780ba816f09b41188037041a05040568117027e04ec0e9809f0122024c11d852b041e112415c83c3016102b608b81d3025209a405b40a3857216ca01bc0370376132a01bc037015a15ba01bc26d015a074c10580a3006609e403e823f03be0534189813b027e08dc26581c707c616d40468547006e0acc2124237857607cc10282b508a908162d682b508a1028e0e98589041609b414f812705f203fc05184d509b2135c266831b05da0ae42d983bf03de191a051c1d30b1209b405183bf0572081427e83510cfd081613681d301ef088c313828a8163163402e84d68147146c28f84d7045e13fa01fc2b30a620ad422940278256046402a4025816a0812007c0270a360b4c023843508d6121424e8025016203dc22881650146003c0258093053600fa07bc0270572146a058c49d090a11ac013851b008e10d415c82b308a200fc12b80b1038d009601386a50a3a08041ec829d004a00fe24e848508d6009c28d8047086a023415c8451024203da012c485008e161421a400f851e05740b28025001d009e0238435004e010430e82b508a20c34235849d03ea0a3c0b2815d0bba0474007869d0c5a01ec01f4027808208dc15a8451004e0c361dc830b826e143a013c46b03ea0c2c01383c6861711ac0fa869d093908de186830b046d0c3628e83c70772143c09b82e1004d0c2e09b849d03d611aa184c299052e097c15042ff84f216ea0d4c1a9022d0be60ac812d042d09de0e780ff04ee046c11d821085eb073c0de8159042101d60f1807503b5033e067851285e7011c25a42f18b3e015204bc59f012d0b660ac82d88313062406f42ef80f601e422e42ed86ee0a2c188830685d709241d942e9824a0152138c1c904e10b9e0fd83d885cb06cc2bb427b84f60a0a171c11b025e0152170c1c907b1091e12f824685b3099410b42c386660b0a16bc1a307b10b56018815082970564097811b0295026e0a4809a84670d7433440d381a608ca169c0d30b15099e06982668557034c155424b81a6092a024c0d300910b460ce828083ff050c0ff42cf81fe0f1a166c0410be50b2e1308240858f1074023845a8587097c1db414b80aa07040a583b480c305f40304077840201da128c20104a104a60ea812884ef073c109414784ee051a15fc3e70b89006e1f6801a85770b641f9429f85b20a7a14ec2d907f50a6e16c82d6803b0bbc00e429985e6007214bc2f100390a0e176801c85030bd400e412b82560072097c12f0039045608a801c8233046400e411b8236007213ec2cb003904b6096801c84f70a5c00e4279853a007213ac2e500390996175801c84c70a0400e426184fa007212fc27b003907f6174801c83f70b4c00e41f9859e00720e4c2cd0039068e168801c833b09e400e419587ca0072090c12100390496092801c82c30b9c00e415987e200720a9c3eb003904c61f0801c824f0fa400e4101824e007207fc3ef0039006e1ef83eb0035034e23c80d301fe13241318261032a07e206dc15301b503fe07f832301a6097c1a1821d02c6138a07fc0ff003a08c406984eb028a182c27981a30456058207fc0ff043a138a069c10109c60c5c0694101820213ac18d80d28203034c18e84c90c1613cc08081c903f5040600e80ff87720acc27740d384c2099418040a3818a1a6a044c101033a022415f85630d3e07f200dc01b01fe028c0ac84388147011c07f40698362069402a401d892e0a0c25580a301a611fc0e7801d0c92132c098401d850612ac13a81e300d2007413a8283095606bc1df834302ed0a560f1856c81a70a0c255827503c606bc10781cf08fd028e14184ab092e0a5413a81ef049e) (ReplayFast.packedGroup 6 0x28c09b81b080fb05fc13c817d02a60f1c1dc81a3057a077c09f807d03c6054c1e381df026e04fa0efc17d0346077c24a41e382e213420efc17d04f20af40b8848e832304dc26e417d82a60f620b2c1530bb504a60db84a48243054c1eb410d85a610da057c473015e1212084c271000103f610e84a481e3048402140d3821a010a02fc10900be0292058c15d0085000600081e303be02c41798438816318442508001056a010c09b816902ba0594177818c800300041dc8513094204dc0008489027e061c01184b5008e10e40e98015004e087426c804f84f200cc06940018a3e000415c80428003000421c82f3091203c425040018a3e12240e9800104f200cc15c804302420bfc33782ef05a60022000c489002a136413680010446013a012c015050a09e401980250ca902b60808042814f0ab404bc3470495010e021843d012e10f4021804704da106a04bc1d10881021e09482c2808707ac220804508aa10f40568453008e106c05380150162010c19c8087012e1142058c1eb0882011c20d843d014e005405880fd010e0b7414440b18412081c0be80b10091029e0f58441008a10f4023841b03a6005405382790066167c01380d38cde006402a40a783d61104023841b087a0054056845308aa04c42228001014d02b621e81eb08820acc023841b03a607ac220804508aa011c20d81c5038e1624042844905120a2c2d982bd04f20f74056819101a60cdc07941eb83d6114c16981eb08a6045c21f80750566061c17141eb887e008c21e41e985020a6413e82a083c70acc28f41df8942008c24441c38c9e0aaa01ac1bd065e073c3218034837f080423885b902e906e60238436836f011c21340b7801a02da0dac473008e107a05bc00b000e011c1fe40a3816e12b200fc0a3003d016602c801e836708cc00f41b185ca007a034c069003d06be147801e80ef01dc00f41ab836a007a0d4c295003d0026004801e82df05bc00f40e381c6007a05fc0bf003d05760ae801e82cf17ac00f413382ce04ca0d3c4bf003d06960d3801e8343123400f4135826a007a035c06b003d064e2e1801e831b169c00f41878ada007a0c1c555003d05960b2801e807700ec00f40398072007a0b5c16b003d05b60b6801e82f30d7400f417786b6007a0b9c16706e100f601e801e82d307d400f4161835e007a0afc36d003d056e1b7801e82af05dc00f415582ce07da0a6c367003d04fe0f5801e825706c400f41298366007a086c1ef003d03e60f4801e801f03e400784b103a2121207cc0f9021a10d207cc0f90ae2146a07cc49d0252147402384b10c26079c07c4129893a0ee402984b100461212045c01f052a0b8c045411784a2007a086c485003a03b600784b080a301440dc40bd802a11ca05dc49101a501c605d80710179008e0f3802281d710841dc843100ba04dc00f81eb0bd60ad423d841a80bb017409880ff08720326081842280bb107c0758435077210c418f80c90846040c21c83d907ae0b5c15e8373085a0a2402e860681930ee4218827703e203b204ac27d012a0a9c14b811b019103ae07584390206108c246801f077204dc21840eb877210c4075810586ce03b609b801e81d70ee421880ed04be03aa076c15301da0edc173824881db054c2ed8153077204141ea83a1073a03b2082c153057a068c0e481fb085a056c1b2810501720e841618171084d04160ce82ea81db10c416180eb843a109a072c35706ca0b32068c363003d033e00680070016086a05bc047086102c616080e4815b097c0ca82828153173c00f40a7844614d40b8407583c6007a032c1f1003d015e0e783b10942008e1dc81cf038a04ec0c383b103a20fb40688023003e033c2d6830a8047061c1f681cf038a04ec1d881d101a209dc0a0806502be06bc10781b701ea081402b81cf003a07441f6843900ea117433e80a9014a08c401140a383c607c424f4091830a1752047c11505d101960e7808e80a306a40284053808e014a026c39500ca0e4a00fc457003e073c048401984f2013400c40918122007c22c81e703ca11b415c843a8123007c04880a30422084c22c81db01d60762051c43b003e0ae423682b501fd024600f8459011f09bc0ec824f031a0712036c1590585019603281a080cf0f9c15f82e30531017609d83030285013e1808305030604f200fc2c70cca04fc09d8015050a013c233826d016a074c2eb84cb0802029c00f404f84da0bdc04f845b009e014c237404f802a0c5c0e981c5038e04ec0428289057a157c181403f87da08a201ac15905c6085a001c1cf0386085c033812f01da000c0a6825b0069005e19980168033015400c812b059602ec110837c803f005402e8028802f00cc13c8246802b161c036801f09fa0514199808f08c6028c01f801d0952074c1438015009e12dc22480590a5600f400b80ac811f024403ec13709f1007e048808f04da0e440368091015200cc0e9801f0996012c004807d050e12dc01c801680fb14ac2d4401f81220e4403680a90066007c13c824104c2132a036c06d099a024410e84f880db132c019809109f2074c036814302aa06c403e406d806602d4121806d02ad02b60e9826a812300fc00e84a903a60a1c265826d0afe02d425b809108920054053c62f00da19e2048c28703a615fc25b852b0926132a01fc01d0952))) (q (ReplayFast.packedGroup 6 0x14407e40d98216169425980950006046406c859b027e03cc0da4119804611cc05e821d094a09e40198019023219ba00cc1d30032132a06cc09502420f1c06c810681e700040c3819301e6089c04381db006e1792093c05d086d042e09b802281fb061c091805481cb048c0c381270019019e0e7807500ce01ba01ec1cf018e03940e780668047008c28882b90079035e099811d0376083a01ec0230a220b4c01e408d820a044402a804b80a2061a01ec0230a220acc24c804b008e00f4218406f82c21762025c4ad015a012a01ec0f100a2059c01e84bd00f6104201ec05101ae0034061803c8097008c08b85108047008c25680410932008c2568053012a000c023843101fa120400081d3099609b404381c70096042c052808d00dd03f601184ad0292000c287819b00a60254023843101fa0f1c1a1814b064217ec000414b812a03f41e380f1000609e41408259067e05ca0a4c023095a010424c8023095a014c04a8003008e10c409f84810002061c0c980f581e609b2050c0f5023a044c05080850a950316062804302d60772011c4810046126204cc1a905c6026201ec03d082104ce0ed80c100a904c61098113034a0842094c11d00a9049e01d805481cb085c11d80d581ba021a044c0dd0475019602384a880270354072822a800b001400981890399007e2888053024e12cc09b8161003e121c00e81cf038a08440a08437041e0b8c044813700ca058407481290226083a094c4d704b6121a093c21d0a21040e023810281cb00dc07241098666097c0ac853c819f00fc08480ce816f02dc2f940cf819e0352092c1d502020862065c03b008501be06581e08063047c0188261007601ba015c1db00a20304061806902ce101c015803d02de015408f826100dd01e603d8079080d048e02880c103b503660528086819b03340aa4081819a0202065c0cd0195010e06c804281af035c021412182d2010a08ac1150085047e09280428223044402141138226010a01dc03b008500f601e804280f701ec021411d8246010a082c11d0085040608f804281fb07b402140f983ca010a077c1f3008501e603c8042818b031402140c18182010a061c0c3008503a61e482ba80030f5c00040e587b6000206ec1fb0001031e0938000817302e4000409d87c60002044c047011101b60de806c8137027404d406580ca13a205fc4b30006003a047c08f008502960e480008147011c020805c812b04c400040418566010404a81370471025603f8041056a080405f404180fe010402380eb002a0a2404280470b0a03aa03fc2b30082011c21b848703a619ac00a40418566080415e804100fe1a9414e808787b2000203fc045090e00040238437057a0f741ec839f0746074c1268287010d010615e804100fe011c05180eb012a14842cc819b067203a4024818505be0e6418d826c812b028c15a80430082011c075820105ba0b6c04a831f002a0ac40cb819f0c95028e15a82010146003c05280be812b05a41dc849902ba061c04a40bf808605a423881b5033206bc23a8187017e09740d98038814b0b742cc40a3857a006c1ec80418082000204ac3b90932028c0d7825d082201ec0c6407f80fe003a043c1cd084901fe00d83d88073012c034803902ad014607c8042807f0654000403783460002010c69d0085003606e8042801706e4259400380a201740058153006e068412a8003007e0a8400681e7078e076c0ec82a5018e04cc1848283038203d41d280a500420542033c59f05c50036033800c807f019c02180510016054c01b83b904fa0a9c01f80870752025403f829104ca166c04cc1e70429025601b8023007e00dc04383a90016019c0a98095039e0b62043c06702a600dc1e381e7001b0034021403f807e054c001800b00a207a407a827d00ba05140508085043d00fe01b81530006002c02881e905c609f4153814b0132190c16440038016054c12f8003000f09f413d4003810e097c0288153006e001c0de833303a200fc0a08002810f00dc14681a080cf002c0a9803703e60404033825f053207e40e0821480cf054c005803703e604041e3805103d20ea410a4051806e068409b803702a60ee40288498806f001c00083b9006e03940a6808700cd03961dc8120810f0ee4094400b800e000400580e500160ee4003800102a603bc166819d006e021c0a28137030503be003800b02a60ee4043814901fa06aa043c3b9000e002c07e810506ae054c04380ee8253054c0438121800e03f2082c0ef04be001c000800b02a60b341b28333031503f60008137006d03be0058007000201f601b806780a603f201bc0530959002e0058067008600dc0a986a080cf054c0f986a08017054c005868500860b3c01bc1e7001b0ee42cd400b872204141b5400787220594003814d02fa0724355400780fa054c003800b001a019c0fd8036801b001c0a9807d00160b8c033800d03f60704036407d800e098c0a983d903f609ca006c0670502068c150400b835a1782003c15300fa001c1dc82d102fa048429380ef034602e40138055016a09fc051821d0251001e0c8807d02ca054c2f9800d000e002c05b821b02fa0af40d181fb085606c41fa817102fd06c612f8527062906460a982e080fb05940be81c9077201f41b28191029901f60a9817d077209d40d1807d0542) (q (ReplayFast.packedGroup 6 0x640244001800a000c003801f0a42066c1048041001a002c243800f0002002400b400d81c2066c00a801306a2121a005c0110019002607b800a800300040044015802a002200cc0910015005e00580290011004e00880e6801f074c00440078636002a001c02d001e001c0048003050e005a001c02d001e000c003c041000e0114004800b002a074c00980f70051000e0018009000e003c01c81d3049a101c04981cc800f01ec0034017800611ca009c009001600fc12f8279002e0a0c01b80b48023027c004400d80160c6c0cd806280130014051807f008e049c0538003000a028c023810d00ba03b2002c00300120ae400240098006002416980048013000c004848b01e6000c01684b3023e04ac0354009805a000c0554005805a12ca001c003001a00f4009800d000600f415c800308e2003400440038022000c00c802d0016001426b8487039e08ba00cc0030ce60062001c019001e0034001803500f5006600580050022001c016831b06ee006426b82230d1e0c1c042813b0396121a00cc00b0022001c30482c5012d004e01684868023004c006800b06ee0f3400885668027003c0068039037a00d40068003090e00340ac83bf06860ebc1b983cd079e00461518252801b00b415a800d009e006c0e1849e801b00b415a807908e2034c017804d00a60082003c00f0072015a002c02d000a00ac0088007007a121a003c02b000e146c005831b06ee009c181400780560034008801902b2097c009806d0212046c171812f00b6063c003848705ea073c2a580250199001600e800b002204b413c800d0046075401982ff000a00ea015c2b9001900962f281e080230ad4006c00d002202b424381cf093e03e42cf80548027004c2434011801a00ac00880ad00260092008c0110057020c05681168033012c0364013839e05642d7401181a6008c0b081cf029e050402c806e801b0034159849e801b013c03d801b0016008c0b081a9005602c406f82d4801700b4006826d00be004400c800b0026029c007401980be0acc00540118206004402f82b9096500460348103001a017c25982d309160064028814300ea019c0218115011e08f4008816e80330034064814300c200c4110806500320a2a034c07d00bf0744006c02d001900ee0388080802702e40a2803f0026097c02f8073019d003600682b9090d003603d800c802702e401f8012801b121c2388051024603cc1df806900760032021c06b00d20304021816d00ed020e33981be80fb01fc055402f81a60584017407b85a6121a03cc1c3090d00e601c800e804b19cc0074001804a000201ac035000101de0b1800080eb07fc00040738136000200fc01f0271019e087800080c30894000405f828e000202ec0e30001016e2a9800080af02a4000405382ee0002026c15f0001012e068800080730cbc000402d87720002011c3310001007e17b80008037073c0698038801b0d0c0ab40018036169400680230002006c18f802d00c2017c00f869503ae080a00fc00100360aa400f802c805f055c01d802a804300842fe402d80360ad402580010046006c2d280530216013406484b3017a087402d84a5010a00cc245812103a604d40178079005a02ca026c04b0b4a01340758436809b0074025c001072202bc085804b0242107c08081a680970e442d2800100a6006c08584b301d2017421b402b81a606a4099401b800200ac0298057009a042c00d854300d6023c025848a8037006c015c0570002014c085804d09660484245802b00f9018617d802280af015c02680ad0216018403b800e80c3006c02bc04d015a042c069806f009a042c23880ad01a6121c16780c50365013615c804d0216015c026810b0b36019c24340578b36058407f8098809b00040298023057202fc02b82af0046000418f80530216092c1ba863500c2013202bc345055e092a013c567030204f200fc2350c6a092a00dc34d00450036085800100a6003c01382b501a600340e781310036007a013c10b001e12cc0a6801b056a009a006c48701de05d2000c00d0566000201cc06f02260474178400d8072042c00680d300ae01cc21b8487039e02840374073801a042c08080d3034d017606981610249015e006810b01a6015c04e80d3078e056c0bc85fd004211c202cc1130251015610781bb0265013e07c81cf0b3e035a01cc2b5000100360118137001900c607d80da801b00340208000804f04841e34019810a089a006c001004e003415a809f091604840588021032603cc0ed8107003202da006c001004e108c15a800d091500b6082811100a9009e013807f0001009e05580008033030c01c8244801b04840588079011a0392004c0c70012022401340018002008c006817b026e0062006c0c7001a08ec06e8008801b04dc0064027815a03e410a4019818e01d4045400d815a034c10a4009818e021a000c0270046002406c8003001e025418f808306e60002004c02700060364023805d012a008c01881d300120abc12583370b3e03d40004009802a074c04a812101e203542658019005a00ec0658009001a01cc03d821d071d00c6013809508e204fc04383c7014a06ca013c10b004603640238027024e08740db84210572048c07980690061009e07e80bb03a6087426b803300b2009c00a81d3009d03f605d848681e7) (ReplayFast.packedGroup 0 0x1680050006001c00f819b0a42082407080010bce)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 5 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h3 h10 h26 h28 h30 h33 h42 h44 h58 h59 h60 h64 h84 h95 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u25 := (R (R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58) u154 154)
  have u18 := (R (R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58) u154 154)
  have u61 := (R u57 (R u25 Z2925 25) 57)
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u17 := (R u25 (R u18 (R u1 Z819 1) 18) 25)
  have u82 := (R u18 Z864 18)
  have u27 := (R u57 (R u26 (R u25 Z1239 25) 26) 57)
  have u29 := (R u57 (R u26 (R u25 Z1242 25) 26) 57)
  have u9 := (R u57 (R u26 (R u25 Z1245 25) 26) 57)
  have u46 := (R (R (R (R u42 (R (R Z2140 u10 10) u41 41) 42) u44 44) u58 58) u170 170)
  have u34 := (R (R (R (R u42 (R (R Z2141 u10 10) u41 41) 42) u44 44) u58 58) u170 170)
  have u110 := (R u46 Z2329 46)
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u98 := (R u34 Z1712 34)
  have u38 := (R u46 (R u37 (R u34 Z1910 34) 37) 46)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u132 := (R Z3351 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u144 := (R Z3469 u194 194)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u152 := (R Z3545 u194 194)
  have u159 := (R Z3608 u196 196)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u168 := (R Z3689 u194 194)
  have u174 := (R Z3742 u194 194)
  have u175 := (R Z3752 u196 196)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1606,Z3902,(R u65 Z19 65)⟩,⟨(R (R Z491 u90 90) u106 106),Z2057,(R Z4044 u27 27),(R (R Z491 u90 90) u106 106)⟩,⟨Z771,(R (R (R Z2615 u49 49) u59 59) u179 179),Z4146,Z771⟩,⟨(R u7 Z1146 7),(R Z2829 u183 183),(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩,⟨⟨Z141,Z1765,(R Z3944 u29 29),Z141⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R Z2273 u106 106) u124 124),(R Z4064 u29 29),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z797,(R u60 Z2661 60),Z797,Z797⟩,⟨(R (R Z1203 u20 20) u152 152),Z2892,(R (R Z1203 u20 20) u152 152),(R (R Z1203 u20 20) u152 152)⟩⟩,⟨⟨Z293,(R Z1866 u98 98),Z3965,Z293⟩,⟨Z628,Z2389,Z4094,Z628⟩,⟨(R u84 Z948 84),(R u101 Z2742 101),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1228,(R u122 Z3195 122),Z1228,Z1228⟩⟩,⟨⟨(R u7 Z342 7),(R u37 (R u7 Z1971 7) 37),Z4007,(R u7 Z342 7)⟩,⟨(R u7 Z713 7),(R u46 Z2450 46),Z4119,(R u7 Z713 7)⟩,⟨Z1064,Z2791,Z1064,Z1064⟩,⟨(R (R (R Z1499 u89 89) u95 95) u125 125),Z3293,(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R (R Z1499 u89 89) u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3916,(R u65 Z26 65)⟩,⟨(R (R (R (R Z519 u3 3) u9 9) u27 27) u139 139),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R Z4049 u27 27),(R (R (R (R Z519 u3 3) u9 9) u27 27) u139 139)⟩,⟨Z776,(R (R (R Z2620 u49 49) u59 59) u179 179),Z4151,Z776⟩,⟨(R u71 Z1161 71),Z2839,(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨(R u84 Z181 84),Z1799,Z3949,(R u84 Z181 84)⟩,⟨Z575,(R u46 (R u42 Z2330 42) 46),Z4071,Z575⟩,⟨Z801,(R u84 Z2680 84),Z801,Z801⟩,⟨(R u84 Z1213 84),Z2901,(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u135 135),(R u37 Z1885 37),Z3972,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u135 135)⟩,⟨(R Z646 u69 69),(R Z2404 u175 175),Z4103,(R Z646 u69 69)⟩,⟨(R u84 Z1004 84),Z2758,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1391 u89 89) u123 123),Z3211,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z362 71),(R u101 (R u71 Z1997 71) 101),Z4012,(R u71 Z362 71)⟩,⟨(R u7 Z725 7),Z2469,Z4123,(R u7 Z725 7)⟩,⟨Z1105,Z2795,Z1105,Z1105⟩,⟨Z1534,Z3300,Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1654 u95 95),Z3928,(R u65 Z62 65)⟩,⟨Z525,(R (R Z2219 u105 105) u123 123),(R Z4054 u29 29),Z525⟩,⟨Z785,(R Z2645 u123 123),Z4156,Z785⟩,⟨(R u71 Z1174 71),Z2859,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨(R u84 Z186 84),Z1818,Z3954,(R u84 Z186 84)⟩,⟨Z588,(R u46 Z2339 46),Z4075,Z588⟩,⟨Z806,(R u84 Z2689 84),Z806,Z806⟩,⟨(R u84 Z1220 84),Z2908,(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩,⟨⟨(R u71 Z331 71),(R u101 Z1895 101),Z3976,(R u71 Z331 71)⟩,⟨Z679,Z2414,Z4108,Z679⟩,⟨(R u84 (R Z1019 u82 82) 84),Z2768,(R u84 (R Z1019 u82 82) 84),(R u84 (R Z1019 u82 82) 84)⟩,⟨Z1426,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z1426,Z1426⟩⟩,⟨⟨(R u65 Z415 65),Z2031,(R (R Z4034 u27 27) u29 29),(R u65 Z415 65)⟩,⟨(R u71 Z742 71),(R Z2484 u110 110),Z4129,(R u71 Z742 71)⟩,⟨(R Z1124 u82 82),Z2802,(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨Z1541,Z3310,Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1658,Z3938,(R u71 (R u65 Z115 65) 71)⟩,⟨Z540,Z2256,(R Z4059 u29 29),Z540⟩,⟨Z791,Z2650,Z4161,Z791⟩,⟨Z1196,(R (R Z2884 u64 64) u184 184),Z1196,Z1196⟩⟩,⟨⟨Z285,(R u34 Z1831 34),Z3959,Z285⟩,⟨Z596,(R u46 (R u42 Z2348 42) 46),Z4084,Z596⟩,⟨(R (R (R u18 (R (R Z887 u2 2) u17 17) 18) u20 20) u146 146),(R u37 Z2703 37),(R (R (R u18 (R (R Z887 u2 2) u17 17) 18) u20 20) u146 146),(R (R (R u18 (R (R Z887 u2 2) u17 17) 18) u20 20) u146 146)⟩,⟨Z1224,(R u122 (R u121 Z2977 121) 122),Z1224,Z1224⟩⟩,⟨⟨(R u7 Z337 7),(R u101 Z1934 101),(R Z4001 u29 29),(R u7 Z337 7)⟩,⟨(R Z702 u110 110),Z2435,Z4113,(R Z702 u110 110)⟩,⟨Z1023,Z2783,Z1023,Z1023⟩,⟨(R (R (R Z1495 u89 89) u95 95) u125 125),(R (R (R Z3260 u95 95) u123 123) u125 125),(R (R (R Z1495 u89 89) u95 95) u125 125),(R (R (R Z1495 u89 89) u95 95) u125 125)⟩⟩,⟨⟨Z467,Z2051,(R Z4039 u27 27),Z467⟩,⟨Z764,(R u34 (R u18 Z2557 18) 34),Z4141,Z764⟩,⟨Z1129,Z2813,Z1129,Z1129⟩,⟨Z1562,(R Z3315 u124 124),Z1562,Z1562⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1614,(R Z3906 u27 27),(R u65 Z21 65)⟩,⟨(R (R Z492 u90 90) u106 106),Z2061,(R Z4045 u27 27),(R (R Z492 u90 90) u106 106)⟩,⟨Z772,(R (R (R Z2616 u49 49) u59 59) u179 179),Z4147,Z772⟩,⟨(R u7 Z1148 7),Z2833,(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R (R (R (R Z164 u2 2) u3 3) u20 20) u132 132),Z1773,Z3945,(R (R (R (R Z164 u2 2) u3 3) u20 20) u132 132)⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R u46 (R u37 Z2278 37) 46),Z4066,(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z798,(R u60 Z2664 60),Z798,Z798⟩,⟨(R (R Z1205 u20 20) u152 152),Z2894,(R (R Z1205 u20 20) u152 152),(R (R Z1205 u20 20) u152 152)⟩⟩,⟨⟨(R u7 Z304 7),(R Z1867 u98 98),Z3967,(R u7 Z304 7)⟩,⟨Z631,Z2392,Z4096,Z631⟩,⟨(R u84 Z952 84),Z2753,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1388 u89 89) u95 95),(R u122 Z3197 122),(R (R Z1388 u89 89) u95 95),(R (R Z1388 u89 89) u95 95)⟩⟩,⟨⟨(R u7 Z343 7),(R u37 (R u7 Z1973 7) 37),Z4009,(R u7 Z343 7)⟩,⟨(R u7 Z714 7),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4120,(R u7 Z714 7)⟩,⟨Z1067,Z2792,Z1067,Z1067⟩,⟨Z1528,Z3294,Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1647,Z3920,(R u65 Z32 65)⟩,⟨Z520,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R Z4050 u29 29),Z520⟩,⟨Z777,(R (R Z2641 u113 113) u123 123),Z4152,Z777⟩,⟨(R u71 Z1165 71),Z2841,(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨(R u84 Z183 84),Z1813,Z3950,(R u84 Z183 84)⟩,⟨Z576,(R u46 Z2332 46),Z4072,Z576⟩,⟨Z802,(R u84 Z2683 84),Z802,Z802⟩,⟨(R u84 Z1215 84),Z2903,(R u84 Z1215 84),(R u84 Z1215 84)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),Z3973,(R u71 Z320 71)⟩,⟨(R Z647 u69 69),Z2409,Z4104,(R Z647 u69 69)⟩,⟨(R u84 Z1005 84),Z2762,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3231,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 (R u71 Z1999 71) 101),Z4013,(R u71 Z368 71)⟩,⟨(R u71 Z733 71),Z2479,Z4124,(R u71 Z733 71)⟩,⟨Z1112,Z2796,Z1112,Z1112⟩,⟨Z1535,Z3304,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1655 u95 95),Z3930,(R u65 Z63 65)⟩,⟨Z529,(R (R Z2220 u105 105) u123 123),(R Z4055 u29 29),Z529⟩,⟨Z787,Z2647,Z4157,Z787⟩,⟨Z1182,(R (R Z2880 u64 64) u184 184),Z1182,Z1182⟩⟩,⟨⟨(R u84 Z187 84),(R u34 Z1822 34),Z3955,(R u84 Z187 84)⟩,⟨Z593,(R u46 (R u42 Z2341 42) 46),Z4077,Z593⟩,⟨(R u65 Z849 65),(R u84 Z2692 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u84 Z1221 84),Z2909,(R u84 Z1221 84),(R u84 Z1221 84)⟩⟩,⟨⟨(R u71 Z332 71),(R u101 Z1896 101),Z3978,(R u71 Z332 71)⟩,⟨Z680,Z2418,Z4109,Z680⟩,⟨(R u84 (R Z1020 u82 82) 84),Z2771,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u84 Z1428 84),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z2033 u38 38) u168 168),(R Z4035 u27 27),(R u65 Z418 65)⟩,⟨(R u71 Z746 71),(R Z2485 u110 110),Z4130,(R u71 Z746 71)⟩,⟨(R Z1125 u82 82),Z2806,(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨Z1542,(R Z3311 u124 124),Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 (R u65 Z1698 65) 101),Z3939,(R u71 (R u65 Z125 65) 71)⟩,⟨Z541,Z2258,(R Z4060 u29 29),Z541⟩,⟨Z794,(R u60 Z2652 60),Z4163,Z794⟩,⟨Z1197,(R (R Z2885 u64 64) u184 184),Z1197,Z1197⟩⟩,⟨⟨Z287,(R (R Z1843 u44 44) u164 164),Z3961,Z287⟩,⟨Z597,(R (R u46 (R Z2353 u38 38) 46) u174 174),Z4088,Z597⟩,⟨Z917,(R (R (R Z2722 u49 49) u61 61) u181 181),Z917,Z917⟩,⟨(R u84 Z1225 84),(R (R u122 (R (R Z2998 u90 90) u106 106) 122) u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1957 u98 98) u110 110),Z4002,(R u7 Z339 7)⟩,⟨(R Z703 u110 110),(R u46 Z2437 46),Z4116,(R Z703 u110 110)⟩,⟨Z1051,Z2786,Z1051,Z1051⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R Z3262 u95 95) u123 123),(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R (R Z1496 u89 89) u95 95) u125 125)⟩⟩,⟨⟨Z477,Z2054,(R Z4040 u27 27),Z477⟩,⟨Z765,(R u34 (R u18 Z2560 18) 34),Z4142,Z765⟩,⟨(R u7 Z1135 7),Z2815,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1563,(R Z3316 u124 124),Z1563,Z1563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z3908 u29 29),(R u65 Z22 65)⟩,⟨Z493,Z2170,(R Z4046 u27 27),Z493⟩,⟨Z774,(R (R (R Z2618 u49 49) u59 59) u179 179),Z4148,Z774⟩,⟨(R u7 Z1149 7),Z2834,(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨Z178,(R (R (R Z1787 u3 3) u33 33) u163 163),Z3947,Z178⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R u101 Z2317 101),Z4067,(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z799,Z2674,Z799,Z799⟩,⟨(R u84 Z1209 84),Z2897,(R u84 Z1209 84),(R u84 Z1209 84)⟩⟩,⟨⟨(R u7 Z305 7),(R Z1868 u98 98),Z3968,(R u7 Z305 7)⟩,⟨Z635,Z2394,Z4100,Z635⟩,⟨Z969,Z2754,Z969,Z969⟩,⟨(R (R (R Z1389 u89 89) u95 95) u123 123),(R u122 Z3202 122),(R (R (R Z1389 u89 89) u95 95) u123 123),(R (R (R Z1389 u89 89) u95 95) u123 123)⟩⟩,⟨⟨(R u7 Z344 7),(R u37 (R u7 Z1974 7) 37),Z4010,(R u7 Z344 7)⟩,⟨(R u7 Z722 7),Z2466,Z4121,(R u7 Z722 7)⟩,⟨(R Z1072 u69 69),Z2793,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1529,Z3298,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1651,Z3924,(R u65 Z33 65)⟩,⟨Z522,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z4052 u29 29),Z522⟩,⟨Z778,(R (R Z2642 u113 113) u123 123),Z4153,Z778⟩,⟨(R u71 Z1167 71),Z2855,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u84 Z184 84),Z1814,Z3952,(R u84 Z184 84)⟩,⟨Z579,(R u46 (R u42 Z2335 42) 46),Z4073,Z579⟩,⟨Z803,Z2685,Z803,Z803⟩,⟨Z1217,Z2906,Z1217,Z1217⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1889 101),Z3974,(R u71 Z321 71)⟩,⟨Z652,Z2411,Z4106,Z652⟩,⟨(R u84 (R Z1017 u82 82) 84),Z2764,(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨(R (R (R Z1393 u89 89) u95 95) u123 123),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R (R (R Z1393 u89 89) u95 95) u123 123),(R (R (R Z1393 u89 89) u95 95) u123 123)⟩⟩,⟨⟨(R u71 Z370 71),(R u101 (R u71 Z2000 71) 101),Z4015,(R u71 Z370 71)⟩,⟨(R u71 Z736 71),(R Z2482 u110 110),Z4125,(R u71 Z736 71)⟩,⟨Z1118,Z2798,Z1118,Z1118⟩,⟨Z1536,Z3305,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1656 u95 95),Z3932,(R u65 Z66 65)⟩,⟨Z535,(R (R Z2222 u105 105) u123 123),(R Z4057 u29 29),Z535⟩,⟨Z788,Z2648,Z4158,Z788⟩,⟨Z1184,(R (R Z2881 u64 64) u184 184),Z1184,Z1184⟩⟩,⟨⟨Z189,Z1828,Z3956,Z189⟩,⟨Z594,(R u46 (R u42 Z2342 42) 46),Z4078,Z594⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),(R Z2694 u124 124),(R (R (R Z859 u82 82) u89 89) u113 113),(R (R (R Z859 u82 82) u89 89) u113 113)⟩,⟨Z1222,Z2910,Z1222,Z1222⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1901 101),Z3979,(R u71 (R Z333 u69 69) 71)⟩,⟨Z684,Z2427,Z4110,Z684⟩,⟨(R u84 Z1021 84),Z2780,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u84 Z1437 84),(R (R Z3258 u123 123) u125 125),(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩,⟨⟨(R u65 Z424 65),Z2048,(R Z4037 u27 27),(R u65 Z424 65)⟩,⟨Z758,(R Z2487 u110 110),Z4131,Z758⟩,⟨Z1126,Z2808,Z1126,Z1126⟩,⟨Z1546,(R Z3312 u124 124),Z1546,Z1546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u42 (R u34 Z1726 34) 42),Z3941,(R u71 (R u65 Z126 65) 71)⟩,⟨Z545,Z2267,(R Z4061 u29 29),Z545⟩,⟨Z795,(R u60 Z2655 60),Z4164,Z795⟩,⟨Z1198,Z2886,Z1198,Z1198⟩⟩,⟨⟨Z290,Z1852,(R Z3963 u27 27),Z290⟩,⟨Z598,Z2382,Z4090,Z598⟩,⟨(R (R (R (R (R Z938 u3 3) u17 17) u20 20) u27 27) u147 147),(R u101 Z2729 101),(R (R (R (R (R Z938 u3 3) u17 17) u20 20) u27 27) u147 147),(R (R (R (R (R Z938 u3 3) u17 17) u20 20) u27 27) u147 147)⟩,⟨(R u84 Z1226 84),Z3158,(R u84 Z1226 84),(R u84 Z1226 84)⟩⟩,⟨⟨(R u7 Z340 7),Z1958,Z4004,(R u7 Z340 7)⟩,⟨(R Z704 u110 110),(R u46 Z2439 46),Z4117,(R Z704 u110 110)⟩,⟨Z1054,Z2788,Z1054,Z1054⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R (R Z3263 u95 95) u123 123) u125 125),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z2055,(R Z4042 u27 27),(R (R Z489 u90 90) u106 106)⟩,⟨Z768,(R (R (R Z2590 u82 82) u98 98) u113 113),Z4143,Z768⟩,⟨(R u7 Z1137 7),Z2817,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z1574 u27 27) u29 29) u159 159),Z3896,(R (R (R Z1574 u27 27) u29 29) u159 159),(R (R (R Z1574 u27 27) u29 29) u159 159)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3910,(R u65 Z23 65)⟩,⟨(R (R (R (R Z514 u3 3) u9 9) u27 27) u139 139),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R Z4048 u27 27),(R (R (R (R Z514 u3 3) u9 9) u27 27) u139 139)⟩,⟨Z775,(R (R Z2619 u59 59) u179 179),Z4149,Z775⟩,⟨(R u71 Z1158 71),Z2837,(R u71 Z1158 71),(R u71 Z1158 71)⟩⟩,⟨⟨(R u84 Z179 84),(R (R (R Z1788 u3 3) u33 33) u163 163),Z3948,(R u84 Z179 84)⟩,⟨Z574,(R (R (R Z2325 u105 105) u110 110) u125 125),Z4069,Z574⟩,⟨Z800,(R u84 Z2677 84),Z800,Z800⟩,⟨Z1210,Z2900,Z1210,Z1210⟩⟩,⟨⟨(R u7 Z316 7),Z1869,Z3970,(R u7 Z316 7)⟩,⟨Z641,Z2401,Z4102,Z641⟩,⟨(R u84 Z1001 84),Z2755,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R Z3208 u110 110) u125 125),(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R (R Z1390 u89 89) u95 95) u123 123)⟩⟩,⟨⟨(R u71 Z361 71),(R u101 (R u71 Z1988 71) 101),Z4011,(R u71 Z361 71)⟩,⟨(R u7 Z723 7),Z2467,Z4122,(R u7 Z723 7)⟩,⟨Z1076,Z2794,Z1076,Z1076⟩,⟨Z1530,Z3299,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1653 u95 95),Z3926,(R (R u65 Z34 65) u69 69)⟩,⟨Z523,Z2214,(R Z4053 u29 29),Z523⟩,⟨(R Z780 u144 144),(R (R Z2644 u113 113) u123 123),Z4154,(R Z780 u144 144)⟩,⟨(R u71 Z1171 71),Z2858,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨Z185,Z1817,Z3953,Z185⟩,⟨Z581,(R u46 (R u42 Z2336 42) 46),Z4074,Z581⟩,⟨Z804,(R u84 Z2686 84),Z804,Z804⟩,⟨(R u84 Z1219 84),Z2907,(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨(R u71 Z322 71),(R u101 Z1890 101),Z3975,(R u71 Z322 71)⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z2412,Z4107,(R (R (R Z673 u10 10) u30 30) u142 142)⟩,⟨(R u84 (R Z1018 u82 82) 84),Z2766,(R u84 (R Z1018 u82 82) 84),(R u84 (R Z1018 u82 82) 84)⟩,⟨(R u84 Z1425 84),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨Z386,Z2028,Z4016,Z386⟩,⟨(R u71 Z740 71),(R Z2483 u110 110),Z4128,(R u71 Z740 71)⟩,⟨(R Z1123 u82 82),Z2799,(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨Z1540,Z3306,Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R Z1657 u95 95),Z3936,(R (R Z87 u82 82) u98 98)⟩,⟨Z538,Z2254,(R Z4058 u29 29),Z538⟩,⟨Z790,(R u60 Z2649 60),Z4160,Z790⟩,⟨Z1191,(R (R Z2883 u64 64) u184 184),Z1191,Z1191⟩⟩,⟨⟨Z284,(R u34 Z1830 34),Z3958,Z284⟩,⟨Z595,(R u46 Z2345 46),Z4080,Z595⟩,⟨(R u26 (R u18 Z882 18) 26),Z2700,(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨Z1223,Z2911,Z1223,Z1223⟩⟩,⟨⟨Z334,(R u101 (R Z1904 u69 69) 101),(R Z4000 u27 27),Z334⟩,⟨(R Z701 u110 110),Z2430,Z4112,(R Z701 u110 110)⟩,⟨(R u84 (R Z1022 u82 82) 84),Z2781,(R u84 (R Z1022 u82 82) 84),(R u84 (R Z1022 u82 82) 84)⟩,⟨(R (R Z1443 u90 90) u124 124),(R (R (R Z3259 u95 95) u123 123) u125 125),(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z2049,(R Z4038 u27 27),(R (R Z436 u89 89) u105 105)⟩,⟨Z761,Z2541,Z4140,Z761⟩,⟨(R Z1128 u82 82),Z2811,(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨(R Z1551 u90 90),(R Z3313 u124 124),(R Z1551 u90 90),(R Z1551 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u162 162),(R Z3943 u27 27),(R u71 (R u65 Z127 65) 71)⟩,⟨Z546,(R (R Z2270 u106 106) u124 124),(R Z4063 u29 29),Z546⟩,⟨Z796,(R u60 Z2658 60),Z4167,Z796⟩,⟨Z1202,Z2890,Z1202,Z1202⟩⟩,⟨⟨Z291,Z1861,(R Z3964 u29 29),Z291⟩,⟨(R (R (R (R Z625 u5 5) u9 9) u29 29) u141 141),Z2388,Z4092,(R (R (R (R Z625 u5 5) u9 9) u29 29) u141 141)⟩,⟨(R u84 Z945 84),(R u101 Z2736 101),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u84 Z1227 84),(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190),(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩,⟨⟨(R u7 Z341 7),(R u37 (R u7 Z1962 7) 37),Z4005,(R u7 Z341 7)⟩,⟨(R u7 Z710 7),Z2444,Z4118,(R u7 Z710 7)⟩,⟨Z1058,Z2790,Z1058,Z1058⟩,⟨(R (R Z1498 u89 89) u125 125),Z3292,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z2056,(R Z4043 u27 27),(R (R Z490 u90 90) u106 106)⟩,⟨Z770,Z2594,Z4145,Z770⟩,⟨(R u7 Z1139 7),Z2824,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z1579 u27 27) u29 29) u159 159),Z3898,(R (R (R Z1579 u27 27) u29 29) u159 159),(R (R (R Z1579 u27 27) u29 29) u159 159)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2479316 ok2479316)
