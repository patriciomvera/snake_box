import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2076605 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 139100906021037) (lf 202317522370608) (lf 138551887888456)) (node (lf 2214764553) (lf 1477224663142137864) (lf 69826975096895) (lf 2214764553)) (node (lf 99517413531813) (lf 1777877) (lf 3457321) (lf 99517413531813)) (node (lf 35737416572945) (lf 1585320401457348640) (lf 3219847) (lf 35737416572945))) (node (node (lf 7231862348606289805445) (lf 69823350956091) (lf 1859763) (lf 7231862348606289805445)) (node (lf 121506572230805) (lf 6241755205) (lf 141304359002337) (lf 121506572230805)) (node (lf 1333091880732508168) (lf 9224371956933029675162) (lf 3408193) (lf 1333091880732508168)) (node (lf 1482931) (lf 13208400242012121219142) (lf 105563585773596) (lf 1482931))) (node (node (lf 1425552) (lf 1144019871287689390) (lf 8523833451) (lf 1425552)) (node (lf 4362346525) (lf 6510223433) (lf 3326211) (lf 4362346525)) (node (lf 1053944579064422562) (lf 105181121531399715726917660) (lf 3260747) (lf 1053944579064422562)) (node (lf 1564857) (lf 109412288176133265261609002) (lf 98967589650476) (lf 1564857))) (node (node (lf 29139004465171) (lf 1613893) (lf 1711436586065690716) (lf 29139004465171)) (node (lf 11476967587) (lf 12544200348022960848916) (lf 3326223) (lf 11476967587)) (node (lf 4228243495) (lf 9298167940976811344028) (lf 3539297) (lf 4228243495)) (node (lf 11585104749883086422042) (lf 130307833036972) (lf 138550545711156) (lf 11585104749883086422042)))) (node (node (node (lf 872488965) (lf 139101174472885) (lf 1007735) (lf 139652204838996)) (node (lf 18790744072) (lf 128106595131529) (lf 14093884496544902398014) (lf 18790744072)) (node (lf 1368103) (lf 15101272277) (lf 3391789) (lf 1368103)) (node (lf 97318524526761) (lf 141302345490653) (lf 3441021) (lf 97318524526761))) (node (node (lf 4899086345) (lf 69823216705567) (lf 205617131085926) (lf 4899086345)) (node (lf 121506840682637) (lf 15906513101) (lf 17249050849) (lf 121506840682637)) (node (lf 8560118009301034123400) (lf 53332555816989) (lf 3522881) (lf 8560118009301034123400)) (node (lf 1466531) (lf 128108608413863) (lf 1277980) (lf 1466531))) (node (node (lf 5436219409) (lf 175926223028272) (lf 8255135803) (lf 5436219409)) (node (lf 4362346513) (lf 123709085556937) (lf 3514795) (lf 4362346513)) (node (lf 11068532859376786292748) (lf 121510733455517) (lf 3424597) (lf 11068532859376786292748)) (node (lf 12953526453) (lf 16040943843) (lf 116559775957036) (lf 12953526453))) (node (node (lf 3556941829) (lf 117111478853765) (lf 208915598770268) (lf 3556941829)) (node (lf 15235113123) (lf 990910679573217476) (lf 3473689) (lf 15235113123)) (node (lf 16040468655) (lf 69825498701915) (lf 3195245) (lf 16040468655)) (node (lf 9224227824150620029098) (lf 7449927727) (lf 1523770) (lf 9224227824150620029098)))) (node (node (node (lf 4630814725) (lf 103915996946589) (lf 1007667) (lf 139653010145376)) (node (lf 120409073885339) (lf 181426532859980) (lf 141304358887615) (lf 120409073885339)) (node (lf 127004935774371) (lf 6241869851) (lf 3424565) (lf 127004935774371)) (node (lf 97318390276241) (lf 9445746397715736690848) (lf 3359103) (lf 97318390276241))) (node (node (lf 109960827576452) (lf 140200686117051) (lf 17181769912) (lf 109960827576452)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 1157564759124213952) (lf 8117414155484147122316)) (node (lf 10994520702001000833058) (lf 68725987057749) (lf 3260743) (lf 10994520702001000833058)) (node (lf 169328347856916) (lf 15638257865) (lf 94569274638376) (lf 169328347856916))) (node (node (lf 11879587985) (lf 175926222913568) (lf 16980598971) (lf 11879587985)) (node (lf 106113677893777) (lf 1745107) (lf 3227913) (lf 106113677893777)) (node (lf 6936768500368374268044) (lf 123709890928797) (lf 3277151) (lf 6936768500368374268044)) (node (lf 1581241) (lf 1941613) (lf 138550008840236) (lf 1581241))) (node (node (lf 46732801187861) (lf 1630279) (lf 1153060609606910172) (lf 46732801187861)) (node (lf 29140078338083) (lf 990910679573102740) (lf 3277083) (lf 29140078338083)) (node (lf 8781505959783715651750) (lf 15101321435) (lf 3441009) (lf 8781505959783715651750)) (node (lf 9224227823600260169882) (lf 140203773485231) (lf 1572928) (lf 9224227823600260169882)))) (node (node (node (lf 13221601413) (lf 9298023808194401632412) (lf 2056419) (lf 138553901154406)) (node (lf 10478164982626875818004) (lf 15705260236) (lf 1153061709118423230) (lf 10478164982626875818004)) (node (lf 1035923583082487970) (lf 14832853147) (lf 3359035) (lf 1035923583082487970)) (node (lf 1466419) (lf 15504007331) (lf 92369446043676) (lf 1466419))) (node (node (lf 95118293049477) (lf 12819325103) (lf 8523849851) (lf 95118293049477)) (node (lf 1318945) (lf 1712209) (lf 3227907) (lf 1318945)) (node (lf 129204361732267) (lf 68725718556749) (lf 3490121) (lf 129204361732267)) (node (lf 846777897163571348) (lf 1925227) (lf 123156577386536) (lf 846777897163571348))) (node (node (lf 1812111379) (lf 9445602264933595545776) (lf 16846250171) (lf 1812111379)) (node (lf 123158188531856) (lf 51132995510293) (lf 3162383) (lf 123158188531856)) (node (lf 8707709976289488437388) (lf 121510330736797) (lf 3408225) (lf 8707709976289488437388)) (node (lf 12953526441) (lf 8389500973) (lf 116560312827956) (lf 12953526441))) (node (node (lf 117110136283269) (lf 15436677319) (lf 1153060608667254972) (lf 117110136283269)) (node (lf 10773096719422698307588) (lf 1777863) (lf 3178789) (lf 10773096719422698307588)) (node (lf 4362477615) (lf 139653010940122) (lf 3252619) (lf 4362477615)) (node (lf 103916399665325) (lf 139654017630382) (lf 116561655005256) (lf 103916399665325))))) (node (node (node (node (lf 1335429) (lf 139100906021021) (lf 1657385143260282928) (lf 123159530176596)) (node (lf 153933775536136) (lf 114912455614661) (lf 69826438225983) (lf 153933775536136)) (node (lf 95119098552453) (lf 15101272265) (lf 3522857) (lf 95119098552453)) (node (lf 4362477609) (lf 12986944728738600452128) (lf 3375485) (lf 4362477609))) (node (node (lf 1122313) (lf 69823350956079) (lf 1728691) (lf 1122313)) (node (lf 88521223348365) (lf 7315497029) (lf 141304359002305) (lf 88521223348365)) (node (lf 1333091880732491784) (lf 1810525) (lf 3440961) (lf 1333091880732491784)) (node (lf 12550840499) (lf 13208400242012121219110) (lf 109961632350236) (lf 12550840499))) (node (node (lf 1187857) (lf 1581121) (lf 8523833435) (lf 1187857)) (node (lf 6509830173) (lf 53331750363153) (lf 3350935) (lf 6509830173)) (node (lf 1417261) (lf 123709890978005) (lf 3342667) (lf 1417261)) (node (lf 1515687) (lf 16040960235) (lf 102266124582956) (lf 1515687))) (node (node (lf 46732801122323) (lf 1459208065542299652) (lf 208915598884972) (lf 46732801122323)) (node (lf 15235063971) (lf 1531274456545656852) (lf 3457297) (lf 15235063971)) (node (lf 7449600047) (lf 9298167940976811278492) (lf 3359079) (lf 7449600047)) (node (lf 105015911211163) (lf 1957999) (lf 139650057355316) (lf 105015911211163)))) (node (node (node (lf 2483101701) (lf 106115557073053) (lf 974931) (lf 1835104)) (node (lf 153933775536136) (lf 8560262142083443769540) (lf 14093884496544365527102) (lf 153933775536136)) (node (lf 56628003282983) (lf 14564368585) (lf 3522861) (lf 56628003282983)) (node (lf 106114751783085) (lf 123709890961569) (lf 3473789) (lf 106114751783085))) (node (node (lf 4899282953) (lf 11732696719070832476190) (lf 17248887001) (lf 4899282953)) (node (lf 121508719763613) (lf 14832738501) (lf 17249050817) (lf 121508719763613)) (node (lf 1400875) (lf 68725718605909) (lf 3547567) (lf 1400875)) (node (lf 12550824099) (lf 1071984270166999238) (lf 126454307012636) (lf 12550824099))) (node (node (lf 82209907429036952849055752) (lf 175926223028256) (lf 17114833147) (lf 82209907429036952849055752)) (node (lf 6509830161) (lf 123159329734856) (lf 3547567) (lf 6509830161)) (node (lf 11068532857727317475340) (lf 139103053766813) (lf 3490133) (lf 11068532857727317475340)) (node (lf 12416622761) (lf 16040943787) (lf 123156845821996) (lf 12416622761))) (node (node (lf 5704425477) (lf 117111747289221) (lf 141304224768221) (lf 5704425477)) (node (lf 8338730055520019054755) (lf 990910679573217428) (lf 3490073) (lf 8338730055520019054755)) (node (lf 11745452199) (lf 69825498701855) (lf 3285391) (lf 11745452199)) (node (lf 9224227824150620029082) (lf 8523735087) (lf 109964048269376) (lf 9224227824150620029082)))) (node (node (node (lf 11074084997) (lf 139100905971885) (lf 811059) (lf 1884262)) (node (lf 14631010459) (lf 1794253) (lf 141304358756543) (lf 14631010459)) (node (lf 11745435815) (lf 6376087579) (lf 3473717) (lf 11745435815)) (node (lf 106114751766673) (lf 9445746396616225063072) (lf 3383707) (lf 106114751766673))) (node (node (lf 9887797112474236461060) (lf 12953575599) (lf 17181638840) (lf 9887797112474236461060)) (node (lf 8117414157133615890572) (lf 14832738445) (lf 3162371) (lf 8117414157133615890572)) (node (lf 10994736874783114616866) (lf 53332555767837) (lf 3342663) (lf 10994736874783114616866)) (node (lf 1387137825643986964) (lf 15638257833) (lf 98967321215016) (lf 1387137825643986964))) (node (node (lf 14027071633) (lf 141300197744801) (lf 17114816747) (lf 14027071633)) (node (lf 123705863938193) (lf 14698586323) (lf 3178765) (lf 123705863938193)) (node (lf 8707655931444491223180) (lf 139103322218701) (lf 3318163) (lf 8707655931444491223180)) (node (lf 1515689) (lf 8389501035) (lf 102266661453876) (lf 1515689))) (node (node (lf 99516339626117) (lf 21878079559) (lf 1153060609606910140) (lf 99516339626117)) (node (lf 29140078370853) (lf 14967054547) (lf 3326235) (lf 29140078370853)) (node (lf 1450033) (lf 140202833862875) (lf 3457393) (lf 1450033)) (node (lf 106115557187757) (lf 139654017663206) (lf 126456722931776) (lf 106115557187757)))) (node (node (node (lf 11074183301) (lf 1564735) (lf 2056403) (lf 139654889193596)) (node (lf 10478164982626875768844) (lf 5436448837) (lf 1153061708313116862) (lf 10478164982626875768844)) (node (lf 1384489) (lf 14967070875) (lf 3277119) (lf 1384489)) (node (lf 3959857203) (lf 15772442787) (lf 94568469331996) (lf 3959857203))) (node (node (lf 112711552966797) (lf 17114325179) (lf 8389615723) (lf 112711552966797)) (node (lf 35736342749213) (lf 53331750395977) (lf 3252619) (lf 35736342749213)) (node (lf 102815948431523) (lf 68725718556701) (lf 3162443) (lf 102815948431523)) (node (lf 828761849185206420) (lf 7449976939) (lf 1376296) (lf 828761849185206420))) (node (node (lf 1220629) (lf 9445602264933595545760) (lf 16846119099) (lf 1220629)) (node (lf 2617548835) (lf 1531274456545771588) (lf 3211535) (lf 2617548835)) (node (lf 4228259887) (lf 139103053717661) (lf 3440993) (lf 4228259887)) (node (lf 1531963) (lf 13429788191944845393964) (lf 123157382692916) (lf 1531963))) (node (node (lf 98966516703364) (lf 1646665) (lf 2089087) (lf 98966516703364)) (node (lf 95119098552483) (lf 122060287918278) (lf 3227943) (lf 95119098552483)) (node (lf 35737416605737) (lf 1843297) (lf 3277175) (lf 35737416605737)) (node (lf 103916399665309) (lf 7449976913) (lf 123158724870216) (lf 103916399665309))))) (node (node (node (node (lf 1327236) (lf 106115557138605) (lf 202317522141232) (lf 1736788)) (node (lf 18790744084) (lf 128106595147973) (lf 14093884496544902529118) (lf 18790744084)) (node (lf 99517145063557) (lf 1843417) (lf 3195179) (lf 99517145063557)) (node (lf 3288670225) (lf 1585320401457250336) (lf 3391869) (lf 3288670225))) (node (node (lf 2751537157) (lf 69823350956063) (lf 137454121795762) (lf 2751537157)) (node (lf 103914654638229) (lf 7315628109) (lf 17249067233) (lf 103914654638229)) (node (lf 6789194545579406164104) (lf 53332555817045) (lf 3473729) (lf 6789194545579406164104)) (node (lf 12148170915) (lf 13208400242012120989734) (lf 116558702215196) (lf 12148170915))) (node (node (lf 2214731785) (lf 35738356162593) (lf 8523833403) (lf 2214731785)) (node (lf 35736342732817) (lf 6510223377) (lf 3449251) (lf 35736342732817)) (node (lf 26941055082509) (lf 139103322218715) (lf 3178833) (lf 26941055082509)) (node (lf 1466535) (lf 15906726115) (lf 105564659515436) (lf 1466535))) (node (node (lf 3557007381) (lf 117111747322053) (lf 208915598884956) (lf 3557007381)) (node (lf 11476983971) (lf 121510330785989) (lf 3408153) (lf 11476983971)) (node (lf 11879702695) (lf 9298167940976408625308) (lf 3359083) (lf 11879702695)) (node (lf 138001528610971) (lf 8523735147) (lf 109963645616186) (lf 138001528610971)))) (node (node (node (lf 2483134469) (lf 139101174472877) (lf 974899) (lf 126458870415456)) (node (lf 1269787) (lf 7969930299079227113608) (lf 14093884494345342271550) (lf 1269787)) (node (lf 1324114368627269666) (lf 15101272265) (lf 3375413) (lf 1324114368627269666)) (node (lf 106114751783081) (lf 9445746397716005191888) (lf 3506557) (lf 106114751783081))) (node (node (lf 9740205152083120300036) (lf 12953575611) (lf 17248755897) (lf 9740205152083120300036)) (node (lf 6936696433977169445004) (lf 15906480325) (lf 141304224555201) (lf 6936696433977169445004)) (node (lf 32438747504683) (lf 68725718605853) (lf 3178821) (lf 32438747504683)) (node (lf 1482805) (lf 1044962122311188646) (lf 138548935098396) (lf 1482805))) (node (node (lf 10805715081) (lf 1441187619047604256) (lf 16980599019) (lf 10805715081)) (node (lf 6510092321) (lf 6107603027) (lf 3178761) (lf 6510092321)) (node (lf 130303739125925) (lf 123709890928845) (lf 3539285) (lf 130303739125925)) (node (lf 1515701) (lf 15772442795) (lf 1409068) (lf 1515701))) (node (node (lf 5704687637) (lf 112163609419908) (lf 141304224653501) (lf 5704687637)) (node (lf 1351717) (lf 972894631594852500) (lf 3522841) (lf 1351717)) (node (lf 16040452263) (lf 1576312652513886238) (lf 3375473) (lf 16040452263)) (node (lf 9224227824150619963546) (lf 69826438324327) (lf 116561118134336) (lf 9224227824150619963546)))) (node (node (node (lf 13221568645) (lf 139100905971869) (lf 679987) (lf 2064508)) (node (lf 14631256219) (lf 1925325) (lf 1153061709118554334) (lf 14631256219)) (node (lf 15503532199) (lf 14967087323) (lf 3506485) (lf 15503532199)) (node (lf 106114751733905) (lf 7181492323) (lf 3408255) (lf 106114751733905))) (node (node (lf 9887797121271134789636) (lf 17114341567) (lf 15571026104) (lf 9887797121271134789636)) (node (lf 6375596059) (lf 15906480269) (lf 3187075) (lf 6375596059)) (node (lf 96218878664867) (lf 68725987057741) (lf 3408201) (lf 96218878664867)) (node (lf 169328347742228) (lf 15638012073) (lf 109962437656616) (lf 169328347742228))) (node (node (lf 14027202705) (lf 141300197630113) (lf 17114816731) (lf 14027202705)) (node (lf 123708011454621) (lf 1794259) (lf 3244301) (lf 123708011454621)) (node (lf 8707709976289488486540) (lf 139103322218653) (lf 3342687) (lf 8707709976289488486540)) (node (lf 12953526453) (lf 68726792478765) (lf 105565196386356) (lf 12953526453))) (node (node (lf 117108525670533) (lf 21878325319) (lf 1153060609606779068) (lf 117108525670533)) (node (lf 29139809902597) (lf 1777875) (lf 3391773) (lf 29139809902597)) (node (lf 35737416622121) (lf 17114603743) (lf 3482023) (lf 35737416622121)) (node (lf 106115557187741) (lf 131407344877742) (lf 138551351017536) (lf 106115557187741)))) (node (node (node (lf 13221666949) (lf 35738356244527) (lf 2056371) (lf 13221666949)) (node (lf 88521223397525) (lf 6241787981) (lf 1148555359906676926) (lf 88521223397525)) (node (lf 26940786647049) (lf 14698569883) (lf 3350935) (lf 26940786647049)) (node (lf 3557187619) (lf 128658297348258) (lf 98966515908636) (lf 3557187619))) (node (node (lf 148437157003280) (lf 140200551866543) (lf 8389615707) (lf 148437157003280)) (node (lf 4362346527) (lf 6510223437) (lf 3285391) (lf 4362346527)) (node (lf 129205167038635) (lf 68725718491165) (lf 3195211) (lf 129205167038635)) (node (lf 846776247694688404) (lf 7315742763) (lf 126455112319016) (lf 846776247694688404))) (node (node (lf 3556941843) (lf 9445602264933327044768) (lf 9372081034554964132026) (lf 3556941843)) (node (lf 2885984291) (lf 1531274456545771540) (lf 3244303) (lf 2885984291)) (node (lf 4228243499) (lf 139103053652125) (lf 3490145) (lf 4228243499)) (node (lf 11585104751532957909034) (lf 139104127639725) (lf 1474612) (lf 11585104751532957909034))) (node (node (lf 116558702747780) (lf 1477224663142154308) (lf 69826975227999) (lf 116558702747780)) (node (lf 99517145063587) (lf 15101272277) (lf 3408169) (lf 99517145063587)) (node (lf 3288703017) (lf 53332690051153) (lf 3449251) (lf 3288703017)) (node (lf 139100906021045) (lf 7449747505) (lf 1638472) (lf 139100906021045))))) (node (node (node (node (lf 1089541) (lf 106115557138589) (lf 202317387923504) (lf 138552693194836)) (node (lf 18790645768) (lf 128107132035271) (lf 14093884496544902529086) (lf 18790645768)) (node (lf 99517413499013) (lf 1777865) (lf 3309867) (lf 99517413499013)) (node (lf 4362477585) (lf 1585320401323032608) (lf 3416479) (lf 4362477585))) (node (node (lf 2751602697) (lf 69823216705583) (lf 8523800679) (lf 2751602697)) (node (lf 121506840682645) (lf 14027432133) (lf 17249067201) (lf 121506840682645)) (node (lf 8560118009301034123428) (lf 68725987057755) (lf 3506497) (lf 8560118009301034123428)) (node (lf 1532083) (lf 131407277777095) (lf 123155772080156) (lf 1532083))) (node (node (lf 5435957257) (lf 1441187619047604256) (lf 8255266875) (lf 5435957257)) (node (lf 53330676293661) (lf 12396644407632368042000) (lf 3482023) (lf 53330676293661)) (node (lf 11068532859376786292772) (lf 139103053766869) (lf 3391829) (lf 11068532859376786292772)) (node (lf 104465954128038) (lf 15906726059) (lf 109962706092076) (lf 104465954128038))) (node (node (lf 5704491029) (lf 112713432342661) (lf 1711436586065690716) (lf 5704491029)) (node (lf 15235080355) (lf 121510599237781) (lf 3424537) (lf 15235080355)) (node (lf 12819243183) (lf 1826911) (lf 3391851) (lf 12819243183)) (node (lf 7010609527555859234970) (lf 8523735143) (lf 123157785346106) (lf 7010609527555859234970)))) (node (node (node (lf 2483200005) (lf 139101174472861) (lf 1007699) (lf 138553498501216)) (node (lf 10404368998033204142098) (lf 745549) (lf 141304358985919) (lf 10404368998033204142098)) (node (lf 11342766243) (lf 6376104027) (lf 3391797) (lf 11342766243)) (node (lf 106114751766697) (lf 9445746397716005191840) (lf 3539325) (lf 106114751766697))) (node (node (lf 92918464454789) (lf 106115691405487) (lf 17181769944) (lf 92918464454789)) (node (lf 8117414157133615939724) (lf 13758931085) (lf 17248821441) (lf 8117414157133615939724)) (node (lf 58826892337187) (lf 53332555767885) (lf 3227975) (lf 58826892337187)) (node (lf 169328347856932) (lf 1071984270166769830) (lf 139648446742556) (lf 169328347856932))) (node (node (lf 11879456905) (lf 1441187619047604256) (lf 16980599003) (lf 11879456905)) (node (lf 53330676293649) (lf 5704933395) (lf 3211529) (lf 53330676293649)) (node (lf 130303739125901) (lf 139103322218709) (lf 3277149) (lf 130303739125901)) (node (lf 12953526441) (lf 9224444023324234498218) (lf 126455380754476) (lf 12953526441))) (node (node (lf 29139004465157) (lf 116561924366468) (lf 141304224522429) (lf 29139004465157)) (node (lf 29139809902627) (lf 990909030104334484) (lf 3244315) (lf 29139809902627)) (node (lf 16040583343) (lf 1576329145188302878) (lf 3408241) (lf 16040583343)) (node (lf 9224218816401005428890) (lf 140203773485287) (lf 123158187999296) (lf 9224218816401005428890)))) (node (node (node (lf 10000375941) (lf 139100905906333) (lf 13651140118577370775602) (lf 2080894)) (node (lf 1286173) (lf 1925339) (lf 1153061709118554302) (lf 1286173)) (node (lf 15503515811) (lf 16846135515) (lf 3522869) (lf 15503515811)) (node (lf 864788446912512144) (lf 15772475619) (lf 3539327) (lf 864788446912512144))) (node (node (lf 95118293082253) (lf 140200686117039) (lf 2056315) (lf 95118293082253)) (node (lf 6375858207) (lf 8707854109071898083468) (lf 3195139) (lf 6375858207)) (node (lf 102816082665643) (lf 68725987057693) (lf 3424585) (lf 102816082665643)) (node (lf 846777897163571364) (lf 128108541313192) (lf 116559507521576) (lf 846777897163571364))) (node (node (lf 7674638256168252833928) (lf 7121298999747529801888) (lf 17114816699) (lf 7674638256168252833928)) (node (lf 123158188531868) (lf 1744981) (lf 3326221) (lf 123158188531868)) (node (lf 8707709974640019669132) (lf 139103053717709) (lf 3375457) (lf 8707709974640019669132)) (node (lf 12416622761) (lf 8389501005) (lf 109963242962996) (lf 12416622761))) (node (node (lf 117110136348821) (lf 15503794375) (lf 1139548160517701820) (lf 117110136348821)) (node (lf 29140078338053) (lf 1827033) (lf 3522845) (lf 29140078338053)) (node (lf 3288719401) (lf 17114587355) (lf 3359091) (lf 3288719401)) (node (lf 139101174472891) (lf 139654017663150) (lf 139650862661696) (lf 139101174472891)))) (node (node (node (lf 13221798021) (lf 35738356244511) (lf 1859795) (lf 13221798021)) (node (lf 121506840682651) (lf 7315529805) (lf 17249067261) (lf 121506840682651)) (node (lf 1333091880732508196) (lf 16846119067) (lf 3375425) (lf 1333091880732508196)) (node (lf 3557187603) (lf 1892455) (lf 102265050841116) (lf 3557187603))) (node (node (lf 1433745) (lf 17114325167) (lf 8389615675) (lf 1433745)) (node (lf 6509830175) (lf 5436448785) (lf 3293443) (lf 6509830175)) (node (lf 129205167022243) (lf 105180088500219139439820828) (lf 3244363) (lf 129205167022243)) (node (lf 846777897163456660) (lf 7449960491) (lf 138549740404776) (lf 846777897163456660))) (node (node (lf 5704425491) (lf 9445602263833815416992) (lf 2072701) (lf 5704425491)) (node (lf 11208532131) (lf 1531270608053633044) (lf 3260687) (lf 11208532131)) (node (lf 7449468971) (lf 8265136760400524181660) (lf 3514795) (lf 7449468971)) (node (lf 11585104751532957909018) (lf 139104127393965) (lf 126455917625396) (lf 11585104751532957909018))) (node (node (lf 116560313360516) (lf 1477224663142154248) (lf 69826975227967) (lf 116560313360516)) (node (lf 99517413499043) (lf 14564368585) (lf 3424553) (lf 99517413499043)) (node (lf 4362477613) (lf 1585320401457348688) (lf 3187075) (lf 4362477613)) (node (lf 103916399599773) (lf 202317522370640) (lf 126457259802696) (lf 103916399599773))))))
set_option maxRecDepth 524288 in
private def p2076605 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf441c982b9080d0a06066802b05821b4c14082d9070d1d2637785cb019a060c12746ef82f609222c9c0c30666164c3774747860e168a146c27705191d1637085fa8e8700ac13f474188ea1c6e23c844d089e0f7c14c46c58aa20db2356c21b06ce12622f5c5eb0bde0ccc06186d70b270b04273871a8ae3101c27f85708b0f138413a45818d8a022a2bfc2090afb07540dc457b88360baa2bcc17907a619ba2bac4c30aa913be09d84ef05310c8622d8320829f06ac002414d829e05340104573833a067c25d4569834e08ec22b81e880af00bc02b45678632116c0028565835607ba2afc41b05d9154e21182ee8a7b04f414c451d83fe1ab2260c51d098113ce28e84f289af147426b40018aa6000227dc57909f514be2bc852e8a73160429e44b78b0212da295c5810ad100f62bf803c8a0714ac281450b8a56142a29bc57d0a6d13662c384d889c7157c29c404b8aea012a26ec5750ae50f062c983c0885315ec21443c18aca0f0226cc5670781012e271804a807b136401e44bf89ba00f2000c4bf0001130626080008c97072c32546ad834e1ab2380c34d0e011aa60d386a88d03073c340468d834a1a3239fc71508c91cf61ba838e83db07b401e473b833e067407a84ba8d0701b431d44b7896e000228cc02f024913e62c985188967014434140f9800203e4259857f09f1105e2c984168e7304ec0f444ef88b207a225cc08f000212e42774317862e0c5424c47118e2206c2159c2b10566055239bc4650a9606d2358c6b108c91cd60d3873183fe1cc2399c1a70e63116409e81e88e5f06240c880408ad711641e1849689bf10e423241ed8ad6137a0f3c1ed083a079a396c233008119f607985ba832b065433e472b847e010216dc465081e0b6a1b2c2c1080d0d861b2829306c11ca6206840b0e3d1c9e07d813b02a11c9609d80ea8e4710e424444d18af21342390c18f04b11c7e0d885778aee0b722a1c33708c90a462a18290837b068c0fc81bc8e3b12c4219450f8116143c0d8471b8ab60e1a144c015051200c238cc22d038d1c5e19882dc8e2b103c16e471383661c4620a82dc8cff1ae4280c67f0a011ac635882dc8e1f12bc386c30508651c2e23187098cb6101a0c9c2570317064c0c5804089db030c1c344e78afa139a265c4cb09d91c1e18082ea89b7136c01e45358c4214d2382c095015d1c0e06686108e03106c1c982a705d11bfe1d8842e8dfb00ec0ab44c7898e14022a2c03d0a8a15fc26c46fb876a0c1c21a46f9822a071a373c21302021b9a37bc4ab08611bd60e481b68de7006c03e46f1860e10ca317c62f024513fe2be84fe8ddf019c36b462f8c5e13fa376c62f0a6d1bae16083868a7f14fc14846e98182092a373c1cb036d1906280857509d1151e32085468dcb08542d746e380da1b8606680848dbf0c1c21746dd8306094236dc0c301091b6606686d28daf030c36946d5860a10ba369c02b01151b4622586168d9f01b416f46cd87be11e2365c10f038d15062a784bd852212f42a046c980760562363c41b04ca0bfc17444eb8abe13aa362c62f09cd1b0e0cd863e84ff0b0413f46c18c6a092233ac411081a19d235fc1e903ce116c04946bd819a198c23146bb869e0c2417846b980da06d235bc1a7045a07aa28dc319012508ae01e822b09be15ac28d46b580a2010229dc20908e90dc61b882d505f505a60288169008112d625a853b0521123621c846286370c6c1bc448b891a102424546b3888a0772094c16d02d204a2358c5890a9315f42a446af88221192356c0410d5304dc35442e1859a0cac17046ab87ce0ffa29ec53d05211aa611c81e88d4f127c23a46a589421a8e1ba84988d4304ec0f7469f86b60b44175469d845e010234dc20308e91a661ad820f08e90e0e189831107051a5e19883868d2b19dc128468d81fe1a3227ac58709e91a4e12886918cee06d2347c2ad055611c2346c213036d1a2e22584708a6315ac2984689887e1192343c40f08c91a1611a84968d07059c0204681831a044c094467f898e144a27bc4cb09ed19f60c6804081fb03f40db467b84ee0eb2284c5870a1119e610481b88cbb0e1c32e85468cef188429045058b02141233ac647049119ce0e68432849b164412644c58a46131427380848ce306840db466f807a0a4426d85810a790d8e14b83628cdb0c04219466b86a20baa334c35b08e9199e22584728ccb0d3c17546638c6a0942330c5270abb157c2ae465f870216162c2865d8b0e156232dc6330add196620084850adb195c2b64647890e164632385908caf164c2c8465588a21092329c0c104a1194616884248c9f0d6c23b464d860210d2325c1a1022a071c1d683af072e05bc1fb464985a61092323c5930a3d145e26585168c8b0b4417d4643810e143e28786418b0e13922bbc4c90a2914ce19d8464882f15dc20b44cd807a00b426c857f0999138629984c3807a130c270463f81e606ba31ec0d10081152e2888588899313242a5463b833606c231bc0cd0c6d18e631a824a8c6f092c23286358a4218ce2c385848ac7164c2b1463181c60e72317c57d0a4512ee00084b9897612e2316c19b035d14a626585288c570d1c1ab82988c53161c2a34627869e11c2312c20908e5144626285108c4710fc23146218b0e143a0f1c1ff03c6055230fc0d30081187607e81050009) (q (ReplayFast.packedGroup 6 0x19fe33f862e9027161423448118a42104431081ae8dbb033436e40db81b6178a3d1c2050f45203e0c58258901b0b041c244d38ffa1eb201ec03d09a600ca405c2d10fc20bac1748379003a0a4c136444385f20eb2220c4410885202616882e88887110c3374807868e0baa36bc0650dad20161d98430900719841274801876a1b7a3ffc2c108091ff633b81b08e83113c1a384748b871d042e147fb8c520b723fcc06503691fde26580888feb033412747f3861213823f8c6770e951fbe254870c8f4f03043d382dc8fdb0c2421947eb86ce1f82274c1d50cd9120e066818300560b0404584e909ce1374291855b080a093c24183848fd3007400243e387c6127c24b47e78a46091a3f2c34f095211d232dc49f086518be0c1875488cf18bc128440388ce196c20147e3849619dc34145c58f2217123f0c3010c8904060eb81008fbf129438647c980221b3a39cc1ab0e7113860e884328747074c38641018202068c0fc81b687431f2427385230ca509ce1d183a10216138413947a78f4e15323eec2e905d61f6e00e826c8abf157c155857a8fb306a400246638cc611a21f8c3f1092d1f5e24687d58cb610023e9c1cd0e191f46273855a8f9f08440dc867101fe1eca1ffc4630cb60ffa3e6c4630a9606ba3e5c54b0d11151e2a3808689e706840e685410b9619c40dc80ff0f690ef60ee81df077a023c27982908f93019c06086d28e7b1294182873c8e1f074438747c78f6616aa3e0c1cd034206ea3c8c2110f21194e0c186528b0f1f042c282c101861a5a29bc3310f850eae13b83ab075a1db40b6829707ed09fe16084610b12162c2c6853709ba157413f840707fe0dfc0bb818507ce161a3c6c6710372006c3c647c583a208d4253825a8baf175c1d885de8c6f0cc431b47c3887e03340c1866308c91ef63dc87bc8f8310fc299430386ea0c0a3dfc17b0e911ef60ba866f017a0894125417582ea088c124452f8a7e14bc13947bb8056098a3dcc1810f6f032412845418b4e08442e5433f8a820cfa3dac5a70f6701cc00247b186720f5c230430386060e3a3d7c17f0b61151606484be858f151416347ad819a092a3d5c2210f53060c12443fd8ae614fa05fc0bf07f91e8e0d086f48afb009c064808a89f7025c03e410d818e092a06dc123024213ec06d810c864b0a843d142e3864a0e0214ec1a10af90a6e14e829b05c51e9e26580848f4b084c10a859a85bf1b84275852704950096012801102450a8616e82a105bd1e8e25e854f06811e8605e821f04951b160f686c48f3f111411383eb090d1e7609985ba8f3701cc08381be8f3301b43a8458786d6161a3cbc2210ecd04ce09986148f2b03343c9c24b0a46139c04447918f1e19c23adc30d0eb51e3e083878d81fe00123c5c0df003600123c4c00300fd1e1e26e85128f0b0f9c2138484891701fc05943fd870a0ff42454783859a0c9416e478180ce021232cc3e70cb115b62b68400826704cc302477f8cee06ba374c2210dd11df61f184968ef701940608762856b085423a4133856a04ca3bac1d10bd7062c12f42b5856a1dd42f5817d0b9917ae03685eb056a1dd416c81b50a26131c16c87550be217f40e886f08ef313f431081b48eef074421847758bd61dd2321c6430e951dd63a0820d0be11d4631d82210ea10b6607985cc856b17ac2f4818300da18ec289862109ba1484124821b04421b4423883d108020f8c24b82d905691dce182860a8ec71a5431d47518cee092a2f5c5eb0ec51c1628a870389d602122f5c49f095201b40c182b50bd1179607986928bc7088c11284be856b18ec31085210492094411087028267178c2ee8133039a1d4421982b5041208542d08067060a0c1c2f542b5839a068423c84750ce206e4226844f00360f8415a870500f904ce0c181330ba6073421987730a46139c27f828100560c1c2f24773839a10cc0c183050bce1d2606682508503068409180ed0376016c043413382660a042ee42d9860a0b62140c183039a08542198305060e1d14128852309ce0a043a44771873e0eda3a4c5fb0b4e019c3694281850217f23a2c0cd0182169a099c18308f211d41e8841d0da2088409987410b821bbc3af85250bbe137434685d70ede101c2ed82b9060a0e4a099c1cd0ce210cc0dc80ed060a0c1c02d801b0266148c27384ff024600ac3a24133849e1d2406681328edf060c0668281049d178e2f485e30ec51db61bc82fa8ed7019c19982dc8ec712ac2f846e5839a10d22f1c18309521d8c2f181cd03421b94076860b0376033402d82510ed3148c27386e08dcb178c0d081cd0306127c25486e5043608840e386110212033408f84c70a4a0942372c5e3034207340c1849f0952092428f85230cae139c3b487670c221b8402d80670dca06e23b4c60d0dc2016c03381b9042a16aa3b3c4450eb1178e0c1849f0bc61d7c2ef4763830612a430580cd04a20a043b185fc8503149c2ae85230a6e139c140476583860eb23b1c75d039a1772338c1cd0ce11d861f184008ebf111411082c3849216443ac427d85860aec3ab426184c209c413e475d860e1d6e1d884348eb3109c1f384868eaf0da41b5866e8eab00ac091475382fa048a3a8c2130e811d3e1ef874d87ba0a623a5c06d03611a361d886de8a0f069407f81b68267176c346800480030004283813285b3) (ReplayFast.packedGroup 6 0x1ce420c81ab01da055c07582b100a2122a03fc173000601fc11780b9016508be2f885dd0d2605c6036860481bf07fc09d851d029e065c10d8739086e0a542b483f302ce1c9c027855f02a20acc06f80ff0b7605c43c480b30172187c09d815101fe03b40aa83d1045e17b42ea83f90bdd08be09d815507a2060c331860b066218120cbc1ff0a3a04ec3938569029e0a5402783f302ce16ec25985f082cf08b409d81ff0a3a062c0a880ff01be053c159855f000605c431e848a829f07fc001814f0276147414c84ef073611640cb8155079e059c02a826e832f07fc28e87270b7608bc1e881ff0006053c277821b009e04ec2fb8055032e17ca2fbc003029e07fc11684ee845f07fc28e8727045e16ea259c8770c2508be0ff813b0006053c02a804f04860f44277821b0c26065e2b485f681d705440758165032d04460158121010f1904043405582220e6408b8054822304ec0d58399022e03ac07f85dd027606ac1cc811701d6157c076822f022216ec30285f10cfe17f2248c4390c8e1ea2117c55f0a3a04ec001814f03fe062c0a880ff045e08b4277807f056602ca117c1ff0276062c28e815101fe157c02780d50c7a08bc39c84370c160544076815507a2177430283f980da0cc4230858f0b12145c2a48712851b07440c6404f8006053c027874f0c29013e027861484df15a41fc4055876219ea027c13b0a3a07fc0aa818b0be207fc09d851d02aa11440ab81ab03d212cc2af800301fe122c0ff813b0a3a05540c5845102ae03ec0d581e902ce065c02a804f0436038c2af8003029e0d541ae826f05320f3c239849107f20a342fe86050c161dbc2dd428d860e0a32088c1110e491c9e39787268bef21e443b85f690f310e42b681830be121de3d4851f0cae185c21c87588dfb060c2d94565830616e22afc2d10602157a28ec003029e00ec01b829908b214722afc003029e06ac2af887505320e6c22c84248abf157c09d8003029e07fc42b86fd05d20d64050856505311bf609d81ff0356000c13682ad05560abc37e815501c612cc05781e50849157e09d8003029e07fc39c84ef0abe0d6401d805b00ee0ba415686fd02aa03b407d818b0be216ec43b84fd0c5e17f243bc621036a177243ac26506b20ba2134c26900ea0bb2439c06501821a4a438c1d7100921be24f844b10db11cc158847490d717dc25285ee8d43188431986af03610d8e14a836280df01bc2b9414f83fe024422d814f0d410b7603682dc82ef06140bb875687f70fec1f5838706fe032c3ab413f827e15920acc03902b1159622c85648637116c04881ea83e3069c16887e10eda0c6c22d8649062a07c4074886090d3144429186dc90cf0cd423447f3895e1fca432c0f501de12ea431c1a103711c960d5839901f61c92190c09106411e9e03387a690330ecc40c42fd85a20bf2411c187104520ae105882a8cb3109c32c4861883e1fa240dc003103513be0d584ee9033074c40c4013839e004a130c19104c1202e0e98848805f074c01740e581ca04623d3c33b0f4d1c1628081ae8d030f74239452f8e0a1a0a28cc1d30df50636116818c84c3040c28c418d834e071a0a9c3690a5d049e22f879d045a07dc12d4113895619b2018c27b06020b44018826105d100c6180880a80271a04089818d0062004c09341418282054a018c03f00621a0211cc1a7022608e40e347e985d21fa41754721841a1c8242fc29504d9206640c843490bb1ecc2d4485b88ae08ec24b484f83f6213a0b7c44b093212540b783f5052a0a5c1e1847108e608541af485986461cf216dc6290c660b6a427c84f08c5215e17682eb055609b2409c2c110251a5e06686970d0e1562409c0c3066e204c1c34855822608fc0e3485387921092365c1a90d950f2e1e581f090a30f642464665818e0ccc332484f887e17a207ec1a501f921360fd81b8909717c40bf85cc8ff7127c21846658ff60e0217ec2fd0cc9150e1b984550931108604981ee872f201408a8396825310e42a1402f876610d440c8805005e04a408a83f788860e5e2108397038e12441fb4819822a0be440c402f876610d417c8115076620641d684210732071c002816f005e0102424c3b3086920de16882fd069e1f7236dc0650db50e16196883682b7056c1c38381009202dc25f42fb86ea0bea030c061036105a611a825b02d20962022c047008a0e12383c2d10e0d211e21d83d508c5211625283a290870ecc1da82788aa315441b746878c6618a419886870e2d15e60c383d70af120c60d8883108c920ce0ea88329083033441fc331070120f603b866a80bf017c03584b690770cac337483980b6020a2b6c75907ce15b241bc43d08c920d62328463054a0c9c29f4833894e10ca384c17d0e1120c602d832305d520be0da81af00d215ca416c4db097e12dc2b9805d036120ae068872d101d20a619885768e131c24234457780da15dc2c785890a2e1524388457780da1abc232874b081e15da413c23505ee1262412c223044a19ba40fc3b5103d20861e98820904705e42bc866f104310ec231481f861610d240ec3eb07ca19ba32fc65f08c916162c284648d570b04355481b820600e40ac8151078e050240cc3b3075d205e23287030b19117614982950732117421247fb8ff6156240ac1b10e7606d23dec48d08ca1ec41e9832b0f79))) (q (ReplayFast.packedGroup 6 0xc66190886a84d70b2430b4157815a055c25385f082af02b4252860b02ae09ac17ec8290c0909ae05684a50c1609ac18c842b019a009440f837104f2055c17e85fc86e30c044054321895e129c30842fd8fc20b441b382fd0ab2203218cc0250c990b26252860a82af02b424f8614804b074c2dd81d10be20b240ab840b081a01b438f832b0e961454275857d09920a8428885890a46144c263818304a2092441080bd0049055e206815705930b24302427f82fe1d220b0c40d0e96145427586e2804b102c367866f004a12d40b0852d0f7604820abc74b0a2a13ac036827f059202b4205871f0646055c18c81f10c1d0c6628885230a2613740c183190d15055e0ab873c86330f441bf4303830617f401585f30816103416a861502e21814225850f0e3e030419185a9042e11d2164c2c9060500c61a78030860707442f842dd85ba1452164c1d306020b2413f80ad085e0c641db82d105fa14842dd81830baa16a412887490172182c1a88302863309fc21782c9015a0b4417e8521023a060c2ea85a904a21d2405c83190c150bf6204840d0c4218cc41842dd89d60222164c1d3059209fc056840d064206c40d7806505ba183c2d6835105f90b7616a82dd0b510c86164827f015a144c28884dd0a461854225832101820dc41e8837f030605fc2d882dd0b310dfe22582490802086c1f1437188e2189c1ad87448643112c128824b0aca060c0bf821b0c4e16c42a1874e86330d4439e42c984fe02b420682c9036206bc03281d30b520b5430a82dd8896085c33442d58cfa0b642d842c9819a1444291825103060a2e0e985ba84ff074c135422f86461c1a0f8c1f10b7e20a42db41f18812103406681f103061af43a4856907a614843108633045e06c20f8c607030607c2135c0ad094e17c42dd80ad094a182c056849f0c2a21a4204840d036206bc034805d01de12ec0c186bd0e920f4c2908633106908e610b835b08ee007417483df04d902b60098616812b02b405983190129036e03a826b05e10076174801d05d500c617482eb0d1e1f6a009c4270c26036c18280310766074c11c80db08f620141838819022a12c400983f6806308e406d8031081610242dc85bf060216dc03683310d6108e606d827f03a60ecc18086f70c0a08e42f485f100da103411084d30c1508e608a81d310320ecc11c8397088509fe01885ba84df05fc0f8c6950e9506ce38185150361036e21380db0c2505de10082b281b700c406d811d876616ea06dc031096616ea05fc4ef04ee1d92018c4270c2604740f880db0be209bc23d87f303a2193430581b3058217a405f83d707a600c419186890b16163426e855d06fe0fec0bb403188f600c429a854c84df07443ae85fc814b0d3c05282e883e30474145830109c212ac30a41b386020a3411683a903e106161688301075502fe160802b081209fc1ff848d0e160cd4193847d08fe0f941f585830b1a061433786570aba02fa08ec4270c26181408e828b024f1c3c305411d80da0a2c08d840d04de06cc16c81d10eba17f42c985a9023a18542558547064620ac093426f80da0a2c205851509d6132438b82dd06460b24036811b0c2a12ac2fe86d3017209ba164c3b1060e074421a428b81b617c2133c2d50641070e03683310e510476198854681d7109c30940db823a182c13380db0a2215341a885f681b7070c01580eb084e148c2c481750f72137c191854d0a26131c0c180db0f51099e0e1802b081a05c432186048387109c309811d0c1603ac20681c30baa168c13385f906a21c1c02d80750362001428885230b121eac24685e907b2157c2e3426781d61024206874b0a22148c2c487bc83870ec4182843503860c1413b837107620ebc1d683c90732001414c826705920a2a075c0eb0c290bf602d806d0a3903ae2f784270c26047430584a90d1a13042fe85d50b520bf416c82170e3603aa17ec40d0366140431740a585fa20dc00e82ad0d1e1c0403d80a508f117be2f7861f0c29151e01585468c3f0d542fbc5d50b5117ce2068705024517be191811d0816103430785d50b4e0d6c301806d0e3d175620680650ffa194a2a3c40b00da151c16e455b8e0e01d4002454d881a153208ec0cd081a04740c182510a4218842a6c1b10983016c3838170823b17cc066840b0646130403682dd0a9a152429484cb0ab6022c1c0811d0ba913062f980ef01ea060c06683230bde17dc20682510362149c02e855d070e0e0426082bd06d218543028291077218aa2fbc4090cbe119424086388be703340c185688bdf1454288855d0a460e042eac481049d15a6206877f04a10eae27783aa8a3b1c1c30343db87b61002277c399083e09dc17f86450eda0c5443044b383a610d2245c4a90865033e067818704a110660bf83d90fad0fe61eb886687e70f5c23443cf87b2118a037c06f03690ace2288476849b0884126876684df0744093417782ee1ffa117c83500ba21920cbc73b0d71059e07981b482b307f40dc4103820605620abc0b90109053e110824a81d712a41aa847481bf0cc4331407f83ae03f202ac055009f07fc02780ff0ce1013e02781ff027615a428e814f052a0fcc0b380df032e086c39c84370abe03ac03f83230bba11942c7851702e206d2075c13b03fe000c28e85690e4e053c06f855f052a0fcc0b381970436) (q (ReplayFast.packedGroup 6 0xcbe27e856f0eaa048c2028027058d04660c183e70fae10e40ab8223044a060c08c85dc864b16c41088145036e06fc0d287b2809f16ec0278612858718cc4108310857703041fe404f83061d7c2f4861507ce10e413e84190576013a08cc2df01ea03bc197404f87ce106421c827d0306069c23d85dd0b52173443b81ff009e086c11182250fae071c39a83c905be0f4408c845b01da05943648298857716a42e681fb009e21741be427d8ca618d4299415783060b0a0a5c32b08c9051630e878f0b610026004860a825f0cec033881681370924290863307b2213a02fc6ef0a4218cc1e74049839a19c41be878b038d0026004824305ae1032004c00901da01243e0805b0ed21eb2024c009009208842f481cd034603b40dd81b700b607f40fc81fb0ba21d142d683330dc2139427384f50a46026c0a282508093090c16b812b0bba073400480ed087218dc11085e9034606ec02d846e807b1e6c002400984860b5c01e861504860b5c1928331087204ac01e85dd019a0734260838700120124269400990820cc40668387044a088c21c815708ca163c29484cb0a161d240bd85e309b61344370808900ce01ac02f802d057609f400483d5025e052a0abc0cd044217a4198815709de16c437d86eb0b8d055e0668331087211ec121851d0a62171c01581568a630c1c38e451d844217a4277c1a303f21e32269c4650c6a1d22260c33108721612237c68709a50c9621c863685c7086c11085e9021b068422881fd05c503f61be86f30ce100f601e860a809706840e580fd0f6a06e2023c3250e2900f6206803d042a07f406b85e900960ccc0338221008d012e06681fd0bd20884125852309ce1e9410a804b005e13042d5404b839a07f410a845f0b321e74044846f00561d1c2194047819a011a01ec40d09de00f2023c10d008e012a01ec0cd007a092a025c5270aba033402544ef843608842f481a308a20b8e0f4837d0ce2006c0708004810b093c01ec52309ce00f404240478a46149c273855d008e022a025c38705c6147c29086570c521c5414d804a807b016c1be4009801200f226cc47508a2170a26ac1a10dcd1336266808a8827198412542678696099a206c12b0bb90df60d081cd037104ae09585f08303114434d404b890e13bc24440358872033441781b509aa178c03487b90302009c28f85210a4a1af432b863309be20d419a8847077600d4242837d009504ae095860487fb0cec20641758872143428886570a461624243824b02ea1ee424684df017a136c15283bb065614e2095c12b0c150d0616f80ef01ea0cbc246858f0a52145c3dc882c865f01b41eb83d3062214843dc882d0cde1444195858909bd0c4631086a103620cac1fe42df887201b435c86930a2203242c484df0f62208441d412b82560b364148614825704ac30242a182f603cc3488246811f0b34167808e83330a8418883408257182c06687990bd204ac100820300da134c03683e3066614742cd412b85be086c06687990bd201b4269845100da188431483e30e961ae43c18323065e06642088413082a11dc0f486cf07a204ac008857309b214fa28ec76904fd13661f284d885bf033403682de8a031da43fa44ef86d62072275c3e30ab1138e1ae84cf87be11da259c3b5096512de25b84cf0059134e27286e0898305fc3af44bf85a6201a251c4b10cd90de625182d10df61f841bc8293068e1f72251c8430869120637d85a288fb05fc40186ea835f15cc07881ae81b7157c0ff842308360b4c00281e901b614f2221c2ad07c110ae0d586548853041c0024047808e0e1a206c63909bd006600c826c82b3068c0ac43ff88721ec440e43fb80aa001200fc857003e0bb21fbc615018a16a21d7c1830ebd0316094858f00df14a428b806e817703cc34886ee80df02ec030c06f033e018205dc1750176092c062825086d30cdc35042e386d20b8a0a7c3af029d03ee07d872f02490bf622882fc87d716440a743e38c4218a438843c9834e07a40e380e582d603921dbc17b04a107c610b81f0818b06042f140bb8176031425f406f90ca01bc0d743af8cee18b21d6c17b0bc90eae0dd810510ad0e5e0e6871c8723033420483310c6e120432f437f80ee1a7a1b8c07900090c0e038866485ff0e44143c28704f10bf6100847285f71d342e5427587660c14259423985a208e20e1c44b094212520b4c4a3089605a20d9c065036505b616882ff10e9036e1ac80da82c3115c0d3842482af11943fb858e804b0c1417d4013802600940ab80ad8e1a182a009c0ad04ea05840128157086619b400981c3046a209c20e8453038e0bdc24d816d07e9070e2fa81c30bd9004e009861b03861822056c02502ae10cc00986d1015a209c0b085f080a308d43e2825900a205a420e81c702ca01020b4c1690d0909d6012815708620dc417e839f07561454271811d00261d0c13a853108510bf6012815708620ec42fe41f18da219a20b0c02502ae10cc3b9837103e20bf40b0860683e307c4012815708620ed41b883970606112c1bf83ab881a1d2c30243a988ea0f741a58298872f05842fc437f819a1454288855d0a462034356824a83e307c4012815708620edc01281570de10c0e0128157002619b40b0860883e300940ab843107620ecc056837103e2117c18181610b6d0dc601281570cd9) (ReplayFast.packedGroup 6 0x18607d80eb06020b4423d806f00c216a413a866b00b602ec2e681b900aa0b3c2f4406f86020b4421c81ad043608842f4810f05b204042d4806f02b1043e11185fd0056060c08741238a421eb2087c4670246061c27e8621105d040606d829e81f71854075847b0486177418082d102ea16ec0eb84a30c9a19b442488430c261f841c488090fd20a94365810f01f60404120803f051105d6075847b0bfa00ac1688301048605d441e85a90182194c0c1852308ce139c07688390f810a9603985cc853f015413a429b83061d0c37687f484eb0d443f4426d818216620dcc2d106a2202400e800504da1f6402a845c82eb0c041cb41598b1e119419187070223007403d40bf802602fa086c5d90bc2176c1c8800881eb00bc2ec40eb805e181205fc0090c09018621c801300de163c2cb848d08ca0e1424382a5077614fc03085110a461ea2043c34f095212fc35d857b0d1e1d343134085876202fa03fc2a5077901ce1f38418805f00bc0394047879a03a41ce402f810a011c23d8009039a102c21382e30fde00bc04b821506fa01fc2dd83b310160be4325407f8b7a01fc3e3402f839a1d14043875d005e16d42dc859905821dac199865c810f1d140e685bd0c1a16ac26a86fb0666173c23e85fe810b060c0238009039a102c21380eb0bd2088430987ef0eba021c2fd80cd0fea1484314876b0b4608540424087808e002421380eb0bd2088404340eb839a060c08d81fd02b2016c07587ef0eba043410d818301ea14042fd40f58ede182a075c45107921fbc10d85010c1901ce00480130bb9011e00480130bba11ec121804701d606e42dd4047801207340d0840901d601cc2f4822104ea1d7404385a30c021f3c02385c6810f0734015817480e703ac0e6875d022203d40fd867106fa03b403980870c02001402380550b8d021e02d802b010e18ba07ac0090812044413a85ad008e03d213ac27d0c29044607581cd0342086c0e38117022207ec3d9837c8223002420480eb039a1d740d0821b038e0424088847f0b5a106407ac0f50b3504460c1827d00ce044430040eb81d600220dcc275096221c20cfc2030402166a028c1d100a106261808378809306840244089842e138a00cc2af0031018e031819f0361020e04983ca809f0624020404782fe1b04428402d881e011a013c06b005a0222005c4a907450026005800909520e8c013400b809e002c2f48445044218542ee819b0f321a0c05e80c90a1a144427c86570b12077c243872306260ffa005c04f004e00240ed86150bba002c14d806d08720f9c3ac85970b2a14a431986a10492020c125400b86f6002c14d404f804e002402785e90c2a06e414dc2750c2506e611082bb04861d7c07a884a836b0c34259404f83ae090c08081a30c2a173442588510b1e14a412482510436030436585a910ba2132013c0270012013c14f85b30372144429184a908be0b5c0ce85e90f321ba405c82bf0b3106760da819d051f16642d882d502fe21ca0dcc4a90d061ae42f482d5033b114410082fd051e0f740ce8474804f002402781b909520a6c18686ff0c26117c01342c790e616a20dcc04f00120a6c0dc85e9001212a4186827b06220b1a167c3af0c2506e62548451036a0b3c23a847310da0d1417081b90e9a0b7a195c30d0623073424542c7875e0b1a16fc3e1078e0b7a170c14307c20f1c2ee82df83461082167c1fd0bb90b1e2eb842e853717f4004804f03020a6a15fc3550f390606254845f05ae19fc1d080f305aa16a41aa8181042e13643ce80b90f310a7e0048225009d0a6e027828100110a3e1a986cc850312a43e985dc844b12a43e94175830605d20dcc5c103b6114417e84d910da0f740ce41b586aa06020cec3450531065e08381bc825f03040974187817a1512027c04f0c2905d60ba8523049105d627384ff0501013e02785ba82431a0c2f4404f887205d402740818b1e16242c585030a9213740908081080d04662d485cd00aa217421481bc809f013c08c413187f6171a08cc43904fa060c12485210c6621442ee85cd01eb1e442d4404f809e08842f4843904fa069c10d85dd0b5207340fd81c70372045c3d9408181020a6c163404f809e04642df8619039a1784013c3e70306009c12486750fe1009e03683e70306088c11280270bc604c428984dd0802101414f844101e904c60cb874a804f03243dc80270b0103d6004837b03060f9c0368223044a04c407780f501e6178c26d852b10ca15cc41682cf0a1a144c20b84dd072a0f6a098c1b50c420cba08cc04f00120dec21c81190b7a0f9c0e685b300da002c3ac85970b2a14a428b86330d420924125868301071ec41958179017a04c2005c4390446089400581870bc6130c2aa80830af212342c1865706da1e12098c579030e136c282817f104614e42c1858f072a0f0428b8131033a1d2a041c06d06560b8439b400b844a088c03683e70872002c147833907ae1a842018595057e1b143c2400b844a088c16f806d0622032412885210a460b0c273800b01050c46112822305be0f9c21c85e305c220941e987d685c301b419584650b1e162428b85490e960b84008c0110ae5046621c804f039a04642ef817580da0d040ba84910f521ae41f2852101ea18cc3d883108683060c11182250681046602781cd02310b1e013802b058d)))) (q (q (ReplayFast.packedGroup 6 0xd200bc0810436005c20d843708ae17a434185110b12119419184a506ea0c1436a802509360e341d3828681af144402bc58900e6148c2c48056818b16244114081800e177200bc21b010d0036003821b018a069c0bf86fd0b8204040e986f90d521ccc1fa4007809200342f4821f043a001c21b841d0436020405281cd038e042400b85ba814b07343ef4081843621140e586cb014a1f040628080814b046c3058145019a05fc1ec80de8103016c23787b480af208403d866f10461eda003c007009300bc30b4007801a17a410f821d0436021c00381a1039a071c084843f002f005c0a1853704fa15040244017887e14dc0c185cb07b2118c2c7852901020942003c5e9010e02940a181cd03420b5c12181450ce21f04108805b00fa1d1406b8007002e000c2dc85990d0e1a5c2c384e5058a1332001c0030df62154020819100ae0b2c15482950281029604385e9087e117c16b8243014a086407e40a5839a02942dc8325019a0cc432f817f07b211941b3858b093a13743b040a5839a1b2c00287b3020a1f02019c49905ee19ca006c0e90182086c00680a5009100360748245019202f4060802f03b608ac0ae816307b21f54039884700f60a4426b800d0a1215bc200400d8292051c006803281d3031407480eb04a2148431983d901be118c21b802f043601240fd85af010e169a075c17f01d30464062c12f081e1e9a05fc6870ab220fa043c4a50d450216319807308ca11a416d843b054612f203dc33907e501ce21e814a8023004435c403580aa040c002401d835e12ea005c067098a092a004c01d0a3203ac00e8009061600d4005847b010a02fc2dc85bd019a021c168801d00e601ec2f483eb0ecd0216042875c817f00d400e800901d60b44185800b00e602fc305807b0bd2060c3fa851f0cae1e5c309407b85a2069c32a807b06b605b415987e9078a01541f0407b834e1144062839d000603a403d84bf084103160d38297079a108205fc00b001203ac00e8087861619cc33881a106fa01e400282d101c61094226844f08d61b1c14c4073843608842f48451034e195402381e8806b0024005801d01d60c341a787e508361134227803185d2099414c40098c2a007423d8243006200d40048531010a00d4018800900e616ec21c80870c161eb428f85210cae188431985dd0c2601bc009883507da121a043c2d1003a0c1c134816d0016086c11085e9034e0c6c14c8459084a0e6c00240738b7600c401a860b07ee1772004c24301ea0024009810c806b00c400e830708f6090c1cb4031803a01cc16b8035060e17742dd8013006101ce0878035803a0c1c0a7801d060e03ac168883d006a16ec21c81570c2500d60d081cd0016086c11081c70bd2039435f403186f603142c78597091a208426f885107ae173407d833f0b520c3c01a87228017007418384b3003a01cc018824300160c1c01780f5010e11ec05f85e9044211143d6851f0cae1e5c095801309120d9c32282770c2504ae13d85df0bae061205fc2010406177405f828e806301cc0fe85e9001608543a28213003a0c1c37283b1059e16c401885bc817f08041018174810f002c305407f8cee0eda039c01d00e60ed423d800b048612c436f407380fe002c00e80eb061611ec12184b10ce61772005c159001602fc00e830d02b212a437f8073030217a40958217059e09b4043412b8256184a0c0c201040606740bac2d503060b1a05fc0bf00e5056600e81b500e601fe30a81590bd216ec03f87aa82b316ec062858f091a21441eb85cd01f607fc2d440fb9042194c1c2852101f614fa062c529018a1ea2039c5dd003a0cac039412b875e1ebc3af40738bba01cc09585e9003a0c340ac85cd042216a20acc01d0dd2147c32b87970c26053e1d886e4825707e42e680738c2a00740e680730eb6184a080c0a50b3a07fc2e040a583f607e42cd403182fe093200ec01d08f600c4075800b02e900c62dd8031003a029408080eb0bfa0c04095869f00b6120c305410181d617f4180837f0e8a0402095c7450306093c293855d02560a6c40682710fd504ae0dc85da814b00742548305044a04ac16880a4825718140958181050104ae01785f881eb04ac2ec408786121d440a7805b010e0b52018c01d044217a4228847b02b20b8c07a830105a200c40bac1d3031103d612180f5001604aa0acc5fd05c6086c087830102ea17740ac81ea82eb0b44228835b047205d20f5c45106020b4401881b908a20c0416885b1034e080439c865503d6146c43041b9830606e2018c4a9006106e63a282510a4616a4273860b00ca1b620acc30105a211440a1815906b605d610187e908ee2024215839b0885056633e817f058d043e05f80f4820300ac3c940fb8c4201ba03fc07f018201943a8407f8336088400984390a3e148427c86570c4218cc0ef87230c76123434480b50626017403f40c58a52145c3dc85e300df20bc432805d1029007600e861480c301d405940358436088408085e8803b03ec00981ad01d611ec121843906020b4401a85bb03a6202c251866d0c2609e43f083e706ce0e2420c84850e0e00742e6859700b601ec002851700aa18ec2f4403581f603ac2fe80130056018430583f7018a1e5410d82210bd2069c037803505b21cd402a81ff0ab602ee18d8359053101be066802b05b9) (q (ReplayFast.packedGroup 6 0x6a4212406b80f206fa033c33309d9018e0ca825e80c300e4030403f866e00fa02cc44b0d4d003e014800f0d66077c24383bf01ba0164000405788a6214c24b404f88a60fc2025c3e902160e92022c0f3023d00fe1ec8468806b019c19d8035018613943c040358c5218cc39f40338452077c05a8488805b002400386088053089c0ee815f090d0096149829707c1007e228847480330c044044015834207240e34011802200d400180070b6e005410985b3040217a40cd847b093e07c42cc80c10365005624f844b10de11cc23a83dd068e0a62008c003006a127c00881d30cd9004624f844b08f6001c00a85a50182006400885e9003e176403283050c06200431d87630bf214440bc80290a461e8200fc49f0896084c438886f08e611d41ee8299068a0092008c44b093e080417e886f08ea0f7400882988033074c32d4015842e02241d484728007000c2dd400d834e01540ff873501761fa2001c03f009600cc30a81d30cda193442187e109261b2c1b3830105a217a401680350286090c21f80030e8a003432f83230fd100363a280450b4d000e0e9866d0c9a210c3f084930d960c04168881f005a1fa4191804900b6007c17688570032005400680ab00060714130804f0249012e019803503a608ec36581a70df200b418082d102c221841ce873506c501160228065009500fe01981d3103e0c04168866d0c9a210c3f084930d96018c2ee400d8072211401f800c8053066c066863b0a1e14542ae86eb065200a201fc03f0322206a025c63b043e01243b18511067a0cb40624045833610fc125851f0a4213e431081dd03be18ec31680dd00b201a407c4035806a015c24f84a5008a16642d885bf009616e2022c03500ae129424f847b008a173402fc05f04d5018e0d083710755017e0258614808b01142d3405780660a2c336404b866e002a024c6890a9618ea005c3d9001609fa022c0070b4a16b42cd801d07b205fc13f859d0a4a075c26e881f06ca168a01ac0350b76127c00381d3008a19b42e440458ff60ed424f844b000e18141ad802d08e20f440bf860b04fe149426e8044806b17342dd803507b2185201ac03303a6207c01a827f0a4a13740bf8045880e0b042fe40358066074c016860a8067001c302402f8a7e10f441a401d87b205fc13f86bd0a42104421e86210c6606c4034884708c611a420883350a7e06c402e801c805b12943f64025862a05ba008c23b062d001e0038048801718d4234400780220304003800a802f0bcc21240118022127c00b806d005e0044368800705ae009401685a70e8a1eb402585210a46149c11d862109ce157424c803500c61ae40458367033e03dc0788045101a0a8425b402d804a005c01780110da2117c00380330bd21a0c28885230f5a00b42e58217011211cc23a834b05f500b600386830a22148c3d685150992143427c806d02fe091c05e80c9005900ce101823b01010096008803300ae0d4c1a28299002e00bc00886d1000e1a941ba87ef0476070c0e9859f07de166434180250306144405c87e680af00bc36886a506ea0c1439e872b00a60e32019c02f00221b44019402d833600b40ee81df025a07b4278854f011e066438f403386aa1a94019873c805b111c224802c8097001c3f185e8802f17742d48011093e068410a802f0da20ad4239886d06960a6403983c5092a109417986728023185400b804b00be01b400885210c4218a431986b90e9601ec20a87c905850046003824b049202f40bc8057030e14442a4874b082a0044367405f800e176c06683310c6e092c21d843d0a42149c319868705b61574234806b05460e1c25a852d0582098a025c0170bba012c2ee8007049602e442c85768097148431086830bd2115c11d8086804b129418286d506ea0bfc252870d004a106c0e080868067034c39540178c2a06b40038017006602942d38745066218dc125843f0a42060c2f486870cc6016c1ec810106f900ce00380a5006617a421f863700be13ca019c1a108ae08ec0fd81e90ce20df407087b2802f005c2cc81d7000e120405285a70e8a0cc420986ea802f001c00b81fb0bd210fc31b80a50a8205fc04d4017800e0df4052805b002e1a1c09140278c72118a00bc04b0b71001e01786170436001c00b80cd005e009a00bc033002e02542f44017805e086c019806d000e1b4400b849f010212641b38085016e067c19983e30ab20e0205bc085000e086c01786d1093e0204101801709320d9c019826f082a0c0c2d44085805e086c00380278da21a943054017893e1a943a280270406005a014c80d0052021204ac06d0a5d00d601a8474810b15d41b74081892e11d418b807390da11cc1e182988067001c2ee821b006500d6352886d062e0d7a019c02f0da2127c0194007800e1852013c37704cd005e43784730ad60a62006c0d90129001e0178617002e003422b8007105201b42f3863b043a087c06b4007800e003422b8437002e176c2e980cd0662009a006c00d002e20a4305400d800e005c2ed8331019a003421f80278a6e11942c7858d0a52132c2ae8749019e056c37584d1004e1b82006c5e9000e005c2ed8331019a086c017803506ce02dc24e800d04a21484319808500e6154201ac331019a210405f85610ab2019c29486330b3a1d2413f846902e61bf42e0810107a2) (ReplayFast.packedGroup 6 0x51205cc0070c0a060c289851109ba148c36e87a90ca6094410d85a9017203f406e82e90572106c3be84048113002430b8011000e18140c1805b10e61a4c2d480b9019a03f408e4085800e18142258089068e002430b8011021602140bb85a901a617a2085c0090c2e0044044834705a606b41218059030211b42d486530a46139c05286d70bfa0c2c08884be814b03d40b44089814a02242f485a90012185c00880d383061dea052c173014a0a6400480e70c2d02961ab819c8113021404480a4802b07240698014820f054c2d44101823e0502073c23b030d01b6032806d02c216a202cc05901cd02ce05985a881ff0d2c2d440fb869216a2072c05b00ca02ee05d8162809f08fc02740dd81ea045a06dc10f02161154096407f80fe18fa03bc0770b51014605b808700a203ec23a404b82fa10e41ec816d0cb20f9c21385830b16158c26e804b080903560b785a8818f00e401040bb81fa16a2037c19b087e02ea017c1830e921484310863300de20841fc802e817b05f41ec836480f70b0403d40ab818e0eb203ec0d50b510146080819c805b139436d401980ca0da2001c0ab03aa006437880ab0032000c0a485e88007000c00c86050bfa041405e80ab03aa04dc0ca885d0666016c061802d0dd6158426585570cae10c42c3861500a21b4c06440518ee21d9c10d8190805b185c055813700a100660e680bd0006041406d802d01ba051c0d085c5003201f40db40dd826e06540d1819281b7129c055407d820e01f205ec0ab03aa04dc43140ab800600d60cf8604803304340a885f5006a1682001c01900060c0441985f080f31bac3e886d2807b0754089401980f200641b887c08033069407381370de9000e07281a101ba04140558003003202f401e82d10602109422980310ee21b9205ec4550c9102ae086849f029601644378347014b061414c4019839a19b401e8105093e000c0558371060200640e680db0dca124c3f08285014902ae20f82eb05de0c2c21681bb020e217c055403d807a01e608380ff000900f60e681a10f8201e401e8005017a071c328848f0cd904160e681048347041c0024105820a0b24056419f800e17c2082c19f0209021e2268086833f03dc0734143855a0ac4174400d801a1732012c143004905860a181608297052c2e6419d899e17320a4c1490b99033e06785cc810b02142e641998bd617320cbc7310b99065628385cc810f021c2e6406180c217320bbc1770b99022604485cc80ab01542e641938f4617320c8c7210b99063e3ba85cc8317064c2e6414d829a17320c4c18b0b99061e39985cc806f00dc2e641398272173209ac1350b9904f609e85cc830b0f742e640398072173209dc13b0b99060610b85cc82ff063c2e6415582aa173201dc03b0b9905e61ef85cc82eb078c2e641738402173207fc0ff0b99041e08385cc82df082c2e6415383fe17320a8c2110b9904de10285cc823b03d408e411f826e173208cc1510b99043610985cc808f07dc02341058ee619ca025c3e705820b1415e836b04e60e543ab8153009503ee08a829881c300242f840bb87b21f32035c7cb0c59000e00185cc807b02ec0024003807a1e3c03585e90006185419187c28007000c01e406b834607e40de80e108ae0dc409d8567019d00f62f8820503aa141c07d80f7007a10a4035403d840a141c01e811e81f7075408284e9021a047c07d410d840a141c0538429037d04160ea82050bd503ee07b82050ce604343ba40f981f6202408280f90c8a0a0c08c416d86621182006c23b001905a6085810f025905960f985cc828308f40f4412b81ee04aa05bc20d0b99024e3b9815a8103073c0b48616808f114404780b7008e069c22886b7010205040494031861600c20b0c1650c0902060e78161045a02020b2c165041e17c20b2c5f106b612ac23c8699089a05941f0416b8ae21d520b2c2ad0031045e07e811682c70b4407a82ea81a7034c12c4161811e069c31e816b0e31057e18580b482bb03d4270415b895610ca0acc0f505e104b6096872b0931055e082812c816f073c05b818c80d701ac002411d820a04720a7c19504b9052e1098666829308b40fc81c9101d051e30480090bd90516082849880570194015406780e20b0419984eb00cd050618e831f084904be0828118816b02d421a412d823a014c08c412b83aa02b2092c72d04b100a62228028806711140194051894e0142031c1cf00c503661bd80d882470dec1af411f86f60d8208ec38f0c1504661c6860a822f0e4c3054115868a182a087c3430c1504361c5860a82170dcc305410586ea182a081c34d0c1504061a9860a81fb0d4430540fb869e182a07cc4a10c1503de257860a81eb0c2430540d581aa182a078c4ad0c1503ae1e8862281d30c3430540e78be20396004861681c301e40cb40df839e095a06ec11b0021036e07381c680e702ec039404582fa011206bc1d90cd900ae07981670056144c2638752801b036c00640d384b6059435a40cf82760154210401f83fa007a023c39f008d032608e8612818b0e7c07240c18eba184a05fc8050c2502f608b861281770e6430940b7822a184a05ac3b10c2502ae1cf8630814b0e7c13c409b81e61fe2007c445001d025618584e0811f08b40d381e8810f08343404085842e193a040c19504ad01ee1ec870880e7))) (q (ReplayFast.packedGroup 6 0x3540158013064603ec344804900d60a642c1858f0b1a017403483b909f2195c28b855d0066003c3cf821b005a16ec077802900020b1406581e1070612e2006c00b006217c406a800d04a60224020811f03ce013c04e8706801b002c01885f101aa003400a80fb00aa0a6422c813d011d003601885f101aa06ac09d80a70836116c22c829900760154006818904ae05542168142801717c406a81d1001500de01880d50022185400185dd064603ec02a80a100d60a640768139023100be2f8801d0be200dc04480d5005e06240e88258806f17c406a818e8063004430a802b0c0a000c41485dc805b05fc06f4015802a01d4002400d81aa1a7400681e50145005608380150165003601b80a30166014403a800d000900ae015826b01ee0382015c0030bba007c06a807d031d00962f88021800602b2008c0030bba004400fc0070be10046255801103b2007c3368604803f008400f802d00c1007e010801103b202fc00f83d1000617740238777010217a41da819b0bfa1d2c3c386aa804300e4008c5bb00061774008867d048605f427080210c0a0c2c2fe875500da1de2010c1d102fa000c2ee86b90a26131c3aa80248023000c2ee80b7003e06140bc82990e8205c4302844f08ea004405783230041007e00185dd003e1134238847300c2021c14b82950062025c01a85fd005616ec01cc1d9012500d607484e08063007c226847300c200c404a85fc8063000c2ee8039010d007e00185dd003e0a6405480350c0a0d5c23c8471016e106c01885fd007300ac06b85ba806b007c14c80a903a2024c016c33300061774038802187c600b200fc01f089e02ac00185dd08e20d1c30281d100ce009200fc44f022a11c200dc055007602ca00ac0390009002e0cc808903120492001c00b0be204ac00585f1003e015c00180770539000e00585f1002a185400d85bb03aa1814010801d0006009637885fc80070cc403d80028043005430a801b0b76000c1ec800b0be2075421c804b02da162c26e80bd018217f200fc0150c2a000c00d85bb02fa0f6400585f103aa00fc2c584dd017a17f400f86050de20304025801c803f0c2c0af840107ce0074219401b8036005430a800b0be2015c00183d903aa041440986fb0bf9006e30e8670802b0054082800b0be212ac10481d5000600d401280210036107400f40178616005c2fe4035895608240ea862508f210742bf801b05ce056a00fc53b10da025a00ac1a10029005e160816a802b002c2f884ab04120754001857f0dea217430e80e30b7605f400a80ff00a6027c045829904b6113409f84730bd20f441e1801f0956013400b815a803f086c222856d09c20bd40394015801617c410486f50afe18742dd84ab00ee117c00f81330112010411980148043002c01e85f08017002c00181cd0012090c01a866d0042017a005c243006a002c30a807f010a0162005c243006a02c405d800308be090c01a80b1045e002a058c077006902be239847510da061407f82988017002c30a40ad800e1772014c013005200cc416402f805e0102055c06101fe11e200dc679036e006c27d40a980c2014c23c40a3806e028a053c1070276003402881ee814b0c640564097812e048a051c0af0b5100de01b85a8814302a42d44039807216a204fc0a10b5101d603a85a8813b02742d44091814616a2045c0a70b51022606885a8810b0d6c2d4408383ea16a203fc2150b51018610785a880af081c2d4403b807616a202ac3590b51014e1ae85a880a302442d4404f813e16a2026c4950c2d00be11b8616804f08c430b4023846a185a010c49f0c2d00762538616802303c4028400d8356033a003c00d003a002430b80070c0a021400880f301ea008428984c70c5e03e42fe40218012185c008801d001a001c302808501ca059a00ec0cd0012185c0068085002205ec079869300b6001c302801d06b61c1a00ec0090c2e004400680850b520194055400d8c2a008430a800d0012185c003860501ea0b2400e802705320aac01140278012185c16480070c0a0034013832305ca03f42d48065009217a411d81a700ad009e00486170592001c302804f008203d40ab4023854e04ba00ec455014900360118021003a0034003860500ca012419181588047008400680070c0a16a407e81588043002430b802f002100760048617002217a401180650b52020c066801d0646009c3df802100fd009e003860506920d6414c80090c2e054c07340218a4218cc357401d801a001c30282ef0046020c0038605001a007400486170bd2154c22b80650b52054c0808055019a090c16980050072018405886b501b20134029802101da02241e8814d03d2086c3d68811004d02260ba82b7032e0a62041c5e9001a002400380830c09008e2f4800d0012001c30280230107185c22b80f505920bc417680db01fa040c211823b10b6020c14c40238bd20334004861700220eb400681830dba1a4c290852301da006427385a900aa022c0028023018d003600486170022060c02d80070c0a003418580f5019a1d241d687630a42148c2f4801909ce16a436980750261003600386050012185c008818300b6003416480cd0e920eb43b185210bd200642d4807500aa0012006c009000e181402d86170022022407980b90c7617a422b823b001a16a432985210032) (q (ReplayFast.packedGroup 4 0x1b5c2dd4007804a001400886150006177400e80071052025430240078b76004430a8001000a0cdc00185dd0bfa030c0328078800b001400481270be1001601281d104860292000c00d0016046c00280030bba004430a800103a60f64003858b10521374302881f0bfa1aac064864c801b002c00280030bba000400485f1000e01f407b858f02ba018c28b860501060482005c0250002000c2ee867d0b76004430a8005000e01bc2c785e90a060a340848044800b00140058605004a073c00e866c800b00842f8800b0c0a000400185dd0cfa16ec00280110c2a00740e883d9086605f400b400b8006177400280110599001600185dd000a007c190807d0046073c0a74005804a0c8400080030bba19f42dd81d1000a05f42f486c30a26131c3aa80350bf9001e00888510c29001603e8321004e020c12d4001800617740038031001e1c1c2f88001011201040058255001a17a401880d50022185400185dd00b601d4048863b000a144409a858901d60552007c5f100020224020800b04aa003401b85e88003004430a80030bba00342f4819b005e17c406a802b0026000402d863b009214342888335064e13e432b858900661e7c410866f03a2010c396818a800300c42f880d500361c1c01885f10022185400185dd001a17a40cd802f0872) (ReplayFast.packedGroup 2 0x4a001c00886150002001419b80030bba076406180191052156430286eb103e17f2003c0090bfa000400886150006177400280070252163c27b8517004a16ec19b80c300ca026c04c8049060e02342f481d1045a05940c680b5018a079a004c0010022185400185dd000a001c094858f0996)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2076605 : (runProg 6 (evenMask 217) (s2076605,get4 s2076605 0) p2076605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h50 h52 h56 h58 h60 h64 h75 h91 h107 h114 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u12 := (R (R (R Z3954 u50 50) u76 76) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u124 := (R (R (R Z4155 u50 50) u60 60) u114 114)
  have good : Claims4 f s2076605 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1535,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4112⟩,⟨(R u12 Z557 12),(R (R Z1844 u44 44) u52 52),Z3230,(R u12 Z557 12)⟩,⟨Z901,(R u124 (R u107 Z2252 107) 124),Z3512,Z901⟩,⟨Z1199,(R (R Z2458 u44 44) u64 64),Z3868,Z1199⟩⟩,⟨⟨Z87,Z1557,(R u121 Z2943 121),Z87⟩,⟨Z685,(R u37 Z1910 37),Z3293,Z685⟩,⟨(R (R Z995 u28 28) u52 52),Z2325,Z3615,(R (R Z995 u28 28) u52 52)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z2615 u52 52),Z3965,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R Z1603 u79 79),(R u57 Z3116 57),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103)⟩,⟨(R u12 Z770 12),(R u56 Z2028 56),Z3327,(R u12 Z770 12)⟩,⟨(R Z1075 u69 69),Z2353,Z3666,(R Z1075 u69 69)⟩,⟨(R u91 (R u75 Z1373 75) 91),Z2722,Z3999,(R u91 (R u75 Z1373 75) 91)⟩⟩,⟨⟨Z446,Z1712,(R (R Z3179 u58 58) u64 64),Z446⟩,⟨(R u65 Z843 65),(R Z2142 u58 58),Z3390,(R u65 Z843 65)⟩,⟨(R u7 Z1146 7),Z2378,Z3764,(R u7 Z1146 7)⟩,⟨(R Z1472 u30 30),(R (R Z2802 u114 114) u120 120),Z4032,(R Z1472 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1539,(R u57 Z2919 57),Z4139⟩,⟨(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44),Z1860,(R Z3234 u64 64),(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44)⟩,⟨Z917,(R u124 Z2261 124),Z3528,Z917⟩,⟨Z1209,Z2464,Z3876,Z1209⟩⟩,⟨⟨(R u12 Z159 12),Z1569,(R (R (R Z3024 u27 27) u43 43) u60 60),(R u12 Z159 12)⟩,⟨Z693,(R u101 Z1934 101),(R u124 Z3302 124),Z693⟩,⟨Z1021,Z2333,Z3619,Z1021⟩,⟨(R u121 (R u91 Z1276 91) 121),Z2630,(R (R Z3974 u50 50) u114 114),(R u121 (R u91 Z1276 91) 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3124 57),(R u7 Z344 7)⟩,⟨(R u12 Z775 12),Z2048,Z3337,(R u12 Z775 12)⟩,⟨(R Z1100 u30 30),Z2362,Z3710,(R Z1100 u30 30)⟩,⟨(R u91 Z1421 91),(R u101 Z2738 101),Z4008,(R u91 Z1421 91)⟩⟩,⟨⟨(R u12 Z454 12),Z1753,(R (R (R Z3184 u30 30) u58 58) u64 64),(R u12 Z454 12)⟩,⟨(R u65 Z856 65),(R Z2164 u122 122),Z3436,(R u65 Z856 65)⟩,⟨(R u71 Z1165 71),Z2385,Z3811,(R u71 Z1165 71)⟩,⟨Z1495,(R u56 Z2813 56),(R (R Z4059 u50 50) u114 114),Z1495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1543,(R u57 Z2925 57),Z4152⟩,⟨Z635,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3246,Z635⟩,⟨Z947,(R u37 Z2285 37),Z3566,Z947⟩,⟨Z1220,Z2486,Z3880,Z1220⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),Z1583,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R (R Z189 u67 67) u76 76)⟩,⟨Z703,(R u101 Z1939 101),(R Z3314 u120 120),Z703⟩,⟨(R Z1044 u5 5),Z2341,Z3647,(R Z1044 u5 5)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u124 Z2681 124),Z3980,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z3138 121),(R u71 Z368 71)⟩,⟨Z798,(R u121 (R u107 Z2093 107) 121),Z3353,Z798⟩,⟨Z1123,Z2368,Z3754,Z1123⟩,⟨(R u124 (R u91 Z1427 91) 124),Z2753,Z4015,(R u124 (R u91 Z1427 91) 124)⟩⟩,⟨⟨Z459,Z1765,(R Z3205 u122 122),Z459⟩,⟨Z869,(R Z2169 u122 122),Z3446,Z869⟩,⟨Z1177,(R u107 Z2409 107),Z3828,Z1177⟩,⟨Z1499,Z2847,(R (R Z4073 u50 50) u114 114),Z1499⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1550,(R u121 Z2939 121),Z4160⟩,⟨(R Z675 u30 30),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z3260 u123 123),(R Z675 u30 30)⟩,⟨(R Z966 u67 67),(R u101 Z2311 101),Z3589,(R Z966 u67 67)⟩,⟨Z1235,(R u121 Z2529 121),Z3960,Z1235⟩⟩,⟨⟨Z290,(R u91 Z1590 91),(R u57 Z3106 57),Z290⟩,⟨Z758,Z2011,Z3321,Z758⟩,⟨Z1053,Z2346,Z3658,Z1053⟩,⟨(R Z1337 u122 122),Z2700,Z3992,(R Z1337 u122 122)⟩⟩,⟨⟨(R u1 Z392 1),Z1654,(R u121 Z3149 121),(R u1 Z392 1)⟩,⟨(R (R Z809 u76 76) u79 79),Z2135,Z3382,(R (R Z809 u76 76) u79 79)⟩,⟨Z1128,Z2373,Z3759,Z1128⟩,⟨(R u124 Z1438 124),(R u56 Z2768 56),Z4025,(R u124 Z1438 124)⟩⟩,⟨⟨Z486,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z3210 u122 122),Z486⟩,⟨(R Z887 u50 50),(R u107 (R u75 Z2205 75) 107),Z3488,(R Z887 u50 50)⟩,⟨(R u56 Z1191 56),(R (R Z2432 u79 79) u103 103),Z3854,(R u56 Z1191 56)⟩,⟨Z1531,(R (R Z2857 u103 103) u120 120),Z4105,Z1531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1536,(R (R u56 Z2883 56) u64 64),Z4133⟩,⟨(R (R u12 (R Z567 u11 11) 12) u28 28),Z1845,Z3231,(R (R u12 (R Z567 u11 11) 12) u28 28)⟩,⟨Z902,(R u107 Z2254 107),Z3515,Z902⟩,⟨(R u56 Z1200 56),(R Z2459 u64 64),Z3873,(R u56 Z1200 56)⟩⟩,⟨⟨Z141,Z1562,(R u121 Z2944 121),Z141⟩,⟨Z689,(R u37 Z1911 37),Z3294,Z689⟩,⟨(R (R Z996 u28 28) u52 52),Z2329,Z3616,(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z1268 121),(R Z2616 u52 52),Z3968,(R u121 Z1268 121)⟩⟩,⟨⟨Z334,Z1606,(R u57 Z3117 57),Z334⟩,⟨(R u12 Z771 12),Z2029,Z3328,(R u12 Z771 12)⟩,⟨Z1076,Z2356,Z3670,Z1076⟩,⟨(R u91 (R u75 Z1375 75) 91),(R u101 Z2729 101),Z4001,(R u91 (R u75 Z1375 75) 91)⟩⟩,⟨⟨Z450,(R (R Z1735 u33 33) u50 50),(R (R (R Z3180 u30 30) u58 58) u64 64),Z450⟩,⟨(R u65 Z847 65),(R (R Z2143 u44 44) u58 58),Z3395,(R u65 Z847 65)⟩,⟨(R u7 Z1149 7),Z2379,Z3784,(R u7 Z1149 7)⟩,⟨Z1487,Z2806,Z4033,Z1487⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1540,(R u57 Z2921 57),(R (R Z4147 u50 50) u114 114)⟩,⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z1865,(R Z3235 u64 64),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z924,(R u124 Z2263 124),Z3534,Z924⟩,⟨Z1210,Z2474,Z3877,Z1210⟩⟩,⟨⟨(R u12 Z161 12),(R Z1579 u27 27),(R u124 Z3095 124),(R u12 Z161 12)⟩,⟨Z694,(R u101 Z1936 101),(R u124 Z3303 124),Z694⟩,⟨Z1023,Z2335,Z3620,Z1023⟩,⟨(R u121 Z1279 121),(R Z2641 u123 123),Z3975,(R u121 Z1279 121)⟩⟩,⟨⟨Z360,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z3132 121),Z360⟩,⟨(R u12 Z776 12),(R (R Z2058 u103 103) u120 120),Z3339,(R u12 Z776 12)⟩,⟨(R Z1101 u30 30),Z2365,Z3713,(R Z1101 u30 30)⟩,⟨(R u91 Z1422 91),(R u101 Z2742 101),Z4010,(R u91 Z1422 91)⟩⟩,⟨⟨(R u12 Z455 12),Z1756,Z3187,(R u12 Z455 12)⟩,⟨Z859,(R Z2166 u122 122),Z3437,Z859⟩,⟨(R u71 Z1167 71),Z2392,Z3823,(R u71 Z1167 71)⟩,⟨Z1496,(R u56 Z2815 56),Z4067,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1544,(R u57 Z2927 57),(R (R Z4153 u50 50) u114 114)⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u101 Z1891 101),Z3247,(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨(R u91 Z948 91),(R u37 Z2291 37),Z3568,(R u91 Z948 91)⟩,⟨Z1222,Z2487,Z3881,Z1222⟩⟩,⟨⟨(R Z269 u5 5),(R u91 Z1584 91),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z269 u5 5)⟩,⟨Z704,(R u101 Z1940 101),Z3317,Z704⟩,⟨(R Z1046 u5 5),Z2342,Z3651,(R Z1046 u5 5)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u124 Z2682 124),Z3981,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z369 71),Z1642,(R u121 Z3142 121),(R u71 Z369 71)⟩,⟨Z799,(R u121 Z2096 121),Z3372,Z799⟩,⟨Z1125,Z2369,Z3756,Z1125⟩,⟨(R u124 (R u91 Z1429 91) 124),(R u56 Z2755 56),Z4018,(R u124 (R u91 Z1429 91) 124)⟩⟩,⟨⟨Z483,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R Z3206 u122 122),Z483⟩,⟨Z875,(R u107 Z2197 107),Z3449,Z875⟩,⟨Z1182,Z2411,Z3829,Z1182⟩,⟨Z1528,(R (R Z2853 u103 103) u120 120),Z4074,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1553,(R u121 Z2940 121),Z4167⟩,⟨(R Z678 u30 30),(R u37 Z1906 37),(R Z3262 u123 123),(R Z678 u30 30)⟩,⟨Z970,(R u101 Z2317 101),Z3610,Z970⟩,⟨(R u57 Z1242 57),(R u121 Z2532 121),Z3961,(R u57 Z1242 57)⟩⟩,⟨⟨Z293,(R u91 Z1592 91),(R u57 Z3110 57),Z293⟩,⟨Z761,Z2022,Z3322,Z761⟩,⟨Z1054,Z2348,Z3661,Z1054⟩,⟨(R Z1338 u122 122),(R u37 Z2703 37),(R (R Z3993 u50 50) u114 114),(R Z1338 u122 122)⟩⟩,⟨⟨Z440,Z1655,(R u121 Z3150 121),Z440⟩,⟨(R u1 Z814 1),(R (R Z2138 u44 44) u58 58),Z3384,(R u1 Z814 1)⟩,⟨(R u7 Z1137 7),Z2374,Z3760,(R u7 Z1137 7)⟩,⟨Z1447,(R Z2778 u50 50),Z4027,Z1447⟩⟩,⟨⟨(R (R Z487 u73 73) u76 76),Z1818,Z3211,(R (R Z487 u73 73) u76 76)⟩,⟨Z891,(R (R u107 Z2217 107) u123 123),Z3501,Z891⟩,⟨Z1193,Z2435,Z3855,Z1193⟩,⟨Z1532,(R u56 Z2862 56),Z4107,Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z1537,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R (R Z4134 u50 50) u114 114)⟩,⟨(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44),Z1847,(R Z3232 u64 64),(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44)⟩,⟨Z904,(R u124 (R u107 Z2255 107) 124),Z3519,Z904⟩,⟨(R u56 Z1201 56),(R (R Z2460 u44 44) u64 64),Z3874,(R u56 Z1201 56)⟩⟩,⟨⟨(R u12 Z155 12),Z1563,(R (R (R u121 Z2945 121) u122 122) u123 123),(R u12 Z155 12)⟩,⟨Z690,(R u37 Z1913 37),(R u124 Z3296 124),Z690⟩,⟨Z1017,Z2330,Z3617,Z1017⟩,⟨(R u121 Z1270 121),(R Z2619 u52 52),Z3971,(R u121 Z1270 121)⟩⟩,⟨⟨(R u7 Z339 7),Z1614,(R u57 Z3118 57),(R u7 Z339 7)⟩,⟨Z772,(R u56 Z2031 56),Z3333,Z772⟩,⟨Z1088,Z2358,Z3689,Z1088⟩,⟨(R u91 (R u75 Z1381 75) 91),(R u101 Z2732 101),Z4002,(R u91 (R u75 Z1381 75) 91)⟩⟩,⟨⟨(R u12 Z452 12),Z1749,(R (R (R Z3181 u30 30) u58 58) u64 64),(R u12 Z452 12)⟩,⟨(R u65 Z849 65),Z2148,Z3433,(R u65 Z849 65)⟩,⟨(R u71 Z1161 71),Z2381,Z3801,(R u71 Z1161 71)⟩,⟨Z1489,(R u56 Z2808 56),Z4053,Z1489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1541,(R u57 Z2922 57),Z4148⟩,⟨Z599,Z1866,(R Z3236 u64 64),Z599⟩,⟨(R (R Z943 u3 3) u27 27),(R u124 Z2266 124),Z3563,(R (R Z943 u3 3) u27 27)⟩,⟨Z1213,Z2482,Z3878,Z1213⟩⟩,⟨⟨(R Z164 u3 3),(R u91 Z1580 91),(R u124 Z3097 124),(R Z164 u3 3)⟩,⟨Z699,(R u101 Z1937 101),Z3306,Z699⟩,⟨Z1025,Z2339,Z3632,Z1025⟩,⟨Z1288,(R Z2644 u123 123),Z3978,Z1288⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1630 u30 30) u64 64),(R u121 Z3136 121),(R u71 Z365 71)⟩,⟨(R u12 Z777 12),(R u57 Z2070 57),Z3351,(R u12 Z777 12)⟩,⟨Z1109,Z2366,Z3715,Z1109⟩,⟨(R u124 (R u91 Z1424 91) 124),(R u101 Z2745 101),(R (R Z4011 u50 50) u114 114),(R u124 (R u91 Z1424 91) 124)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z1761 u97 97) u114 114),Z3199,(R u12 Z456 12)⟩,⟨Z864,(R Z2167 u122 122),Z3439,Z864⟩,⟨(R u71 Z1174 71),(R (R Z2404 u39 39) u43 43),Z3826,(R u71 Z1174 71)⟩,⟨Z1497,Z2817,Z4070,Z1497⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1545,(R u57 Z2928 57),(R (R Z4156 u50 50) u114 114)⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u101 Z1892 101),(R Z3258 u123 123),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨(R u91 Z952 91),(R u101 Z2304 101),Z3569,(R u91 Z952 91)⟩,⟨Z1225,(R u57 Z2499 57),Z3882,Z1225⟩⟩,⟨⟨(R Z272 u5 5),(R u91 Z1586 91),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z272 u5 5)⟩,⟨(R u7 Z720 7),(R u101 Z1941 101),Z3318,(R u7 Z720 7)⟩,⟨Z1050,Z2343,Z3653,Z1050⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u124 Z2693 124),Z3987,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z370 71),Z1652,(R u121 Z3143 121),(R u71 Z370 71)⟩,⟨Z800,(R u121 (R u107 Z2102 107) 121),Z3375,Z800⟩,⟨Z1126,Z2371,Z3757,Z1126⟩,⟨(R u124 Z1433 124),Z2762,Z4019,(R u124 Z1433 124)⟩⟩,⟨⟨Z484,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R Z3207 u122 122),Z484⟩,⟨Z878,(R u107 (R u75 Z2200 75) 107),Z3452,Z878⟩,⟨Z1187,(R u107 Z2414 107),Z3830,Z1187⟩,⟨Z1529,(R (R Z2855 u103 103) u120 120),Z4077,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1555,(R u121 Z2941 121),(R u65 Z70 65)⟩,⟨Z679,(R u37 Z1907 37),(R Z3263 u123 123),Z679⟩,⟨Z982,(R u101 Z2320 101),Z3613,Z982⟩,⟨(R u57 Z1244 57),(R (R Z2537 u97 97) u114 114),Z3962,(R u57 Z1244 57)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1594,(R u57 Z3111 57),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u12 Z764 12),(R u56 Z2025 56),Z3324,(R u12 Z764 12)⟩,⟨Z1058,Z2349,Z3663,Z1058⟩,⟨(R Z1339 u122 122),(R u37 Z2710 37),Z3994,(R Z1339 u122 122)⟩⟩,⟨⟨(R u12 Z443 12),Z1657,Z3155,(R u12 Z443 12)⟩,⟨(R u1 Z817 1),(R (R Z2140 u44 44) u58 58),Z3385,(R u1 Z817 1)⟩,⟨(R u7 Z1143 7),Z2375,Z3762,(R u7 Z1143 7)⟩,⟨(R Z1469 u30 30),Z2788,(R (R Z4028 u50 50) u114 114),(R Z1469 u30 30)⟩⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R (R Z1839 u44 44) u52 52),Z3228,(R (R Z488 u73 73) u76 76)⟩,⟨Z892,(R u107 Z2250 107),Z3509,Z892⟩,⟨(R u56 Z1195 56),Z2437,Z3861,(R u56 Z1195 56)⟩,⟨Z1533,(R u56 Z2869 56),(R (R Z4108 u50 50) u114 114),Z1533⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z1538,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4138⟩,⟨(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44),Z1850,(R Z3233 u64 64),(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44)⟩,⟨Z907,(R u124 (R u107 Z2257 107) 124),Z3524,Z907⟩,⟨(R u56 Z1202 56),(R (R Z2461 u44 44) u64 64),Z3875,(R u56 Z1202 56)⟩⟩,⟨⟨(R u12 Z158 12),Z1568,(R u57 Z3010 57),(R u12 Z158 12)⟩,⟨Z691,(R u101 Z1932 101),(R u124 Z3297 124),Z691⟩,⟨Z1018,Z2332,Z3618,Z1018⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2626,Z3973,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1627 u28 28) u30 30),(R u57 Z3123 57),(R u7 Z341 7)⟩,⟨Z774,(R Z2033 u39 39),Z3335,Z774⟩,⟨(R Z1098 u30 30),Z2361,Z3708,(R Z1098 u30 30)⟩,⟨(R (R u91 Z1389 91) u123 123),(R u101 Z2736 101),Z4005,(R (R u91 Z1389 91) u123 123)⟩⟩,⟨⟨(R u12 Z453 12),Z1751,(R (R Z3182 u30 30) u64 64),(R u12 Z453 12)⟩,⟨(R u65 Z853 65),Z2156,Z3434,(R u65 Z853 65)⟩,⟨(R u71 Z1163 71),Z2382,Z3803,(R u71 Z1163 71)⟩,⟨Z1494,(R u56 Z2811 56),Z4058,Z1494⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1542,(R u57 Z2924 57),Z4151⟩,⟨(R Z621 u5 5),(R u37 Z1875 37),Z3241,(R Z621 u5 5)⟩,⟨(R u91 Z945 91),(R u37 Z2278 37),Z3564,(R u91 Z945 91)⟩,⟨Z1219,Z2484,Z3879,Z1219⟩⟩,⟨⟨Z179,Z1581,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z179⟩,⟨Z702,(R u101 Z1938 101),(R u124 Z3309 124),Z702⟩,⟨Z1030,Z2340,Z3645,Z1030⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2645 u123 123),Z3979,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1631 u28 28) u64 64),(R u121 Z3137 121),(R u71 Z366 71)⟩,⟨Z778,(R u57 Z2074 57),Z3352,Z778⟩,⟨Z1112,Z2367,Z3746,Z1112⟩,⟨(R u91 Z1425 91),Z2748,Z4012,(R u91 Z1425 91)⟩⟩,⟨⟨Z457,(R (R Z1763 u97 97) u114 114),Z3200,Z457⟩,⟨Z866,(R Z2168 u122 122),Z3445,Z866⟩,⟨(R u71 Z1175 71),(R (R Z2408 u39 39) u43 43),Z3827,(R u71 Z1175 71)⟩,⟨Z1498,Z2843,Z4072,Z1498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1546,(R (R u57 Z2929 57) u58 58),(R (R Z4157 u50 50) u114 114)⟩,⟨Z652,(R u101 Z1901 101),(R Z3259 u123 123),Z652⟩,⟨(R u91 Z958 91),(R u101 Z2310 101),Z3570,(R u91 Z958 91)⟩,⟨(R Z1233 u120 120),(R u121 Z2525 121),Z3886,(R Z1233 u120 120)⟩⟩,⟨⟨Z287,Z1588,Z3105,Z287⟩,⟨(R u7 Z725 7),Z1957,Z3319,(R u7 Z725 7)⟩,⟨Z1051,Z2345,Z3654,Z1051⟩,⟨(R Z1336 u122 122),(R (R Z2696 u114 114) u120 120),Z3990,(R Z1336 u122 122)⟩⟩,⟨⟨Z386,Z1653,(R u121 Z3144 121),Z386⟩,⟨(R (R Z807 u76 76) u79 79),Z2117,Z3380,(R (R Z807 u76 76) u79 79)⟩,⟨Z1127,Z2372,Z3758,Z1127⟩,⟨(R u124 Z1435 124),(R u56 Z2767 56),Z4022,(R u124 Z1435 124)⟩⟩,⟨⟨Z485,(R u107 Z1799 107),(R Z3209 u122 122),Z485⟩,⟨Z881,(R u107 (R u75 Z2203 75) 107),Z3458,Z881⟩,⟨(R u56 Z1189 56),(R u107 Z2420 107),Z3833,(R u56 Z1189 56)⟩,⟨Z1530,(R (R Z2856 u103 103) u120 120),Z4078,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1556,(R u121 Z2942 121),(R u65 Z71 65)⟩,⟨Z682,(R u37 Z1908 37),(R u124 Z3291 124),Z682⟩,⟨(R (R Z992 u28 28) u52 52),(R u101 Z2322 101),Z3614,(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z1245 57),Z2594,Z3964,(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z321 71),(R u91 Z1597 91),(R u57 Z3112 57),(R u71 Z321 71)⟩,⟨(R u12 Z765 12),(R u56 Z2027 56),Z3325,(R u12 Z765 12)⟩,⟨Z1067,Z2351,Z3665,Z1067⟩,⟨(R Z1340 u122 122),(R u37 Z2716 37),Z3997,(R Z1340 u122 122)⟩⟩,⟨⟨(R u12 Z444 12),Z1658,Z3158,(R u12 Z444 12)⟩,⟨(R u65 Z840 65),(R (R Z2141 u44 44) u58 58),Z3386,(R u65 Z840 65)⟩,⟨(R u7 Z1145 7),Z2377,Z3763,(R u7 Z1145 7)⟩,⟨(R Z1470 u30 30),Z2799,Z4029,(R Z1470 u30 30)⟩⟩,⟨⟨(R (R Z490 u73 73) u76 76),(R (R Z1843 u44 44) u52 52),Z3229,(R (R Z490 u73 73) u76 76)⟩,⟨Z895,(R u107 Z2251 107),Z3510,Z895⟩,⟨(R u56 Z1197 56),(R (R Z2456 u44 44) u64 64),Z3866,(R u56 Z1197 56)⟩,⟨Z1534,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4109,Z1534⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2076605 ok2076605)
