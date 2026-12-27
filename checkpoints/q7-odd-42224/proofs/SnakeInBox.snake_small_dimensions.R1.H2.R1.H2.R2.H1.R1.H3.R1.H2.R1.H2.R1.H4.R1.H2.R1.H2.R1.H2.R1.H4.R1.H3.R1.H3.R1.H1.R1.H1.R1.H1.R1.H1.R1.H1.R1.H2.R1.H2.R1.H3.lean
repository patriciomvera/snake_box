import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436734566) (lf 57349) (lf 57349)) (lf 11437233557518980268054) (lf 1585320401457348688) (lf 3424567)) (node (lf 15944596496389) (lf 97926090784102505085681668) (lf 132506789404873) (lf 3244383)) (node (lf 2080595991) (lf 1712335) (lf 132507192107241) (lf 360455)) (node (lf 32438747504683) (lf 136904298930389) (lf 3318163) (lf 109963377180726))) (node (node (node (lf 319495) (lf 126458199326806) (lf 319495) (lf 319495)) (lf 11585104751532957843482) (lf 1013431976446263456) (lf 3506497)) (node (lf 10256777031044749778950) (lf 1646665) (lf 7449960547) (lf 3506533)) (node (lf 53328528793629) (lf 101553901350691461298454544) (lf 1666398938913718322) (lf 10201022488)) (node (lf 11068532859376786292772) (lf 6241869851) (lf 3162383) (lf 14227767354))) (node (node (node (lf 253969) (lf 136355548954736) (lf 253969) (lf 253969)) (lf 69823216705567) (lf 13134568226422339960868) (lf 3195211)) (node (lf 119307280490633) (lf 647245) (lf 16175177963) (lf 3342703)) (node (lf 123156108132496) (lf 46734814781461) (lf 206716307046456) (lf 475164)) (node (lf 16040468655) (lf 12839352759550854397980) (lf 3375385) (lf 15435874368))) (node (node (lf 5435957261) (lf 1441187618644951072) (lf 13208364209916567142438) (lf 3473749)) (node (lf 51129505521691) (lf 6241787981) (lf 110621361578709332567638062) (lf 3449251)) (node (lf 15503581351) (lf 1540278906820018198) (lf 1720444884832075870) (lf 524332)) (node (lf 16174686353) (lf 69825364418591) (lf 3457315) (lf 117661166649416)))) (node (node (node (node (lf 1161964990027055108) (lf 16644694136) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 35737953558553) (lf 1585320401457250336) (lf 3211577)) (node (lf 1243008891927830532) (lf 116561924391109) (lf 136905372803301) (lf 3342687)) (node (lf 6375596055) (lf 1712209) (lf 1085498367919587536) (lf 13422362631)) (node (lf 10994736881380318601250) (lf 136903762026649) (lf 3424517) (lf 117659958689846))) (node (node (node (lf 40133315338245) (lf 125359358771296) (lf 40133315338245) (lf 40133315338245)) (lf 35738356244527) (lf 6778806307) (lf 3195205)) (node (lf 14429659287) (lf 12101532530700077023300) (lf 16040960235) (lf 3424615)) (node (lf 35736342732825) (lf 132506252353737) (lf 2039991) (lf 10201194520)) (node (lf 1433647) (lf 6107586587) (lf 3293455) (lf 15435874362))) (node (node (lf 647199) (lf 140200551833759) (lf 127558718357668) (lf 3440973)) (node (lf 972865490711134356) (lf 876623) (lf 15906676941) (lf 3457393)) (node (lf 6644097059) (lf 12544200348022960848916) (lf 16712007896) (lf 647196)) (node (lf 16040583343) (lf 15101305045) (lf 3522841) (lf 13422362691))) (node (node (lf 3288604689) (lf 811075) (lf 1908841) (lf 3408215)) (node (lf 51129505521685) (lf 7315497029) (lf 140203907735783) (lf 3187075)) (node (lf 11208532105) (lf 999917878962077846) (lf 14093884496544365527102) (lf 1695788)) (node (lf 3959840803) (lf 123710025195735) (lf 3309863) (lf 131954818023496)))) (node (node (node (node (lf 4630585349) (lf 123159530176596) (lf 4630585349) (lf 4630585349)) (lf 1405158271937331224) (lf 123710025113761) (lf 3440955)) (node (lf 1745045) (lf 56630687899719) (lf 15638241481) (lf 3490145)) (node (lf 12819112095) (lf 53331750395921) (lf 1085498367650955440) (lf 15301640199)) (node (lf 26941055131661) (lf 136903761928345) (lf 3522821) (lf 131953610063926))) (node (node (node (lf 9740205138888510980100) (lf 139653010145376) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 35738356211743) (lf 106993846205060452603936802) (lf 3293511)) (node (lf 13745439023113) (lf 119310502109321) (lf 62129722712109) (lf 3359083)) (node (lf 53330676293661) (lf 8265082710607389065360) (lf 1892567) (lf 123155503644696)) (node (lf 7449485359) (lf 53332555817045) (lf 3490065) (lf 548928))) (node (node (lf 1433745) (lf 139650795946142) (lf 57731273482279) (lf 3342673)) (node (lf 1269787) (lf 1695949) (lf 69826572574827) (lf 3391859)) (node (lf 55528357404677) (lf 120960776315028) (lf 8255266875) (lf 15033171996)) (node (lf 62126769446959) (lf 1826911) (lf 3440925) (lf 15301640259))) (node (node (lf 10805715081) (lf 42336097181701) (lf 66528037642343) (lf 3539287)) (node (lf 10478164982626875817996) (lf 15906513101) (lf 1974385) (lf 3383707)) (node (lf 15637815461) (lf 119311441764505) (lf 3187075) (lf 15301640236)) (node (lf 31339772796967) (lf 123710025162911) (lf 3391789) (lf 14228774996)))) (node (node (node (node (lf 4630814725) (lf 136353669906516) (lf 4630814725) (lf 4630814725)) (lf 67624193450011) (lf 123709622460577) (lf 3375425)) (node (lf 47830836387863) (lf 127008023060679) (lf 16712016073) (lf 3375461)) (node (lf 14966841503) (lf 62128917192721) (lf 1007667) (lf 17046683655)) (node (lf 59926672416805) (lf 1794139) (lf 3211529) (lf 548922))) (node (node (node (lf 109961364504713) (lf 139653278580836) (lf 109961364504713) (lf 109961364504713)) (lf 34638576148527) (lf 13134568226422340206628) (lf 3424585)) (node (lf 10330428900450345598996) (lf 8560226109437932765320) (lf 62129722466349) (lf 3211631)) (node (lf 87046200935750735069642768) (lf 6107603027) (lf 2039929) (lf 136349643374616)) (node (lf 7449600047) (lf 53332555767837) (lf 3211543) (lf 14227767360))) (node (node (lf 113261375897744) (lf 1441187619047669808) (lf 61029808136231) (lf 3293523)) (node (lf 1270064574955225115) (lf 1925327) (lf 69826438324327) (lf 3252619)) (node (lf 56628540203047) (lf 1761367) (lf 2089087) (lf 16643981340)) (node (lf 62126769446929) (lf 69825498701911) (lf 3178785) (lf 17046683715))) (node (node (lf 14027202705) (lf 55531042086981) (lf 62129454227529) (lf 3244381)) (node (lf 2214846491) (lf 663631) (lf 13577312605488510992464) (lf 3506559)) (node (lf 127554490237064) (lf 136903762043081) (lf 3252619) (lf 17046683692)) (node (lf 31339772698647) (lf 9371950412022486253726) (lf 3178801) (lf 15034081376))))) (node (node (node (node (node (lf 286725) (lf 16107044943) (lf 286725) (lf 286725)) (lf 11437260579666835849238) (lf 12986944728738600452128) (lf 3473719)) (node (lf 46731190542357) (lf 97926681079912863791333380) (lf 16175145191) (lf 3277151)) (node (lf 4228112411) (lf 1695943) (lf 132507192107217) (lf 12214255623)) (node (lf 32438613270563) (lf 123709622493337) (lf 3326211) (lf 12214460470))) (node (node (node (lf 581639) (lf 131955757547606) (lf 581639) (lf 581639)) (lf 11585104749883086422042) (lf 1013430876934635680) (lf 3522881)) (node (lf 10256777044239291965446) (lf 44535120453701) (lf 8255299691) (lf 3539301)) (node (lf 35736342749209) (lf 123709085556937) (lf 2089209) (lf 10201071640)) (node (lf 11068532859376786292748) (lf 6376087635) (lf 3211535) (lf 14362001466))) (node (node (node (lf 385041) (lf 139654083887216) (lf 385041) (lf 385041)) (lf 69823216672815) (lf 130307766132933) (lf 3244363)) (node (lf 119307817394313) (lf 630851) (lf 15906726117) (lf 3375473)) (node (lf 2617548835) (lf 1531274456545771588) (lf 206716307046456) (lf 524316)) (node (lf 12819226795) (lf 15101305051) (lf 3408153) (lf 16107044928))) (node (node (lf 2214731785) (lf 565315) (lf 131407143297191) (lf 3490133)) (node (lf 15944730714125) (lf 7315529805) (lf 132507192090855) (lf 3473785)) (node (lf 15503646887) (lf 1540282755446259734) (lf 1720444884832075838) (lf 548908)) (node (lf 131953275027600) (lf 105784551419033653416149022) (lf 3211559) (lf 123158724870216)))) (node (node (node (node (lf 872488965) (lf 17046683727) (lf 872488965) (lf 872488965)) (lf 66524816023607) (lf 1585320401323032608) (lf 3309881)) (node (lf 1243039678253408260) (lf 125358017413317) (lf 132506789388489) (lf 3375457)) (node (lf 6375858207) (lf 53331750395977) (lf 1085498367919587504) (lf 14227767303)) (node (lf 1425579) (lf 136904298930377) (lf 3449251) (lf 123157516910646))) (node (node (node (lf 40133852209157) (lf 126458870415456) (lf 40133852209157) (lf 40133852209157)) (lf 35738356244511) (lf 7181492323) (lf 3227973)) (node (lf 118208171548823) (lf 12101532526851584983048) (lf 130857723322538) (lf 3457383)) (node (lf 53328528777241) (lf 123709085524113) (lf 2089191) (lf 13892780056)) (node (lf 3288719403) (lf 104576584825608357357961242) (lf 3326223) (lf 16107044922))) (node (node (lf 647215) (lf 105015575691422) (lf 129757741613220) (lf 3457357)) (node (lf 972861642219094152) (lf 745539) (lf 1080994218402152652) (lf 3482023)) (node (lf 87650737709102135901454371) (lf 1531274456545656852) (lf 8523833451) (lf 1695772)) (node (lf 8781505959783715651750) (lf 15101305037) (lf 3195163) (lf 14227767363))) (node (node (lf 5436088337) (lf 1613893) (lf 62129454243941) (lf 3424599)) (node (lf 51129237020685) (lf 7315628109) (lf 132507192058031) (lf 3219847)) (node (lf 15637733541) (lf 123709622509781) (lf 17114718399) (lf 14227767340)) (node (lf 1351829) (lf 140202833862875) (lf 3326247) (lf 136352864600136)))) (node (node (node (node (lf 4630618117) (lf 125358553464916) (lf 4630618117) (lf 4630618117)) (lf 1405189058262908952) (lf 123709890961617) (lf 3506491)) (node (lf 14295441557) (lf 98530627489893313900199942) (lf 136905372803273) (lf 3514795)) (node (lf 14966595743) (lf 62128917192777) (lf 1085497268139327664) (lf 15435874311)) (node (lf 59926672416811) (lf 9150593986187843240136) (lf 3547567) (lf 136351656640566))) (node (node (node (lf 10268844169) (lf 126459138850916) (lf 10268844169) (lf 10268844169)) (lf 69823350956087) (lf 1876069) (lf 3342663)) (node (lf 31337759301653) (lf 119311039013001) (lf 59930565189677) (lf 3441003)) (node (lf 35736342700049) (lf 8855378520966094717072) (lf 1892535) (lf 125354526933016)) (node (lf 7449468971) (lf 53332555816989) (lf 3195157) (lf 13422362688))) (node (node (lf 1433759) (lf 35738356228145) (lf 61029942616135) (lf 3195219)) (node (lf 32437673631771) (lf 1794253) (lf 69826572574823) (lf 3424627)) (node (lf 1876133) (lf 118761551593620) (lf 8255135803) (lf 15301640220)) (node (lf 35737416605713) (lf 53332690034775) (lf 3473693) (lf 15435874371))) (node (node (lf 14026940553) (lf 55531042054213) (lf 62129454243913) (lf 3359067)) (node (lf 10478164980977407000588) (lf 14832738501) (lf 62129856946257) (lf 3408255)) (node (lf 15637717129) (lf 123709622509769) (lf 3195139) (lf 15435874348)) (node (lf 31339772796951) (lf 140202833862815) (lf 3440941) (lf 14362001487)))) (node (node (node (node (lf 78582687194285503361908741) (lf 139652204838996) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11584834533905444192282) (lf 1013431976714764496) (lf 3408193)) (node (lf 47832447000599) (lf 117661570236615) (lf 9150666052579048063176) (lf 3391845)) (node (lf 1318945) (lf 101553310987325458780586000) (lf 811091) (lf 10200776728)) (node (lf 59926672416781) (lf 6376104027) (lf 3227913) (lf 13422362682))) (node (node (node (lf 24740957921293) (lf 131956831289446) (lf 24740957921293) (lf 24740957921293)) (lf 34638576148511) (lf 107598382910851810972958756) (lf 3457353)) (node (lf 10330428896601853558792) (lf 8560262138234951729288) (lf 59930162339885) (lf 3244399)) (node (lf 123705863954585) (lf 6107619411) (lf 25233924200) (lf 139648178307096)) (node (lf 11879702699) (lf 53332555702301) (lf 3227927) (lf 14362001472))) (node (node (lf 1187857) (lf 1441187619047669792) (lf 13208364209916567371846) (lf 3375445)) (node (lf 1270064576834289691) (lf 1925339) (lf 69826438324271) (lf 3375481)) (node (lf 10846928735012479320070) (lf 52232641372183) (lf 69827243663455) (lf 17046683676)) (node (lf 11215908654132681342992) (lf 53332690001951) (lf 3277089) (lf 13422420040))) (node (node (lf 1237141) (lf 46734412128261) (lf 66527500738633) (lf 3277149)) (node (lf 2214846487) (lf 647239) (lf 13577312605488510992432) (lf 3539327)) (node (lf 127555161342088) (lf 119311441666201) (lf 3260675) (lf 12214288438)) (node (lf 34638307581975) (lf 1843297) (lf 3260721) (lf 15301640271))))) (node (node (node (node (node (lf 548869) (lf 16107823216) (lf 548869) (lf 548869)) (lf 11437260579116744491030) (lf 1585320401457348640) (lf 3506487)) (node (lf 46730922074117) (lf 117111747322053) (lf 16712016103) (lf 3293535)) (node (lf 6375596059) (lf 1827023) (lf 132507192107185) (lf 475143)) (node (lf 58827831877675) (lf 136903762026697) (lf 3350935) (lf 13893025846))) (node (node (node (lf 1122313) (lf 136353804124246) (lf 1122313) (lf 1122313)) (lf 1564735) (lf 6913040483) (lf 3547567)) (node (lf 10671562903) (lf 40136939708425) (lf 7449960491) (lf 3359079)) (node (lf 53330676293663) (lf 132505178579145) (lf 2040039) (lf 10201096216)) (node (lf 11068532857727317475340) (lf 8255168603) (lf 3244303) (lf 15033172026))) (node (node (node (lf 647185) (lf 139654620758136) (lf 647185) (lf 647185)) (lf 69823216672799) (lf 129757943210180) (lf 3260747)) (node (lf 720660063086346376) (lf 745549) (lf 16175177957) (lf 3408241)) (node (lf 2886000675) (lf 1531274456545771540) (lf 206716307046456) (lf 548892)) (node (lf 12819226791) (lf 14832853205) (lf 3424537) (lf 16643981376))) (node (node (lf 3288473609) (lf 581699) (lf 15503777959) (lf 3539285)) (node (lf 51129237069845) (lf 5436448781) (lf 140203907735787) (lf 3506553)) (node (lf 126456052433063) (lf 12617996332616565440534) (lf 1720444884831944766) (lf 13422362668)) (node (lf 3959873587) (lf 105785658228184424664121374) (lf 3227943) (lf 125357748158536)))) (node (node (node (node (lf 1409359877) (lf 17047347326) (lf 1409359877) (lf 1409359877)) (lf 66524279136281) (lf 123710025212121) (lf 3359035)) (node (lf 1253525) (lf 125358554316997) (lf 16175145189) (lf 3408225)) (node (lf 10805829787) (lf 62127843418185) (lf 8892402629997261095088) (lf 14362001415)) (node (lf 1917099) (lf 123709622395033) (lf 3490053) (lf 125356540198966))) (node (node (node (lf 40133852274697) (lf 131956428636256) (lf 40133852274697) (lf 40133852274697)) (lf 69823350956091) (lf 6913024035) (lf 3211591)) (node (lf 963870386419859607) (lf 12101532530700077023240) (lf 1941613) (lf 3506535)) (node (lf 35736342732817) (lf 132505178546321) (lf 2089175) (lf 116558433779736)) (node (lf 3288719399) (lf 122060556427418) (lf 3440913) (lf 16643981370))) (node (node (lf 9961593105864873607174) (lf 139650796011694) (lf 1062977070777794724) (lf 3178833)) (node (lf 972865490711134344) (lf 876635) (lf 1957999) (lf 3506545)) (node (lf 1351717) (lf 119311307415701) (lf 8523833435) (lf 14227767324)) (node (lf 1450033) (lf 14832804045) (lf 3277083) (lf 14362001475))) (node (node (lf 5436219409) (lf 46734412161093) (lf 66527500755045) (lf 3473751)) (node (lf 10477894764999764770828) (lf 100344827939109294114897932) (lf 140203907735727) (lf 3416479)) (node (lf 11879637129) (lf 119311441764553) (lf 140203706269886) (lf 14362001452)) (node (lf 1343636) (lf 123710025195679) (lf 3195179) (lf 139651399532616)))) (node (node (node (node (lf 2483200005) (lf 126458065109076) (lf 2483200005) (lf 2483200005)) (lf 34638576115739) (lf 123709890961569) (lf 3522875)) (node (lf 1237015) (lf 98531217785703672605851654) (lf 16712081641) (lf 3539297)) (node (lf 12819095707) (lf 53331750363153) (lf 1007715) (lf 16107044871)) (node (lf 59926403964965) (lf 9150562459341049888920) (lf 3383707) (lf 139650191573046))) (node (node (node (lf 13490069641) (lf 131956697071716) (lf 13490069641) (lf 13490069641)) (lf 69823350956079) (lf 59930162274341) (lf 3375433)) (node (lf 31337759301641) (lf 8560262142083443769540) (lf 62129722662989) (lf 3457387)) (node (lf 53330676293657) (lf 8855446076609906966672) (lf 1761463) (lf 126454038577176)) (node (lf 4228243495) (lf 51133398294557) (lf 3227925) (lf 647232))) (node (node (lf 1695903) (lf 35738356162593) (lf 61029942616103) (lf 3227987)) (node (lf 50031738724379) (lf 1925325) (lf 62129856897071) (lf 3506547)) (node (lf 1368103) (lf 120960574849172) (lf 1941725) (lf 15435874332)) (node (lf 62126769446957) (lf 69825498701915) (lf 3490077) (lf 16107044931))) (node (node (lf 11879587985) (lf 46734143692805) (lf 66527500755017) (lf 3178845)) (node (lf 10478164982626875768844) (lf 15906480325) (lf 62129856946225) (lf 3441023)) (node (lf 96768164659336) (lf 136904298930391) (lf 3219847) (lf 16107044908)) (node (lf 34638441930791) (lf 8265145767599913156766) (lf 3457325) (lf 14362992726)))) (node (node (node (node (lf 73735) (lf 123159664394326) (lf 73735) (lf 73735)) (lf 11585104751532957909034) (lf 1013431976714764448) (lf 3440961)) (node (lf 47832447049751) (lf 126457663258823) (lf 1925227) (lf 3424613)) (node (lf 18144022470681) (lf 101553901283135817486237712) (lf 811059) (lf 10200907800)) (node (lf 59926403915789) (lf 6241869907) (lf 3293449) (lf 647226))) (node (node (node (lf 24740957888517) (lf 136354877866086) (lf 24740957888517) (lf 24740957888517)) (lf 69823216705591) (lf 13134550210374361710628) (lf 3490121)) (node (lf 10330428900450345598984) (lf 8560262142083443769480) (lf 13429720636300764741676) (lf 3285391)) (node (lf 123705863905425) (lf 12470404365078758056002) (lf 206716307046456) (lf 360476)) (node (lf 11879702695) (lf 51132995575837) (lf 3277079) (lf 15033172032))) (node (node (lf 1140957193) (lf 1441187619047604256) (lf 13208364209916567371814) (lf 3391829)) (node (lf 14631026843) (lf 128657491869900) (lf 69826438291503) (lf 3408249)) (node (lf 10847144907794593103878) (lf 1540282755446358086) (lf 69827243663423) (lf 12214255660)) (node (lf 11216124826914795126800) (lf 69825498701855) (lf 3359011) (lf 13893173320))) (node (node (lf 10335994004) (lf 55530505150469) (lf 66528037642313) (lf 3162463)) (node (lf 4228128799) (lf 778319) (lf 13577312605488242360368) (lf 10200743943)) (node (lf 127555161325704) (lf 136903762043033) (lf 3285391) (lf 12214337590)) (node (lf 11437260579666835947558) (lf 53332690051153) (lf 3359031) (lf 15302516836))))) (node (node (node (node (node (lf 286727) (lf 16643981391) (lf 286727) (lf 286727)) (lf 104465886920854) (lf 12986944728738600452128) (lf 3522871)) (node (lf 46731190509573) (lf 125908377215173) (lf 15638257865) (lf 3318163)) (node (lf 4228112407) (lf 1958095) (lf 132507057660081) (lf 524295)) (node (lf 10994736874783114616866) (lf 119311307448473) (lf 3416479) (lf 116560447045686))) (node (node (node (lf 13745036271621) (lf 139652339056726) (lf 13745036271621) (lf 13745036271621)) (lf 35738356244535) (lf 7181475939) (lf 3178821)) (node (lf 12282175639) (lf 44535120437257) (lf 109412288176133265261609002) (lf 3408231)) (node (lf 18143888220177) (lf 132506252353741) (lf 2040023) (lf 109961363914776)) (node (lf 11068532859376786243596) (lf 6376087579) (lf 3260687) (lf 15301640250))) (node (node (lf 385055) (lf 140200551833775) (lf 129757943210148) (lf 3342667)) (node (lf 7969714099905612644488) (lf 745551) (lf 16175177933) (lf 3441009)) (node (lf 3422871587) (lf 1531270608053633044) (lf 16712016089) (lf 13422362652)) (node (lf 16040452263) (lf 123709890928845) (lf 3490073) (lf 17046683712))) (node (node (lf 5435957257) (lf 680003) (lf 1071984270166769830) (lf 3359063)) (node (lf 18143888187405) (lf 6241755205) (lf 132507192090799) (lf 3539321)) (node (lf 11879637157) (lf 14967038151) (lf 1720444884026638398) (lf 647212)) (node (lf 3691405347) (lf 105785658223678075989245982) (lf 3260711) (lf 126457259802696)))) (node (node (node (node (lf 2483101701) (lf 117661971955796) (lf 2483101701) (lf 2483101701)) (lf 66524816023577) (lf 123710025212113) (lf 3391803)) (node (lf 14295441557) (lf 1630279) (lf 16712016101) (lf 3440993)) (node (lf 10805829783) (lf 62128917192781) (lf 1085498367919390896) (lf 15033171975)) (node (lf 26941055131685) (lf 136904298930329) (lf 3514795) (lf 126456051843126))) (node (node (node (lf 9739988966106397196292) (lf 136354475212896) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 35738356211759) (lf 7181459491) (lf 3227975)) (node (lf 1253401) (lf 12101532530700077006856) (lf 62129722712165) (lf 3539303)) (node (lf 53328528777233) (lf 132506252353681) (lf 2089143) (lf 117657945423896)) (node (lf 4228259887) (lf 1810525) (lf 3457297) (lf 17046683706))) (node (node (lf 1302673) (lf 139650796011678) (lf 1892455) (lf 3211601)) (node (lf 972865490711117960) (lf 12175328519692063703106) (lf 62129856929895) (lf 3359091)) (node (lf 55528357404707) (lf 120960776315076) (lf 8523833403) (lf 14362001436)) (node (lf 35737416622125) (lf 1008927827197329612) (lf 3391773) (lf 15033172035))) (node (node (lf 82209907429036952849055752) (lf 55530505183301) (lf 57731273498697) (lf 3490135)) (node (lf 10478164982626875818004) (lf 14027432133) (lf 9372022478413690945710) (lf 3359103)) (node (lf 11879620745) (lf 136903762043093) (lf 3162371) (lf 15033172012)) (node (lf 1499191) (lf 140202833862871) (lf 3309867) (lf 14227767375)))) (node (node (node (node (lf 4630683653) (lf 131955623329876) (lf 4630683653) (lf 4630683653)) (lf 34638576050203) (lf 123709890896033) (lf 3350935)) (node (lf 30238650343447) (lf 98531217821735768159698950) (lf 16175145161) (lf 3195235)) (node (lf 12819095703) (lf 62127843385361) (lf 1007699) (lf 16643981319)) (node (lf 26941055082509) (lf 9150593986187843141784) (lf 3178761) (lf 524346))) (node (node (node (lf 13490135177) (lf 136354743648356) (lf 13490135177) (lf 13490135177)) (lf 69823350956063) (lf 13134568226422340206660) (lf 3408201)) (node (lf 10330320810210796666888) (lf 7969930299079227113608) (lf 62129722662957) (lf 3178861)) (node (lf 53330676293649) (lf 5839167571) (lf 1144050660230742198) (lf 131951596797976)) (node (lf 7449468967) (lf 53332555767885) (lf 3326229) (lf 1695808))) (node (node (lf 1695919) (lf 11806208975238511067168) (lf 61029808365607) (lf 3277139)) (node (lf 1270046982769180699) (lf 1794255) (lf 69826572574767) (lf 3539315)) (node (lf 56628540137507) (lf 990910679573102740) (lf 1933532) (lf 16107044892)) (node (lf 62125695672337) (lf 53332690034719) (lf 3522845) (lf 16643981379))) (node (node (lf 14027071633) (lf 55530236715013) (lf 66528037642341) (lf 3195229)) (node (lf 1302559) (lf 15906611405) (lf 62129722499121) (lf 3473791)) (node (lf 127555161342116) (lf 123709622509721) (lf 3227907) (lf 16643981356)) (node (lf 34638441930775) (lf 9371954918371161129118) (lf 3522861) (lf 15033172047)))) (node (node (node (node (lf 188423) (lf 125358687682646) (lf 188423) (lf 188423)) (lf 11585104751532957909018) (lf 1013431976714698912) (lf 3473729)) (node (lf 10256632915856673923078) (lf 126458200178887) (lf 7449976939) (lf 3457381)) (node (lf 35736342749213) (lf 101553901350691461298487312) (lf 679987) (lf 100065759117336)) (node (lf 11068262641749675245580) (lf 8255152219) (lf 3326217) (lf 1695802))) (node (node (node (lf 42334217805837) (lf 139653412798566) (lf 42334217805837) (lf 42334217805837)) (lf 69823216705583) (lf 13134568224772871192612) (lf 3162443)) (node (lf 10330428900450345582600) (lf 8560262142083443753096) (lf 132507057873125) (lf 3309935)) (node (lf 88521290481808) (lf 1744981) (lf 25233924152) (lf 12214255644)) (node (lf 12819243183) (lf 12839366271999406604316) (lf 3293463) (lf 15301640256))) (node (node (lf 2214731789) (lf 11806208975238511067168) (lf 13208337187768711561254) (lf 3424597)) (node (lf 18143888236565) (lf 5436448837) (lf 110620845065368920025317422) (lf 3424633)) (node (lf 12282355879) (lf 1540282755446358038) (lf 69826438225983) (lf 475180)) (node (lf 16174686383) (lf 69825364451415) (lf 3391779) (lf 116561655005256))) (node (node (lf 1220629) (lf 55531042021381) (lf 15638257893) (lf 3211615)) (node (lf 6375612447) (lf 909391) (lf 13577312604388730732592) (lf 229383)) (node (lf 1400875) (lf 123709622493385) (lf 3293443) (lf 12214362166)) (node (lf 11437260579666835947542) (lf 53332690051105) (lf 3408183) (lf 15435874383))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x173c2c3861b074209740fb85290f01172e04a8407121223d407685d10b16197c46f838d06960ee441743a191f203b2021c0270742010c38d43a9844a09721d0c0250052018c03380950086101c01380410e8e23743a683a90cba161c34689150742082c3a143a1812a000404f85b90aea172c06c83a1123e1d4249bc9470519101e3a389090eb10e861d383a1080d245648a83a8924f0ca41c684228753010c0138041001a004400085f5014216e42ba85cb01b20ea41d08348924b077c0bd48f78dda173a021c029004e003c00888f70e4e010c23484870922126439a8733127e1ce22f6c153050e131422640438086034404a890a8ba713142234043804e23dc3968043001a0044014872700c6019c481873106e61cbc19b83470cbe162c2f985d100ca003c005871d034e03d40c4c4ad01b70ebc2ab404391ee009c008800d00c6019c49389250e721cb4481873100521c9c032805b00860104007800b004a000c00089370416027c38f85b90aea172c2f6894d06521c744a783af01ea174c2e781890b0e036c30d821704b9253e20d8423022604fa4a6c0950e6e2534103817b037e078a4a6c1630e6a11c4297873b09a6252e27e86c71293162c36f853a926f23dc0138927124a24dc39c494785ea0bcc2ab492581a2025401289250a4a14a40bc894582fa06f40b24943871e15224a0c38d06f620442fa881c91f323e4130493f884a24f621e869b927a1a6a471c02511c524f62c386dd0a7524ee113825692731b8c440891c90eb21d4220493780ca018c4994935811a0312448c89108bd24ce13089318c3a162c36f853e925f188c130492d912210f2495c5250a4e0a7a494c65f0dc21742493c02711ee1c8a492c1eb00f9248e1c2854892430a1c224491f871a237a48ec42508da10f234fc69f0d96198248dc1bf0222016248cc30106060af22dfc5bf121d175e2c985d690cb219434d48f7812a23da48bc6ed0d352406480890e922b23ec29f48f781a2023403e45bf8cbe0ee447b45818b0216fa489c2bd05760bbc1464903921e0ee44814911881621ee2c5868e8beb0cdc1a345d3833e03d42fa86cb0ba5188e311887b0a79243e1dc834a921b1bac2e545f18dda17c2485c09100f9242624c8904920f1f141c888de920b0e442a44903881622f645e865c920323ec2a0487590ea1a6a47fc69b0b0e1b742a048fd8dd617b22a1c4690a8523ee43c86dc91f321d42e748f78b16174407a48f591ba2062479c4990a9123c6236853c91df0cdc29048ed86520af2475c38b0a9123a61c883871031239e238853c91cb024c03e48e3812a237a34ec6e10d39238646e87b891bf023406548dd81260e1c06548db87220dec41248d98922054c0bc4189859a03540c448d7830a0b3a2f3c6bd0bcd2356247854891a71bbc12e48d18ac2233e459868a919b08f42b248cb83fe02e42fec5fd0de21702464c04d059e168c463c6eb0c81231612d888d03fd230e1e483509183054c3f248bf8c421a463498690917b1bb434648bb91661b0a45cc153114b02440f646ef914a1bba354c6e10d5122de04983c907060d42303c5930c0d22d61dc8131080922ce37886ee91631aa437086f4915f1b8436f45958b2a162c2fe86ef0dbe07f42b184550a8522b61ec840491571bd4300c6e10c0122a637a88a78dc219aa452c6f10c31228e37685c2914311b444f87e4811f023c1a8489f82a6227604681ec913704f402c48998d9e148244bc04d0062168437485968b5718cc2c2c04d0b0a16aa43dc5930dcd198e2c7866290eb1bb430d486182a607b2352c88b0db5141643084e90fce139443d85230a5e1fac3c084cd10ea12b426287e50a0a140435248758fba155c43a87b30e8e1e6c3f188958416089c09888888d4b1ecc212820b0a7a1b6c36e85950b0e1a9434d845d0872224e0aa814d02ed224634c888f8de21a92446c61911171bc42fe48898a82221e12d88858dbe220e370861c8af3002402685730dd6168a2bbc0090af215da440c6cb0d3d21ee43d85230fd521fe2c9862290fb02540ff487b88d2218427487e708da1f94262855710fa0bcc43d487d8fba218427284c50aae0b741e2887690f7054c22648798dda197243bc289088921d61e183cb05b921863ee85230a561fac3f3886108d211b43f284c5088a155c285850905de078414483c90661218629787810a461fac2b687b3041621842a186df0b1618743f187b3044a096c098874690e3013c028824a90c314bc3c085230fd61ecc10587650a561f9c29687e10ada08943ee87db0f921c2443084ad098a130426387e505ba10941cc83c3075a03443cd81e510e21f7c2a086db0dba16542c385fd0d3607fc21b809b04d61c9c439c09306a921c60f284250a821b6c36e85950b0e17f4306869b03fa087c21c843702ae15440a8827910cd21862b687dd0aae0f0c1e582dd10c221be0e1818a90db0f242ab486b80e605940bd486982a6111a197c32f03c21442433c2cf0c8e160e00485850b05219637686dc90c701340ee85f98b421ba42fc486189ca12aa42fc48302c605ea42ec79b0f4e1e84139834290b714740fe485981360d8226ac15909aa117242bc09d07b608c442ac35f0a3e07fa429c30f10a30eec205484f87660f4c202484d8f1e11c43c8484b850e0d3a424c78d08ee1e42423c1d504b1) (q (ReplayFast.packedGroup 6 0x15ee35e857a8bbf1b642ef45e58db217922ddc6d90b7516d636c85b48c5f1b6431744318dd610c22d8c6eb0b61003e375800e8ae71bac2b946738dd619da314c6eb0c5116ce37585b28b231ba42c846258dd219f200dc625003517de31285f68ca71b8432945898dc2162231cc6e10c71192e376864a8b531bb42d4460f8dda183a2d0c6930b4115fe349857e8cdf1a4c337463d8d2618f22f0c6cb0bc116be36585ae8b5b1b2c2d645a58d96169232cc6cb0d91195e36586aa8c771b2c31d46498de219221d5c6f10755052e378814a8a431b5429046558dae1482329c6d30a41192e3688520894f1acc25346498d62129a2f0c6b5094d10c634b8430875719cc1d5433d8cb20cf22efc6550679177632b833c8b63194c19e42ed8c920bb22d7c64b05d9052e2ee814a8b5b17840a545a98bbe052a037c5ad00dd16962d7806e8b4316c4037404d8b5201322c8c5a1009916362d2804c8037164400d45898b12006a2bfc58d003500262bf80088af715ec00449b9936226e24c4c01f1311190617f8640932309a44c8499788fa265a44bc01d112d26ae24b89aa91c711b4471457583ca15d246cc03711b1056e010815a813f007c04f415d8042057219ec267067910c6134843089c30bfc270431d85f20c72141c2630505137e17f84de87cf0bf41f343e385fa0f8a1f2c2fd07c90a06131828080630074018402f803a00ba14bc023052d0a5601182948527008c149431b85f20c6a18fc2f9063d0c8617c83208147007c05140a1803e0282199c30106650cc61808330866b0c0419a43f7860a0fda1fcc30507f10fd618283f489df0c1c27745cf89a6173a463c33701360d7a15dc2990575169e2d3804c859f0f8c16788c70cfd15ce2b9800893a71b8c44084408c2b189430a460d8de2183248dc0751235226636e84750a75093e3788898849b093c029824c8c830b3c26f86410dd61ae22fdc8b30db5176e2fd86bd0bb5274601b80ce939f11c429d49cd85321f024e5c47b0a8127261f083df1191271e1a083428bb3176402649c588020a8c1ae45d98b421ba42ec49c3899a142a2d3c6bd0b4d27063d287af07b21e8a4d0c337134214fa1a0c51b068210f24dfc337068926f603f80c89377029c06249b98a22144c17b84a905b926de238847d0fcd26d601b80cc848f091c12480589367199c36d49b1860e0c0428849af8a2e0d0a4d6c33706c126ae0f0803502f526a619d83d306b915be374856f001118ae36c862a934f06b40fe49a588ee14ea4d1c163006e05ea36fc6df0dc21b1a2cdc6d90b35268647d8342933f0aa443dc35d0cce18d2335c87b0cd526762638556933712542a446478c8e0b3a446c987111a096a4ccc3c50759265e18985451223244436f4995866e09cc1a3869f086d264e1c88499057700dc15d4991885610b4433498f8412089c0f28257111a261a4c6c49311d5262e28b83449313025c2bc495d84e625724c3c09b03fd17e6148845e83b7076c2fc804c930b04ac20549838122206a2e2c6e10b89260611388a28b9302441a845938b2617224bfc1d5041e24ba2d1c5a3009925f6148897b884a116a4bcc1290eb525de43f825c92eb04a4499497380f607b24b8c1d5125d25be36d853e92db053444e496b826224ba432c53b10ca238a4b4c3370a8223ec1a249678626102a4b2c07f03d9045608a80dc92c705340f646438c860b3a451c12904b51976451865c92c30cdc1a1495f87721d6a4aec425086d256e42188ef896e1de2367c425066e0d1c47786cf0cb50ff6154834307fa0d72367c6f10d9d256613984790881255e1dc895292ab09cc2fa495384e60d2a4a8c1d504c1253e23f84468c8b11d42a0457d859e15f432245c78a8a02e437286930b8d220e05c82571106171244dc13b113525361e283548ccf1bc4333494187d2106a49fc4e50982142249dc23304b1247e0ef8058920f125c2894903898218fe26382dc8ae315c431f82ce91cb134c1ec856691c7109421c48e183fa05640ab857891bf0c6427f48d7893e128421b465f866e0d7a2eac2ab00ce0aa22e8c51f068d173e212845c8b7f153c10e458f8a3215922c5c1c7038205ea2c3c6e10cbd15d611e81fe880f082c49d4027838a05ea006c287088900060138001001a1c8a021c1530e65003e32082ce801b018c013800100160034021800f01da1c6a007c5cf0b0e186c01380010016003403180650086003c39c826104ba082c38f852f0e760e861168720801f148c294873b0e3e08cc12e871b0c4203b4002c58f0ba90006021809500c600a400680110016009400087b311c2237446f80050b7e1d0a002c743128224a407640018086025403380630052016c006801100160094000874701da17442c5865f000a1f7c04988e5018a032c08683830281001648185f50fc61f841bb88de8003238c1bd838d004a025446e84070086019c0328063004e0114020800f001a0044005800500020e843a687510e9e17d4499865d0cbe082c2c3858b013e1a342f985b90812102c3a0873d0aea0e6c1db819f0c82235a1d0c37b071a03b42e785d10b0e162c346865f120e2044407840907420f64105881b122b14bc3c349079206250247cc20b126523d611e87c68b970f642b24407808601940318029001a00440058025012a101c48387b2880f101c2e587eb01da) (ReplayFast.packedGroup 6 0x17ba244c09b130e147c1af40b18f2e02c424487211476149c4cf4a3b841214a43bd499f8f461e9429185290f5e27043bd809b046622ea4a3c88f08b524264678a688383144c28481c109dd22ee51b86190cce22cc42ec35f0a2e172a244c48912121e6a244ca3b11761eac24487a10712266a244c2a111761eac19f885d0f4e12242628445128e0a2242ec27308de10cc05887a5067e0a8438287990f3a148c29387af13821e8c1488337133e0d741858669153a245c42e818912b922ee3cb88bb03aa1d7a45dc0b10f4a1e5c554879b062614943d484730a4614a429387af0ef61e8c269823309fa22ec472469592ee1a52554c79701621e9448485270e421e8c09a85290ef6148c29282090f5e1ea4119825f0dde2392553c4b709f52a9643c834495470f642004a9f88b61ab4354866f0dea0d7454ac51714d1110e43c86688163110c05887a107021522058c0b1147714943d440b18a4e1e8c51d84ad0f2e2a7c1c7838b0e421e6c05887a7098a1eac3af81d508e6148c29487af0ef6134c1048a94816311bc0584a9f8886152254aca95127502c62128337016209cc1d78a97886e1a7e34f834288872a7c51d855508861e8429387a308d212b424c879b0162123c3d340b185220cdc2128273132a10dc34c86a10cce18f41b0835d05520aac1e883090162106c1c78720888728ec1c083c9069e110c17a8499051528ee51d886d0f4128ee54b8a3a9543044c1fc4a9f890a1ea254ec661110218ec32d888f0cce1094148843706ba116c2ea849f09ba272251dc5270f460cdc51d84690f4e1e7c38287990f3a148c29285570f5e1ea41d783cb0786109424c8a9905ba1e6c32d8661093a09cc1488667111e18ec440843706ba116c15485d507be0f8426e8a9b85c6232251dc33f0a4e1e8c19b80db1475197632e80b895330cdc19f885c9477149c3d185490a5214941c7838b0ef61ea4390879b10ba026c1488a3b0cb52a5e2478868952b29f427d46cd87720c4c09886cc93bb0d7c4ee80b8952713544c44a91825602e2547c66f0d591b3620586cd09fd2a3653e826085e70d44179828a9517251c1454a89812a0f443434a87891a174a542c38706a52a0e1188a81824a096a53fc25d09fe29f632c861e94c7261c53188c6923f078448f4a7b84e6109414889950bea196c330888f0c76116c27982a894f3026c05c4a778c5e190a53ac329057d29ce28c856294e30cec4334a6f813215e2536c1e70ae529ae28f835c94d30f642b04a67869627fc13688c894cb10dc28d834294c719bc30248d191a21002530c0d3023a03ba11dc23d03ca27644558986847308ec11c858c94bf03545074a5d8bf614fa52dc5fb0ac9296607d8109080903e611580f904b5295e0f484290c9503e607c821e94ab109c21b4a5389b2116a51cc1e5012e28e2528c643085215da527c6ff0e8a2322526c23d0ac5136e26d856294971c643ec88c894931c543ea88c8948f099c1318342948b0be417f84f893e727cc50a88c894871fec3e88711119129064428258947f04a44bf4a3d899e116a51dc66706c128e611d81fe946f04d412d4a358fe20b72519c4c50aad18fe517863e94631b5426387c2945f1314264880505b918fe41a87fd0c7d28b6194841e94571d5c26287529453091412185a2944f04bc20546eb89fe1bac18c85a2944b04c412d4a1994362862511c3b10809007600f801d017928861eb8404943f0b8416f834a8cfb191c2b885830c4e07a433e8282943b0be417e840894370d141738346943315f433d83be8ceb28442c885a70cea1a0c1f183370bea0d1417383be942f0ce406a83b514220eaa50ac26704c60d1a509c54f141a27f405c4a1186720e6c1a24a0f86720ec41ea83aa93fb153c08489fc941b03f407f85649417153c1ee89fc8dd713fc27d830f0dd528262a7823f09ae158a2f3c27f0ae5173632986f481b3153c11381e504b61864445860d116615d40fe85bf043e280c2b28563012e06dc0a283a701b205742f385cc940f12d43214a05845a1592501c22d13ad2806269856093ff0ce41d8834493fb09042b249fb81a20f441d649f9917613ea4fbc22d114527d629185290f2927ce00f801d017527c611a82370b1927be18e85710c9927b60c288c893d70aac21e89e9922e18da4f3c6a3087927962a7822d0b95278e09a81290ea127863c282dc93bf21e44ed49dd8cce1702366c6910d99276e04183b9068927662a785ca93af153c37449d58ac222a41ae492b87620edc32346f18a9e08b412c86ef0dd11bb618a830b08591bae268800e8dd3134c2b146e18b1a18bc14a46d9884a117a216c3d507ba23220a5c183085a052a36bc7690c7e1dd236ac7b705b91b4e04a85748bdf0c3c4644009801217bc0c346d1830a1902365c68307c51b260c085788d7b196c345834b081609ac18482be8b570bec2d582968d6b075427f46b38a4a149c41046b18892111c355c2f505111a5e01d83150b411a4e3e787f70e1e15e2343c3690a620a72342c427049d19f6214824e8c2f0c0c495429f86060a7a14dc30305350a76181829c852f0bec14b429585f60a52149c2fb05250a5e1328296852b099414a429384ca0a4a2f5c6170bd516de30b85b68b3f185c2cf433d8d0e0cf2026c6870099002634380088b3b1a1c2ce46778d0e1a12318c6870c61))) (q (ReplayFast.packedGroup 6 0x133426e81f502b60cec0a285f3034212b42848557082621ee5a88b44867718e445385d5055627245a041f58bc617a4007804d07be0cec43d85d483e3109423782910042082404d815902ae07c40fa87b10f6a2d745a18381168a0f641b18a8f0ce219a433684d90c2a245c31d87430162153c10f80d516be10ec2ea8a9b05512d7e137827710cd2d76212846f04e62b645adcb3f08792d4e3db872b04121e12156c4950a52149c292837503c21524291804301ee2d4c01c814d02a60ab439987270e761cbc39a87230e3e11bc21282910466117c35386ad0d52245c33786f510d61cc41c0872d16af09cc21e486b87b2172c28b835c855b2cf45a38aa5169a0a445ac846f084a21ac22f8b430d4e1ab43548381122e18f433786f5168a26a41ec835d06c6145c133801f016a026c21e8439055a1e0c3be875d04de12cc18a8923119121ae148827308de10944354039807205e25a9c5290a4a0dd40ef816496a304d459a486b88be02ce35386ad10f219bc2fa80b313590dd629284950a92148c021886b07022d44184832706ea054c144844896a3144c5a8851086eb12542a4886b06ea0e04021852916a62cf45a38b43169a2d5c5acc7bf04121e325abc273052211bc21289e90c6a12b44e14b538e4e1cb4399872f0e6a2d4c139829108de109426689e916ab12b42854b538e4e1cb4399872f0e6a09cc148846f084a18d2435c4950a46010c294858b8b16142c28882f106620144435458b96a2144c2c584ef05aa21ac1984b51895213bc2c5c0510072162a5a7c513163614425a6c7c104121e3a5a5c1e5084a055c0c1814f08be16a43534b4986c219bc29044a7899e06142534b478f7608243c44b458f1608243de4b438f0e08243dc4b41816a0d8a59fc66f0d4129fe09a831314fd29ee0418a7a951f0a4404d8a8f08b50bce1798352967b1ecc1048780967711bc21282730b0e1a744a9843d00fe258a59cc14502b5248e11a84dd0ac5010e29389230e5e010c24c85230e7623ac59bcb370e6107ce09883b903e52cde3918b35162f04c438d49238a522c5c4918b30945312644754923962e28a424c89230f712cbe11e89d89453126458b8b2f0a92149c1c587bb14521ef2597c52709321e242a4873f070a0e2c3c3878b02562cba58bcb17166e082424c852911d61e2a59bc20913ea04d40218b358162279411688d2965f0f6459745cd83ca1732597cb35165d174e0a985d2966b0ee439f4b33866e276c3a14b318a461f1a597c4050d161a3433388790cbe02cc4df4b2d85722cae17a828c96531ee40ea876a964f1f040ea8772964b1efc0ea8770964709fc44b4b1f847a275a552c7c704121e5245ec68b0cce197a021c4990a920de41c583850086148c45e82090f761ef43dc87c714531d0c19b809b07b20d7c4ef8668917b010c24c8549070a0e2c1bc852913ea1e1c3c4878b0e7e0cdc1ec83b9025622f2021c0430a461cea159ca290b460f742b241c7884a11ac21c40438a52126438f8549070a1cb41c5873106f21cbc15985250e6a071c0218a958a9e02c20f9caa50809010e1ec83370b961bcc37c866f0cbe07cc325842500850ace129872283ef0f6433388b30cbe07dc2e541c7952a071c39b8b190e45071e24c81cd02fa05dc24c85490566148c29281c6952b148c54a89f504121f1a54ac5250a52148c24c81cd02fa05dc54a820916462c7c3c84b238a522c860ea875c952b073454a85250a4612640be81770f862c7e4cd82b3038f144c28881c7163712a42774a958a4e14a40e6849902ee05540be877d0f76026c47585270f7614943e087bd152a1efc22482b10a912a561ec84d316361ab4354866f0dea2a541af4b1d83ca08f41024b1b884a11ac22e4b1983aa1c7258bc5290a4e1e24104872e962b1264589c03702f90d26133826306912c4601a817c961f1eb411687c4961b14bc29a884516170f6441248c386d6230a54fc74b05b9275614883d9153e145428d89d494b7082c29f823314b5240e404890296130d1c583c51b086d2c161d983d508092c0e189840094a3109c5284b0187660f542004aff8ade189c1404afd819e043c0654afb835e102c202806d0216163257cc5e50b192bde05280c495eb0ca4288406380ce018c2044af3892e144247fc8ff11c52bc624b89b895df1b6c3224aed839a05ea575c6ef146d2ba6148836295cf17f44c34ae58cfe0f92571c2ef05112b86135834e95bf164c37d4add8a3e0d8256dc565119e101256cc09b052226b24fcc9f90ac52b5e3798917086d02ee05d8085810a15ca56ac6e909a627e2569c8b30dd127a621b89e905512b4626987aa959f1a9c43c83429583134c5604acd82360312335c66b08012b2e32b866095930cec1ef84d305222752563c235046e2322562c4d709a22322561c15508c12a96552868c95831ba44588460938b1a444e283428cd719ac1ae497b88d6134c4bd45cf88d6173a4bec4d312f92afe0a688a4957b024c0f64abb841614f255cc26b086d0ea608d83a8951f2a3c1b14ab78626102255ac6e90a2a116a42ec6050c0219bc37a885c956722fc20448bd93b622f42024ab1819a01ec0674aaf917a0d0a554c54b15512ab619b835c8c6b0aa422d888f0c69281e2578a06955702540664aa98a9a232254ec025055928ee28d845a933f0f141a845ef8632) (q (ReplayFast.packedGroup 6 0x1fc41c282bd0a5200943c2809b046602f456f88e48feb01541fe87b70f3e11243ee816b0e562dcc1ec8233118e22a4472416b89320e440b5479f8a4e1fd23b4c79f0ed220244068b738a521e12406c0550ed220241fe85251002134c2a786db116629323b4c6e710fe01543db880d0f0a1e7c3b48b7183aa2dba406c6db11662dc4297880c96e31e7c3db8055140614cc4004b6f8416089c12c4b63890e2d8a5b6c26b05712dae26885e086330c645134b69841a261a574c4771575234e148835c910f234c4eb4805866e0f640f94307812a0d8a02ac88700a90b660a98a8685af029c06542d182de07b202ac307060201544028509101201544028301060e1edc28782d1041e1cac0b8889c85a30c0402a8307100a143c0e6846905ae0b641688ae90a5e203429e86e710fe27d4116825895d30c0402a8307100a143c0e6878515d22d9e520853c96bf089c5124ae9860a0c1c11282330ada2032533c1370b09274e1ec8ae8936307945af497584e6274c2a04973922e2572448c425052222444ae4919889e05920b5c037123101563db880500aa221c40482d705b218fc0b5876891ff11b447f416b92e6055425684690906125c0b588010fba2da43c281ed00fe024429a87f1166e1fd24b9c9b102ce073416b82d905a207b454f8973011a1caa4b9c20f12e9221e40287b716ce1e7a02ac0550ed1219609a8251910e14fa02ac80505ae0b6402a863e80af11b443240558f3e1edc5338801095a015c02a8b67101211b45b487850a5e09441038973029a21925b4c46d0f3e1edc02b8055060a0c1c0f781e50416089c125856d101a153c55d86db0dce1b74306887f122e087412c818f11c52d9e16882d705b22a7c1fe84950a5226c43c28527039a1fd45b2872b15fe1fe40988b3496cb04a44c74a678906299a5b1c16314cd28ee4198a3b1051216619b885896c30f7c2b24b5f847a07f25adc46d0a7512fe25f84e50a1d2d661398b0896a313942b64b4d8aca06e42b04b47809a1afa5a0c4bf088d2cf6119822d0ef5028e2d385bd014517662ec81388bfb17f40ff4b0d844e1eb257fc38f13352bee1e2855681b3082406c4a6786060c1c233467d84c619f21a4c34914cd19d617e867495cf287457d48bb87b222ea570c26316bd1bb617e86ec958b0bfc56245ef85f217ba537c01f14dd272617e89c8942f154c50b442d85fa10b253dc46b14f52b261318afe957315345644a7184ce29c2525c80b149529264018a48949f1d245274697825e1a5a4bec46b12f9297e2a98a5e829707a40a5495d88de2572059c0af0165283e2a68a0e8b57008c2d54a758a522c32517c4c3145d28f63b482dc93eb1e7c16e49df90120b723d6c0b10f59070e0e181c9095518ce1c68a748b170ce42c186330c8e0a4c51e43fd8a461f1c4fa83fd04122b84291858b1036149c413809b066e149441f8ab902a620e45ae87ed09321d6c0418129017223ac2e189df106119564c386070ca92ae64fa83fd0a46149c413852915712b86291852913ea149c41383fd029a2ae60f6807f013602bc3ad87c701661ebc09481e5044e2b9c05c48d580f603321fec5230e76162c40d8527104e149441f83fd15722b840a688d5093220e42a387ec95c32ae41fe85230a4e209c2c5881b0a4a20fc0f6807f15c12cde2128337052209cc22f8acb95960d1a570c46911aa126424a88390fda210c21288ef13292ae61fe8548954b00dc489454785220cdc212846f04e610f434c86a10cce18f4331836105560d1c04a802500fe032a1fec5230e76162c40d8527104e149441f854707220e3c3f6883105220ff40f6807f01821d6c358883912ae196c44787ed069a05e441c81550be50ff62918525107e149c413873b07221fb4148838f1062162c40d8337029a054c41c842508de09cc21e86990d42199c31e866307f92a4604d8a908b17148c3ad8a9b1062149c41389f50ef21f1c3d781310b16266c42181d5131e1cec479c09303da054c479458b8a46149c41389f50a4a14a42a3838507121cec4c781cd03aa162c42148f391e60bca54dc381151f0f242e44a3b8fca112440f492d884a11bc21c487b88e60a4436cc667111e28ec1b046a9895a2ae2324c6a90dea275a059c0390a46010c59e8aa50c9214945a6834d16b202cc5a284490a4e2d1a059c47309a6149c5a3897d05221ab431e866f01662d0c1e4838115c20a4421284730c6a0aac18480b506c60f44355c3c9083502ce13980b2889311cc26989d4869b123c46a815310c21124223834d0d5519ae04189568c931e4410487c28bf31cfc10487428be711bc36c443b830a19221bac315026e102a19dc31508110ab623784250bf107d618a82ae83e307e422f4039892a148c021854906ea07340f085290a4a149c5a9891f01ee0ab40108155007205340a981f10e4e1cec39787350e461c7c3998291046605640fc815708de10940fa833b07021cb45ad89ac86772cdc39741f58e4a1ca4135827304ee1cb42b983810122168c3988355062a0f6409b83af0cd6145c56d41f1892a149c2928549167a2d1c5528b4d16b207c43be875d03ea09cc5a1838110f507d62928b4d16b210942378527168e0a44496845b09b207d425d843b0d461a842fb863d034e0b9415441f5892a1df43bf87830a4a2d345ac846f0a4e2d1c14880210a92) (ReplayFast.packedGroup 6 0x2e8e13c89a105d611025d0c14d0879194e0348652973f13340aa846694ef0d6429f86db0cce22cc5bc8b7b0b960bec14a854b0a9a29dc31683b7001d2e763b882730ec92e6e2a78a5a972f09cc48e4b9183aa24ca5c2c2d716c300dc568c09314d707b40a982f280b729ac019805b011a029c03e80c9021a0502565c63b0dc529ae02d82d69383054c24686b085af023416b421188ea0a4429d82110db52306460877292bf05342a343078e9a2e145bd42118cce0c1c10848c18eda1d9422487748f6f0f143db47fd85c2213c464465380da1022305c30908150b961ea8a22822b194c308405b8a660454418883f0a6a209c02d808d0712206c19b83910fda07b40a68153107211bc4af869e80b702340538115108a14cc41f85351062182c1c3881b006e0a84413880b0fb2031408d875b077207b40a681530ef220e403e846d01a2043429d81410dce1b74372805b0bae245c34880f111c6102c42782e5096e12cc4f7460b908a209c418880b0fb21fb41c984750522024c0f6814d02a61de441c84250a761b6c36e8667111e245c4d482ad08b610f447181b704de12dc259800f05d31ae427041f3866e09cc565897c822b14a4053808d03e614cc3de811506f620741c38811066e20bc150870f0fee20ac0f6814d02a61dbc414846d0a761b6c36e88b3122e238c48e82e9096609fc3d2854f045a2d8433e4115905e20ac3f184750a6a20741c98291012607b40a68153105201f429d86db0dba223c48b85f3123a05541358207129a04522c0c25b04b201a40e785d888a715cc2f1815a842322cc3fe41f3814e07cc3e285330f8214d43dd83d9118202341c387b9066e00dc1ec81ef015e031408d874307721014345868f08a6199c457865f0a7e041c108809f0b02182a460c7bb0f8a1ecc1c9847505222e64049853b03da1b6c0a98667111e1efc1ae85f30a2e05543fc85648b6f21843df41f3814e07ca286c6910dc907ce29981f30a1a23a446d83d90eb222d434588b313ca1eb2286c83d0fd614d4412839307b20a44049807d01a22c3c3d689d90a9e1bec37c86150cde29ac10f41f38a6614d42db838703e6205441083d90f5227945cd875483e700dc1c385330a6a0a7c0f983d9101e27041168ad10e9e04c41dc850d0a7611b444f881e8a1b08b42a786db0dce1b94459887f0d22280c2b1825d0816208c26681cd061205f428682b902a62caa0f9c387172e14ec23688c1172207cc44f881283e707cc5cdc8cf11692e4644f875283e70cdc5ba89e503e62e6c3d348c191821e8c5c8868a9737054c4b24b978db61b94459869111822dd44f288b50f41230640788b50e9d16de29a8533015e0e4c19f809303da05340a988c117362e5c17e83d507b21f343f0876d103e1d3c03e813101a214ec37386dd0bae245c48e892d04d609bc13b84b306aa191c1d785b7011603ba5cdc8210a761b6c45989e50f512e5e29985350726024c0f68153118214ec29a8393012607b40a986db0cce223c4598b97044a08b410387a30f361e9c0aa82ac918323043f3847b1065230623a846d11811ff6333888f06ba145c28d85650ffa117a5ccc47512912e5e2b2854f0f361e8c148886a972322cc5c84b958cbe26cc29f4acd80fe2b32568c4690a761b6c459849715a20f644e08a031045226e44d820695a311a424b853b0db622cc2b285670a9e2b42229c68b0d1e199c45988af06ba159c229853a9727064c21c4b918a9e281234fc42504e61a7c21e494992921bd25c7c53f0bf62dd25c6c30b08012e2e3ac83890e992e264128389101d2e1e13282670f9a0f641ae4b858eaa0a443a34b8393ca1e9a5c0c6db0a750cee097833a96ff047c096858c8c6318c42f44b7d846e2a025bdc3d915591b8617d86e096f322cc333826510d61f325bbc01f004626b43864a778dca1a4436d88b30cce0f642e5886b134210042a5854d052a0b7c53b4b758e9e27943a04b738db6271e45989e492a709cc48b8879138e254a5b1c12508092d4e1ec89d91152197a4e2c3370de61be443c866f13892bd65128adf8dde2792567c2ab0baa00ba559c07f01892a2e05480ca8157032406780ab0066016253dc22f03a20962518c50900f301e4285491f844a13341e8856c9237125c57a444b8986112a475c3cd05b92396472883508f61fa2472c47d08ee1f9244dc15f00b121761e584c90aad203619689b8890313a4240850890131f0c2608a30900302543fec1550ff3089410347f1895a155a3eec0d511911ede1e686d48f3f04d4559825a8f0b1a241f3405580aa247a16ec05505b91da602a891a848f0154123474b80aa226a02cc05500b11cae1e283cd13bd1aae545834e860b01cc03c817a86070db44254301850e0d5a170c40505c210220b5c3c5079a2a7a02ac0550ed205ac404853f0a76273c23e88010fba2d8c3c2820b0f6d05ae180830506061fe40b587f107021aaa0b5c52510021e7c18187f90e9601541fe84d302d61cac3db88eb0a521f743c28b53052211cc1198ad90ce219b43038657130e147422d474b82d61cac02a848f09321ff43ee8a7b0e9505ae1fe805506020c141c7816b1286149420d87dd091e20041d783c905221ff43f8897b04e60cdc56743038606149440047f587b22172181c79f0f6e0ff402a8303060211243ee849902d61cac02181350fea)))) (q (q (ReplayFast.packedGroup 6 0x1ec4383830513361f0c29287c10e86134c3cb87610a9e08f40f286e90df61bcc37c861510f21a442df821f0302060c0c280d301aa17bc1dc88d1081604bc06f842d0b1a0d2c13d8576860b0c1c0028a8706fa0e443dd87b307b21d0c3cb83b9175227144ec42ef806e12644c982bd05de059619a805102ca0c12183ca870466001418381310692266c292852717720f64058876d104620840ea88868c0307541ffc4b715a90d26119813107720df41c88bb907b202c43b6870d0f9a1f842a781e50d660d3440f8b3b0c221a3c37a85bf0816248c3094307950e08cc0028307133614941a4874f0eae1d5439e81d5089202c459a874716a6046c01b8aaa8693149c002430786fa0e443a78b750df219bc2928306862311e425b83130d690ace293874e800b00143dc8a871032082c119874d014324c45124005800a2a1c02d82b30f8a1d0c1dc87970a9e08f405083d916a6276456d8095138a046c4da87b281431e5c0f2823d0ec21d0c1dc87bb01421b6c29d846906221ecc01b83ff02aa0d241028095019a032c08d807f0d790d26234854f07721c1c3d887b50bfe180c300860f0dea087c2df8a0b0ac603540c0818506921efc23b846d0c822ef401f845584f212ec2d7434982a605f40de891906910ffe01b846911b21efc489846d13990c46234847b08fa1efc2e987c281431eec0f2823d0a9e1c1c3d887b5015e222c30688b314be087c2df8a0b0ac606040c1818506221a343478879115e14ec1ff8b1d014216e42b9800f010e09ec48743ff88aa0d2629887c08623282c3dd823d0a9e0ee438387b10f6a02bc1a48b1d014216e42de800f0b4e0c4451343498aca1c1c3d887b502aa0d243d980370a621f0437487c3092e05ec0bc805503d62bf21a4c3b90dda102c09780df009a0d242f4887911320572159c005150e0acc105875907fe1eb2428c1eb151518162b285a587a21a1a1ffc54f077204c41198adb07a20f643438824856708cc05782b3100e1f5c38b87590f5a1ddc09881e515ea289430c861f111618344598a5f0aea16fc50581810306061405085b90b7a003c2b985a7007e0c4400081d30b490ace119825107fe046c0988095019a2e3c01b82b2887f0f745b14005950e00143dc870b0f962064119820b0e9a1e843b581310a9e079457a8a25101e186430e862106f6222c30688b3115e1a443ef89b10b7e15942b18545160a06dc0c2845508fa19043768850800b2a1c00287c50e860ee43cb8605087e1d82302c23d0a9e1f141c987bb006e0f6419b860516a614fc0fb8adb012a196c08d8ab30689181619b86db0dba1b9433388790d22197c1a28405012a2b3221fc37b0f661d0c1dc8797047a079444f87bf04e611ec29d86db0dba183443c891712a616fc1a18195160d030623d853a800b2a1c11988bf04161ddc3ac813107721eb42a7800516162b6a002c7ad03ca153c3ac83b902621c5c3eb8233015e0dec3f586951082227c41b8273155e0f7400280c1087e05543028b1d135e097430c86210c1a24aa4d7c717100e07340e981cf02fa163424185bb107a2edc21283430a43198c29046058bfe1814307892b8d2216fc20581810c270614376443f8fd605d40bc81cd0906097441e8b3b0c3900160a681eb015201f4068821f0c22184c30685870d3a001430c834301e2097428d819b087d1a560ea869512cd22fe543823312560e4c15089af11b60f643ac8a25117e22d24d7c2330a7e1b9c43f89af144a1d3a4d7c53f0db622cc333888b04660f6453b8b7b0ace163c22c81fc92572a1c11980af06f60acc40387170fd61d641dc8a250c32186c310888b116621e434888b506ea0f7444f883704e60d0c28f851703fa26bc0ff42b386b208cc05782b307ff14fc36d888b046615d412881310e810ace12881310e820acc1ff8b9a856708cc29f86db11662ed44458ba70dca1a4436e8879148e29645e2892b03fa147c0f38343068a005c1594bc58dca1a44373887f026e0dd412f81d30ec924ae5da892b068a145c4d7cbb70ac616f40db85a692572ed405085b90b7a16cc2d38089036e005c4d742b38b0615ec2b985bd0142011c0208a590566152c4954bb585fe0bf42b34a8780b61df43c38a870e7e02c459e8bc513361e4459083b90262097430c88b314be282c5da4bc586fa2ee41ec8788950f016c3be8787150e1cfc59e877b02620ee42a78adb07a20f643c48687811a02a406580370d0d2a1e02d875d00b61e4c3be877f0e061cfc09883b9167a1dec2a78adb07b21e241bd8781150e1e3423d82730a761b6c37386dd0dca22cc43f89170d22158c12e88d70816073c3764a878e7e04c40a98bc504ba18843488967150e1e425e2c153039a07543c8848d02fa030606081ec97870a6c2334a89951215925e0c91d0f812efe1ec820b046614fc52d86db0dca146428b854b0a9a222c33388b30d2207f442b835d0ace10240db8459177b17bc26f86410d820c442c24bbb944a1bbc4eb4bb9877204c454a8ada976f0cdc0504aaf95b6101428b8aae976b153c3bf870304ba186431088b30d22158c50484d10bde102a51ac4c114692ece0d681b114e607f25d8c13703a6097a5d7c54f0f592eb62dc80a09757019c20548eb878a23aa072c0e506852ea611e879694cf049453349af935e158a5d3c01f0042080a5d2c5bb0141) (q (ReplayFast.packedGroup 6 0x182c28740138c26004c18284310d6a17e42948b448bf3020c09485290f16096c30e85c50a4e17e233bc3e30cee17a2387c6f1016117e653c881c8863004c3a843058026184c417820f0a7e1b9c43f875113ee1e92172ca191315004e3098005026a0c14058854f045a10c404183b915b60bf41ea83d905ca02cc0098039008614943ba87650ee6259c46786e885cb0ee4041822d05c910c621885290bf110c6058822d026a096c30c88b30a4e2dd2182c613026a0c141dc84310412083c3c98b0f0f5a153c53a8ada88630c140418431045a2cf440286958a6a1e8a218c3b901060b9609a82e4860b04d43ac8741041e08b41284013860a004c29a8822860b153c09a83b90862075434a825d0c32186c30e8621116623dc43c85c50d22282407a834b061e00f401d8263060a225c00f80b685cb289438786210d2204d421882e48e1f187431085c50d222eac05f443187ba10fc56d868d10f2262a172c40b05ca186430d861d116621e42e2801d176a02fc1a5898b143e098c153830508611af62c988790d2202fc35e834a88630c74327864d001e16442a584da80270ee4041813509e200e412d861b0c3a188447b88790b8a1a4407a834b002610c235ec0110861184e00286130d7a1ce435a87310072010c39b871b0e4e04c41dc86950e391af630980050e62082c38f87210a9e08b438d813107722b6c1ec85350e5d184e00287310d7a1ad430946bd800a1ce400283a1000a1cc458b82508d6b08b405846138e362ee41ec85270e5d180e58c82588c0306d422e459f89a2190a218c34b081602fc0338a1f054e0c7401883938b3e1942182c563060a15921bec19b01d90cee47b803b01d90c3e1db830f08150c161ee8ac484e32bf402a4005800a0ff4002805b0f2a1f1c41888450323082c3ad87af02cb089c050414982362ac2002c00500b605240c88165105d064602d80050f161e940f287bd0292024c119820b03222d8406780cb0236025446241918416024c3b787510f4a08cc1b8838705361f8c0c8882b04e220b45b8847d0c4509c62a784830a7e1b6c44588b313622e7c2b14191841607942a782330e1e1f3c3fb84750a8a1b6c373888b0c1a22cc43f89b10aea16fc10f80f91246158c12c825b02ae02542528191031e035406f81d30236031434988c9004a09c400d42ef89a6223c4598ab4829300143de805b0f1608cc19d81491336185c416852510560bbc3f18473113e1e94414854f0c021dba0a4c00510221ef402d878b046620bc10587a502920df401b853f0db61b9c445887f136209640aa8aec82931e2c3d281e50a9e082c119870f0f9e1fdc29f86db0dba222c4598879122e0c144d88a5b0ac60d6419b815507be13340db829b0c96115c0a484a11056057423385e308d2003c2b98431143600545d1437d88d2121c24b8abb105620b436d88b314050cee00287bd00b61e2c19d837d072220743d28751113e20a43f18811066e153c0f28603072607c6148846f084a192c5a486a703e1180e0f2854f10220cdc3f182330e1e1f3c3fb834d105209cc292882b052211bc21286cf0c960fde5a480870bfe18dc04e85d511c10e4e292882a8677001440887bd00b61e2c417820b0a7e1b6c37386dd111622cc43f833b06b20cdc1c9808d006e08cc3d2854f03ca26c42ba85630c96055404a8457018a20ac08d848715da097a19dc0050f7a016c3d283058f16082c29f86e710fe1b6c459888b04661c3c3fb80af0a9e26c42ba856313fa06dc3a8825b174a2dfa002c005060a024c02d877d0e861e5c3b0823d03ca0cec1fb899f06a21eec1d783cd0daa12741ec854f0e0e1ec43da89d90df61be456d86150d22046c090812f043e16fc20080cf01aa060401b88c906161eca19dc54f0e0e1ec43da8371070e1eec3d983d913b21bec37c86150d22087c2df833b01a603540c081850ffa23240708b8c8b4b11ec46b4349852211fc41e4305800a016c1828165871214944cd861702ca2b4219ac54f144a2bd430c882115a6208a182c00500b60cd41a4823307ee169410588070fae1c5c41287590f5a0f64098854f03ca27943bb86fb0df221fc30a869104ba16fc10f81d3039e0c122d2c005066a0fdc02d834904661694301882515ea1eb2301c233014116965c7875887ef024c1a883c50b4a1a1c08983f68bdf1d642e9c20b04a116960498b61019d0d26049873f167a1dec098854f06921e241ec8adb075e0d421a4c09306a20ebc3bd854f0e7e04c459e85a515b50cd6002833f00b60dc41c3833504660d241ec85d3026217bc10588070fae1c5c3f587770f5a153c0f289e515b61bec37c83bb076621fc30a869104ba087c2df833b039e034c4f645ef826208cc57a825b0c32222c4598b79174e2ed45df87ac8ba7016c0028371070e0cd419f8b8b04162e3a1a4cb890fc2082c3a7813104b61874457854508d211ec23e881f0ba6208a19ac7930f121e041ec873f0ef604c44f286f90dea2e6434888af0f1e2adc3c8830701821e32183c4830ba505961c480370932264c15e828502c909ee145834e800b2a1c13d87b904660014183899b102e149440a874d01622ca40988886860f08cc3f787cb0e160df440783d90e9a02c43b581310a9e07944f28b350df61be40e981cf0c2a1a442df821f060b061406987fc84f7001454383070f6a) (ReplayFast.packedGroup 6 0x7942a787770eb220dc38b87d7002611e40ea84b713f2133427a830d04ba046c44e81eb019e03240b9816901522f0a186c54f13f2186430f860d1166196410f856509fe03540828317061a2b1227ac27306ee185c19b89cd12da2562257c11b0e9609740b08aec82fb004c19f84af05aa13d40a9817d138113d625782d50906004c19f878d09ea1f741c68037065218cc595808d04e2144a0bec037071a120c0be817900aa22fc57e44f58f261dfc3c1870308f609cc29d86dd0e7e289c2988616895f004c35887dd071a00dc25788d9096b05843a588bf019d12be35887dd09e20cfc3c9877f0f061c0c009878d10921cfc3bd854f12ce185c4d289450db61b9c25784b5116621fc2b18565141213d44e4812d04b9259e01b8487071a0a6448949458a9e0cdc4d286db0dba18344598879122e158c2b286c309a20f7c13c827f0cf91ac619f87930efe1e0c381844f05421cfc3bd89450f1a11fe0a9847f0d61251623e853b0db622cc2a7856314121b9431e86dd122e21e4373887f0c1a09cc51386c309ea13cc12e82a9141a04b42d546c3886e2c2428e851b01ca087a302c52503e10cae38f820b0a4a1ce20f8c2131132259c19581f10f1e082c41e41f1913e1b0c16a80130ab20cfc0f8828d0fb90b56420820b0f210a3601b8497065218cc595828d05aa07020f8c0130ab20cfc4a2820b106e11145d787ad0eee07944b981f10c2e181413984250df61bcc30a89170b7e29de4ae8195087925ce1bb861703e30cdc0f849458e061e0c3bf87930f1a1cfc23a853b0ef61b6c36e854f116621e448b8563172e257426c814d03da1d7403f814f02a212ec50b88668d871b0c3ee803712e623640a98491128925ce53b820b106e11ac4b94a7789a613c43c9878d10921dec4eb86f70cb223543ae47dd8f02082c3f546c389a611cc361820b0fae1c5c40387ad0eb2153c4eb81e50eee1bec37b81d510fe185432c84fb04ba156c2df821f096212e408f81810fb925ce3bb81d5096e2ebc56a46c38f261dec2a789ec8c2f209410587888657259c109889900262bfc1c7833f0d8606f40f187e712e61fa20f1c499006e185c48941bd95fe0e3c0a9848f14f22c5430b803711b206f415e832b03c525ce36180130a4e17361c7833f053e250c19b89730f021f943cd84250a9e17344eb497389322a924a1c7e10932250a361c01315fe0cfc15085270d860cdc53c89730e261f4c41d883308f209cc3aa8773164e12dc4e684370882295428a814d13f207b426b807f12aa196c3328661116621fc32c85650ab613fc18689c892e70cfc00982a114f22bfc4b9879100262bfc1c78539106a09cc2a3814d03da1eb4529c07f0a9e0794367497385420cfc53c8a9508e60a443748a530dee1e3432b897c8d8b235425b89730d891b0e1508aff0a720cfc411882108e629e453b86c311662a1e4eb87ac94f3054c24786b094ef208c269881f11aa1db24b3c21311321c7c39a820b0e7200e402187370e4e11cc293872f0522259c529c6e915821be40fc866f135923560ea8aa6888b20f4150846908de11cc41b8841098a111414482d5064e0702222c48d098a11122e8c3e107be2352109c5d10426294c53ac533002626bc3f3497792ee1b9a52dc5251049294e44f8a190a6a14cc38987ff0fa620cc410827308f614ec3aa86dd144f21e448b83370bea0d0c03f8087077a0ed40f68a51174128662948a0b8a6620f24e6c6a30d4221fc331825d068e03a41a142138ba222642948213113e27324f6c6e90bf6273a4e6c013136a14d44e2854f135e1e6a4e2c013135e18263e487090fca1f843a3876508da0cdc29d86db0dce1b74459887f10f2158c491856509b2156c4e485b9877a09e41a1455b825a2712109c5d11132084c29a889f013f11d429d86db111e199c0f78b770c120844148809f0a2a156c22d409f87c20f7c148833708ea14ec36d866706c222cc5da86e50c7a1b7448b856312461364148889d08ea05345cb87d10b72027a4e2c1d304b9182623a853b0db6199c5bb88b3176a1b7448b86e710fe207c3e687a304e624744ae874f0eda153c0a8814f0332248c2bb8b7f04b9084e29485d103de084c30487590a6a209444f85bd906e09cc2378425100e1f5c19b8291011a07b40a6843d0d3e1a641de83b5111e294c00745b98b7216f400785a704da1752476c49711d926d63f589af871a00dc16b499384ca09a422d4953866e234a2e8c5d1125714cc39a45d18a5224ac39b85d105b21cca2e8c0130a521ce4495873711321c742e887270652125c236853b0db622cc4a984ad0a1213342b189678a9e1c824a9c73908da14ec36e891710f21b6c45984250e3a1ca439286fd113210e421b814d02a2053c13c860b03da153c03f85630aee1c6c50b84d90c8525265b684368ba311b4139853b0db61b743068879122e24744ae814d032a182c0f685bf00fe1742495c739113211c4305894913ad235600785b9013d234614884d308e62ae427e84fb08b60b8c18b842b1191233e2378b36917f05843a588d491332cf41168013117e1c8411281eb014e081c0b4815f113122fe116889d0e4122663a580c4900b278c12d47f78266168a3e7c535104915e60e781d30af1184e4678ab68c171c8410787ac8027156400940a3803e028a2fcc8a90b1d10c624b8508860b))) (q (ReplayFast.packedGroup 6 0x82441e816f0f590b8e44588b314e6261a0c3c0b10eb202d40b680b1030e1ddc0ea812904be18644598a871415061e11687ac82db02d40c3816d0c3a22bc29f80b10eb105b60c3801307f60b8c05880b50e921d6437f853f0e821b6c2a788b302d911fe07d8a0d0a3207fa0c3c0b5030e24c423f82e3016a096412d8a7b03aa1d7c23f818705c602d44b7888b0c1a22cc5d38bb516fe1794501816783ca153c0b389b088ff061c27582e3016a11fc373887f164209620c3c4eb05c602c405a87930f5a1c5c3eb880703ca153c32e86190c36222c30688b311ee26c410e821f1412280c2b18145094a03540ae85e30bca23f42b9800f16fe061c01e83bd010e03d2275c4eb0c32187445988af08fe1eb45018a1889d713ac17180b504b2075432e869f08d211c423e84f48d3f02d429e86db116607543af8a030a661dca32ec0b505c609640ea80b10eed05b6504856504b60964034816c89d70b8c275458b866e162a015c08100551956237869e8c2f11ec4ba44a78962129a15dc4870575183e50e87fc839711bc0e54605974e2382015c2770055180e17f8bbc866b08b419a41e38722078a134c26914a117362378890894f15442534579845a2bd215dc37b0575151e01186e089eb073459389a30ec913ae05880b50e7214fc373887f0c050b8e17184b5845a1d02171c233045a0b8c3bd447f816a14fa171c473046e08d411680b500260fec3ce87990e0a14d4299875f0f461ea40ea853f08e224bc36d86e3025a223c32c85910c9a134c46884fb09fa0b8c18d447381622c3a1fbc1d9025a0982197c517065d0d9653681fe865f286c55443178252020c05c430d8dd2109456b42e58a96153428b82e4816302c40b48012849b26341a6416f82de280a0b4ca29069902c605a8013067e02c42928833049a20d457f85290e66149c3c6881f053e026c0b483170fc9093605880b5164a1c3a0b4c49506c902c600980b502d20934058852915fe149435987350f1e026c3aa8129010619744aa424d8a4a28a43f341f38252020c44140b184e602d4292883b08f2149435a8b270ee612dc058854f04b2186430d860d10f2245c361875482d3004c05a816903e6149c197830d04990d961c58329056b24dc15a430d8a52266c1c5878101361d1c094808301721704445830c865f09cc2378529084a02d4197833701622cf42a783650f061c0c3bf873f0eba04a4041802b132a233c4aa86cf095a19940a3855710fe175c1d7825714c215e21b2c1e50ca90cbe139846f0a4e14a421280b50fe61f343c4876d046602c42a781e5039617fc2e181ff03fa055c0ac874f0252020c01580bf005a26220f9c527002614a40f98a290f021fa4269846b152a08cc2b186f70cb223543b2424d94521f820f9c529016a09340f9809b062f2b643388607061b15d405841f38f221cfc04181f285572e840f6424d9046134c1864169884a004c05a85291452149c0b48aff0dfa1c94394871f0e5e1c9c1d0833708de09cc14880b10e3a1c6c2a781e503960fdc3674169802628a4294833f062e05a4126823305550cae256895c8557113c39385cd0fd1093638f82ab0f0105a6009852904e60a44126832b0e6e0e3c0b48546865708cc139846f084a02d426982ef0c6a186434c893b09ee2572126c79109a609343ae43178e5e208c2698943061b09343b642d582461fda155c38b03c5093623986c4840f1ba4458897c83e3132451e41e787c216320bec58d111617944c3820303ce05720b7c8ab0ae905b607f85d882cf08740afc14502b904661318269086d02d600980c9041e08240f88793016a1fac126807b8eb204a4299875901062c3c194849705b22ebc0578559067e01ec0f68119135614d414f8937057200940b785110a262d3c266855500a6072444d813f012a28b405b83d10b8222cc2b4411982be059c5a7407b85b220dc41e84250eb2020c3d68b0f067e0ca424b8baf0eee201c38b87d70ab207ac109805300f614d4412829f066e2d3c49b82b902da081c08c8111145a0ebc1e583c30aaa26fc16e85090cb6199424e84cd1166093c2eb856903d203d41ef817c849b07c4064820f04121e4c1268840816b032410781f104121e4c00982d510820b6441b87590a66020c1398559067e20f42228535104a0a444aa865b0cc2199c31d89ad016a0aaa015c03d02a200ac00d89e685ab083c1048793049b1ddc0ea80af0a6620f43ac81290c1608b44434213892e0154109815f02ed084e24b8055162201620f8c0c90a5202ca0e5c273084a183c48b8a77043906361e5855682fb00f401f886682d305340f68a530161039601c87368193226410981f106561814009833f019211fc0b488d8819305f410587170fae004c19f88370eb21eb43bb854f03ca03943ee838d090e00dc0b4817902f6053448981eb10a2073414780c90196033c52d81a903be025425783371082186430d84b70cce093c2f881a706ca109c01f803b139105a601b838d096903962ac824d00260c3416a848301ca22740f580c902c213ac0ef81cb0a1613040c640c98e96033c0648033014a0162072c013061a0b540be820b106e09cc15087ad03ca153c3ac83770536185c19b889d03d605a426685630df61bcc30a8879043e03944aa416989060cbc233816102d21d2c57b8058861b0a840be820b0f5a) (q (ReplayFast.packedGroup 6 0xfc24e82ce80f7010c0b68841005a01ec02d40d98922054c49040b581360f6414b40b1869e0a1416e40438a4e010a04cc4d311a9010e058802d00b602bc02187ad01320d2440782b3070a266c29283348133016c04c89e30f5a14a4058802d015e010c40e88110f161dbc1c2898f1336075434f40a388d60c3204cca9b005a016c3d6898d0a5202cc058876b0a4a205c0ea86f1102900b602d80d9005a20bc04c8b0f0f5a1d6405a80a30a6220f45dd820682cf153c06983dd0b1e087a05ac0d90eb21ddc3d68b0f00b61fac016882f026a026440387170fae20dc05a8a250c32187430f86210c7219643488b05062214d43c9854f1166158c2b2888b03e626c4237892308b213640ab8484816b026406c805b0147082429a8792805b036404c8489005a03640b68206805b03643ac87770f5a2c3c04c80b507fe016c451861d0b8a186c43c86191166183406c88370252153c04c83590fd6201c38b87d7103209cc0418317017e0d1c016851f043a087c0e589fd02ce060405140b58132036405a848990320ffe1e485d0869308b433b420785b2210204cc05b01b21d6409483ff0f5a153c1168099053620943f5825b0c3222cc1a482d90f262104299820687ff026406c80b511722062103c6e91079026606c88370fd6016c41287170fae081c4178135161e1eb43bb875913ca15e437d86f9041221fc33786910f26156c12e81cf14320f64237829113aa0d8c26c80990c1d0a5e3fa89870bf21222103c297040e0f240488355133a0a2a103c7ad01b2210406c822d0fd6153c41b8825040e016c3bb875903aa2d9450c8792852f1eb411680d9106e1fac02d8825103202d43ac808312aa199443f88a281b3149c30988b900b6184c54d86b5015e036401c85290a4a1eb41ff87e1052e1f8a1ffc3ff0b3e08ec2bc873e8b3f153c3f987cd0e1a207c3c488210eda07942378a370c321874445860d116618e44d885bf124615942b18157030a0f5422c84858dda2b8415443ff903a1e2c41582910712186440240d980b6184c54d86b501b21fa44118835105a0f6409a87ad0a9e279456d86f3075e245c04881ed06aa0534135852510761094237843c81b3184c54d86b500b61eb406c87e10fc6279409a86fb10fe1d940ea825c852f02cc11d878081b32a6c14d85fd01660ffc227848501b215e414b881e81b304d406c873e852f0c4c09a854f0af2228c3f987cd0e1a1e243cf86190c4219741ea88b30d220a5c2b188530c5e167a242c485016620743c581010c32228c3a845fd8a660ffe2a78a3b0bfa11e425b81d507fe29fc415465d83ca11e4189854f1146186430e879f11161834459863907aa26c42df8563055205142688ae08c271ad402d85270a4a1974058880f102a0a44309820907121864451874c8d631f7c0b687e88d3f208c41685790ead19de57589e48cbb02c43ef46138a521e1a2fec8c10edd0d261c4834907120404148883c8ba30dac2e445bd8b22193418f45898856116a039c07306650e2604d888b0cce0e2227ac8b31116153c544857487132b744c342e38466026c45d41bd812229aa080c09b11160b8c5cf820281cb183444788b3043a0ab44918b3880b704042ac80e500b6206445b800480b7039402d8169871223ca02dc10101ca016c2ac87870466001457f81bd0a4a205c409881508d61eb43b58b290a9e0ffa072c05b02021cb439c871f04660394292873513361cdc38d87210a9e05a43988527066a1cbc02184f482d305a451485270e661c9c103872e81cb0e041b783850e621cbc39383d90e3604c4390857913ca184c072405b820215642c4852910322e141c1805a8b1314a439c44f588921c9a275c5350e19128623a846d0fc911ce29a809f1389008e011802108bd059e0f285bf0306060430c861d111615d40b385e30bd215cc0268087007a054413f80010b11061e5db824e820302c423981010f26061c058801302da1eb40f287770eb22ebc403871707f602d4222c1f30c32156c12d8259023e073c2c2804d0d121b042f481150df6181c30a8166822b158c2b284df059a129425083e30b7e0cdc08a41f383ca222c30688b3136216fc2b181b7094a059c26f85eb0d81061e058801302da21043d681e50eee1d645d788070e2e1ce405a8559067e113c16c828d106e1fac21281cb08de09cc30d85ff0de6096c12c8575124628345bf85bb176e093c34c895d033210f20b7c037071a23b2080c0b108e61eb408087590eee14d4058883d0a9e1ce40f7816d1082004c2ac833f104a26d416c844502de1594454895282df02c441b827305220cdc2a788070fae1ce41f0816f0c32186c306866710f2245c36189ad06860bac25985d082df02c44038717016a09642ad81cf0b7a168a080c44f1431028e08080a282db05bc0b6820f0a7e061c373887f096a211c39e418782de05b4107853f0dce21fc09489f712a21d7a0b7c0b10eb207cc227816f06b2061c058879300260fec119816d04121eb40f2854f11461864445860d116628e410f8a090aca035433b816683e702c43ac8187016220f43c9823302da08243d68a030dde228a0e8c1d50eed05f610485fd062d05be0c380b10f26201c38b882502de113c3ac816d01360cdc11982090252020c0f9831713ba07640e885c107c205f20b7c18701621e4c0b688250136) (ReplayFast.packedGroup 6 0x96400986db1166096c034812307f61cf40e78bb50dba21e430682d50ce6052404282c305960efc5234085810a1d040bfc1e9030616fa0a4cbb5142a052200ec02d041e14fc36e891710f21b9c2c9887f02da04a404189f704b6098400e80bf142a1eac3ce8237046a2cf403282d90a6614d443187a70f521e8c0bf846d144d05fe03281dd1645052617286750ac904e6072889f019103a61e18a3281cb03240b682d90e6d032604f874d013e1cb40bf81cb0ed6204c0648115102e15643d0854f01ca1e1c07487df092e0aac30c81f3089e0a32074c1e50a9e0454016847b0a7a1b6c37386dd0c1a07cc43f89170b7e09640c78193125903963d0854f005a1c2c3f781ef0a6a203c299881508da26bc29e87df0db61b9c07288b310fe03a41084115805a11dc0ea8b6681931c2c3f7802d04161e1c29a876b101e1e842a78533102a03244d786db0dce1f7c459887f01ca1594074c9230ab617940f340e59166223c49180e5055a07a40ad40c9805a082c3c380c1135e1f7a04fc0e90ea603a43b880e9039605fc01680c90e66027c3c6816d106a1fec38883fb0ab21e9c158844f022a0a3432287e4822b07942a780c90db61b9c44588b310fe096412d81cf023e2dfc2dd85751362158c22b818681d303a408a817f005a03240e583fb029214fc064816d0db61b9c44588b310fe2e9c5da825904b601a409c847f0a32269c2ec414981d204540bf802d0192072c1fd853f0db6222c4598ba7176a1b6c373888b116621fc12d847f0b0103a608a817f005a03240b680e90a7e1b6c373888b116621fc14240e9829204540bf809f03a203240e583fb01d2081c14b82b285570ca41554297805a15641468931092e0ca401b8259095e073414b42b381921f6c384879b056305b42a781e50889081e016846d0a7a1b9c43f825904b6156c0e681cf0236047c158802d08da14f436d88b3176a222c5d386dd122e113c3e4829d040e159430483d106ee0da4369879a81d300b4064816d08f614f452086db0dce1b74372888b116621fc43c89170c7a2e9c5da80e88557096412d81cd02360a5e49383c3137105260b6877502fe027c0e880c903960fec14b86b1006e0e34016853f0dce21fc0a4825a852f05b44018715005a032423d853d14821b9c36e86e510fe21e448b863d01d3096c0748296827301a42b18a0d036204e2142cbb5174e096412d812d023e2ecc43142078a2a2aa413c84bb086d04560bf809f03a203240e5873f005a1dec2a7811514ba158a08ac16d0f2200b4266811508d211ec3c08329006e14245958632822b1dec2a7875d02da1e443bf87030f0600b41fd85590a7a1b6c37386dd116621fc48b855b04b2096c0d8811f0b4e01342d186830d7e081c26f811511ae07a42f34207889e0774146878083a31c7c01680c902da14fc36e89170dce21fc36d860d0e421c742a781e503e616fc212846d04b2063c5c9409f8ab200b40e581d1040e05b441a817f0a6a14cc419828d013e1f92103c1d1005a03240bf81cb0a7e081c142802d0a6a14cc3aa809f135e1d1a142c6e50c7a1b9c43f86db11661b74064825904b6073408d828505560ac6493832907862bc2155c02d0f36153c2398a74850b00b423d8bb5122e21e4064816d07f603a427582970a6a0a1214bc11f025a09cc23d81dd039e2dfc2d5859b05522b3c2de8087143d03a6139895501d22682142c273176a1d8c513876c840f05fc01681cb0192074429f86db11662ed436e88790dce21fc37180c902da0fec3ab87750ab6096412d8535039e081c299883a840f047c0b687150b22193401687d5013e11cc190832f1552039c074845483a305fc0e5873302da1cdc01680c90e421c742a781d10a7a1b6c37386dd116621fc48b856304b213340e685330e6a077448d872683bb25740cc8b9683a311b4495413983ba176c09c417f845a1e8459e822d03960e8401680c90d2a1d0429f86dd10f2245c4d787a70e0a1e740bf879b153209cc4aa83bd076a01fc04382690555072e2ac800500261cb20bfc46d08f614cc3f3405b928e1b6a021c04303961e4c119805b041202d203dc1fd03fe05640ab8988805b010c0e587930466016c104807b0f5a153c0f2802d0e560f242aa882f146e186430688b30b7e158c0bf84cd095500b602181cb0f26016c104807b005a074441782e3104a0db42e441d1805a01ec1bf85c8839700b4021807b0396081c3ac81d1098a122c006420787920dfc42541cb80861d6402188370396010c3bb81d1008620bc02d8129040e01ec0218b0f0f5a153c29a882507b22b6c1d785c8840f010c03d802d06da20941ec84f100b604a440387d705422c3c10387ad039a074c2a789e5114a2b6c37c86f703d60ebc1dd83b30d2210241aa831d0562193c42f800f107a109c259818509b217820e8c043105e21040e8805b02521f3c103c043161e097456f87ac839701ec01683c906fe172403dc043103201ec3ac80430f26016c094804302da21040168013065208cc1048baf0f5a1ddc0f282850396298c4128297040e095c30c88b30ad213342184297920615544a0428586e605f404d882480f7010c40c8013008601ec40c41cb865204a41e881cb0836186c2aa8257040f073448341cb90f223dc1fd8083100e1f5c1e8841b075e0f2c1e189bf14c203bc07a89df01aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3c57486e710fe0a9a249c7a90ad220ac06c87c102be1e3c10583ff107e217424983c305ba15543b985790b0220ec3118b708b031394255886f031615b40dd840f097d15e6234886889271f040af878f0f52082c519883b0ee614fc4428b7087ff1f0440a800b092503663e0815f0f1e082c1ff8833116e1cd42bc8545079228cc41d80d9136d15e6373887f0f82057c3c7820b044e228c3aa43ff8f82057c3c783c9044e07942bc80930e6a0ffc36d888b16d2174441043ff82be1e3c3e0820b07fd15e63e0815f0f1e082c11381e51186208445b8735130e222c36d83ff93960ffc3f345698f82057c3c787a90416089c26dc0a10ea90a9e5b88772823b153c4664097812e047405c428387720834041853f0db61b9c36e86e51166164c43c8691017e02e448789ff1316101428a82a700ce025c00882df0506189c31285910ae20f9c12184da8a2b0ee44c244f5841a14fa1c8c587072113ae49b82b6895f02344dd415f8a5e1f040af8529107a083c41f87550a7e1ea4247c6e710fe27da0afc83f091e20ac3e0873502be03241c18b84892704e440a448f8f8214a441e848f0ab20fec0028735041e1d543d48491845a0efa247c52f107d059e120816682bf227c39a40f9841614fa034c22703ca082c43f86070c2a2dbc12d81fd043a03e40d6806915f2057a244c6db0a89121641e847f805a0ff21c4c20d08ea0a441c44473806e121c0bc445788f611e422ac0390f8911162a7818516d5110e2a7821f0b7e034c36443ff86fe2a3a143c2c303cd0036247800d0a46149454d83fe801b0a1c00684c301221edc1ab43ff8f661f1c3de80390f8211242174349847a13d2126c54f149900e629387bb06921ecc3e184950a9209341c7834d0a521494391803907fa07b43df877d0f82053404d829116ba1ee41c087bd07fe19c430385750f2d0d263e184950a92263448283850f7a1c8c01c87b9166214a41ec877d0692231a1bcc4e108b90d26338859306921d0a126c7c3049a1ecc24983790a910e4634788ac86f309343d983790f760e4439185290efa0e143dc838b0f7a2ccc32d8667118e0f64598424d849a14a4218c38f01661c8a126c529049a1ef403f877d071e1c8c29387bb01361d0c54885c10cce14941fe89d30f810e2604d866707121b6448f8362849b0934217c5270f75093621887b9049a1efc03f8529085d10c63e183811335093612687c2885f0e3c391877d12aa196c3338ad90a4a1f021c7c38f02d21ee21c7c89f067e078c3df87b3011a10bc1c785270a4a1eec0f6895f0f8110be291800487ff0f641b140e581ca1cb21f2c4cf0b110efe050802c8693020c54841b3847e08740d98562868f0b4c16d84ca8677029449a433586be0d7404e8546835f15842b381af15510cce3c5820b0f790cbe49c853e86572f043df4321827a001218bc29108ea117a186c2ff168e1382172c26504ce0d82171c1e5044e2da2161c52f05961d643c982c30f5a04a411382d583ca2312167c14f0aed0b2e2ac83fc8587026c2968824856707945b442b18a7e0ee437386dd0d7a1b92155ca57050500762a086a516d1004e36b84c10ee9002e009801d0016083c0428529108903be23d85410dba21e448b80ee8017004c00e82ab12f2002a155c013003a079e1fe8844803b148c0f3801c852f0cb4483428580aa143a00ec52f003905f624b893e803b05f400e81290017002c128417d803a002c3c9852d104a026c3d681e502f9007600e820f0a461d6210cc2f10665085626182dc831328bc31f84c11069041e088824a803b00743ac801307f9007629780130e7e007429f86db1116002c5b480fd83ca1d02077c47b04e62d640c4834a80bb264422e84a50b5900d634183e4804b0cac40f400b80260ff414280350026211410782970252020c3d78779044e2e443ca884300160ebc1dc88311466155c41c84ad06b214cc41f829f08da10942a089950dce1b743f6859310f20ca424b80bf0bea00945b6400b8452083c1428337010603f40948013006a1f644058719137e196c33285930bae0c5c05f80ef01ea086406a82150016017401f8107049d0a5e01a80130eb503be094808301dd0a1601a8013050a14d4413428d8652106a142c013006a1e5411387ae806b00d40f3c52f0109074604183b912d105263d282270f1500d60a4852f03ce00d41428227066e1e940e88740850b0cdc3c5853f0dba21e44ed873e840f026c5ca403583ce14ac01a853f0dce164c103822701360c5c3a0420789e21cfc426812912fe1d7201ac01307f6079c1128035044e08bc118809b040e0e641e183eb075a034414287410f3a1c143af83e50252020c18b86830b860cec2d34207844e1eac1138225031a0a144fa83d116a100d61ac852b053e14e419f80af0e7e1e44041818d040e0f0c07483eb075a155c2b685030a0213b420f841b021a0e5402c80351659081e3c882070ada27842608557075e103c4b48469127d0a16113809b118e1d043388593062d081e3c884e5031a27820f3c52f0a462c343c941d18a7e23ec4ed41498292089c0e5c52d0a5e1e220c6c4c70319061e19c8344829314b43d140fd821603f2091c9550886254a083c8c9085e29ba07ec0fd020e2772042c20f041202cc3c9401d8eb614b43a74013803a1bfc016820f0a7e1b9c43f801d096a) (q (ReplayFast.packedGroup 6 0xbe4238876703aa252a0c4c7b503120bf60218527100d06260218189041614d43c141898a7e1b94348830080870bf440381890fe60ff402187b485fb16b416482c70582012c024804505fa1fbc244846908ea11c423687db100617b4521448983121ed43f985ad0b8a1a2c180ca1d02621d2217ec7b505f60bf43f98189155a199c34588b50e9106263f983010f6a062423f8806831316b417e82fb09121fbc00583370e520d7433686670cae1b6c4e788030ba21f6c194853b071a106c00283c302760622244c5ad05fe0be41e48489083a0d5c08d87670aae12b42d5880308e2075454684f88b570f2420d8329098a1aaa244c5ad06fe0e0c3ed872908ea083c2e2848886af082c10786088603170c2d5880b0f6a16b416482c70582012c024804505fa0bfc2f38a4f0f3a0f2411685670df61bcc5cc887f122e1f6c1bf8557095a0c040498729041e27da180c30106ae1fec135842508da10da2e1c5ab101600b43da45ab8ab2185c1f583f30b5a1fcc2e187db0312171436d85aa8b8b0bf417d85c48b570bf417d85ab0d4e1ab448b866f155a0d743f7851b06fe0f244258557069e1aa43fd41898b5a11a4238846d1006062402a86318652144a2d5c5ad05920b1c160804b0092011417f82fb0a8216ac230842502aa290c3da820f11b21ca22e1c5ad0fe611d42e18b808ba316b416482c70582012c02480450ba20b6452145c385fa199c44785c311a518964a6835307ea0e0a30bc80b0a46201a309cacb0a7518263c18b850e5116b63da86090936119c4058783041629742d6460f8792023a304c487100d114e1e182dc82df29140b7428382560a0a0d9c54f03651086010845281630dfc05843fb87921d320a0c3fb02810f3e1fd83ce872f0fec1cb433187f60cc21fac3fb07e900162108004883f107c002441d883a001220dc41b0009108e2118004827b04f4002413b827600121f4c3e900090f0e1e18004882b1054002436b86d600121bbc37700090dce1b98004871b0e340024417882e0012209c4130009106620c800488231044002432986520012207c40f00090fc61f8800487e70fcc00243ed87da00121f5c3eb00090fbe1f78004864f0c9c00243c7878e00121e5c3cb00090c8e1918004881b10340024383870600121e4c3c900090e061c0800486ff0dfc00245fd898217e626382dc8bcf04e43f745c18b821ca22f0cacb05510e2e1c580048bb70bfc17d82f9084a11bc13986348ba3109423785aa8b8b199c447835d0b87146c2d545c180161fba2ddc8d3136619122d6c233176916ae17d82ff08b5167e59488168b37157c2024581892e2c4a29bc96311fd123e4b188e286670dc4568414983721382002c005105e11fc3de4005891e166c3c580050f7a0524199858102a620a40f5814d0ede1e943a8849b03ca11b42a086db0dba222c48b81fd03fe24740ac8157012a14dc08d811f025a0314349803704ee1f8a29bc1e508da150436d888b03fa055c0ac86dd122e247421284390dce21fc30682570a6e074c0c98811043609fc06986928b37123c29780048b1307544bb853a8b032274247c76f091e160441484770f7a1cc44f1897e8b03054c3de848f0e621604234876f147e1d422c0c7310016204410789210fc61dbc23e81d513c624ba2bcc48307fd15a610789311145123e3de873100162044048848f0f1605240f687bd0e62002c40889e30ea21dbc3d2820f029a054c414815f1062126c29bc1e508da150436d86e70dba222c306887f122e07fc12b88e3012a064c48580d10435057e107854f13ee186430e815f115e11b455d448f8f7a1d443d2852f0e62083c418848f0a7d02c647580b08a67136c255444382fe110a298c22b023e096a295c46d0935113e44784d308e20a44561844e8a4b026c2ba40d981260362277c291135a2cfc4ae44e987ba2834202444f852211d4269887b012a1fe4177418d889e0632074c44f01d1027e4a7809e88e711cc04f432b889e0caa080c101013d138e2278b4e860f0c1c04f44818902027a15dc2bb013d070622781c082c3058404f446388c6027a14cc299013d136e271809e82c7058c04f446588ca027a24dc52b013d124e298809e890f149404f44838906027a242c487013d119e299809e87ff119c04f438989d2027a14fc44f053d0cb6227849a853b113c14e42a7889e14da146c20d07122bba0f9c2950c6205720e4c8ff003210da09cc00b027106be23e853a831b0724277416f958a06bc27d415f847a07ca074c32d00a2125c2888b1b052d03661b88350813f1f0424287c102be1e3c3d482270416027c26d882a813f036425687c102be1e3c3d4820b013e20ec153877310662dc42bc8622813f036425687c1013e002c4368814813f0364256886d013e20cc1ff8a3301d220fc1e5858105b9027e43688150866057c3c787c104160cfc04f883f0aae14b40c68589066e208206cc7c102be1e3c3d4820b044e07943ff87d30e2615a441580d9102a002c39a84931066027c41f8755054e20ec296818d053e208419b85890aae130416e839907d605bc2a086db0dba222c43c891703fa0a343f380ef0c2e09cc0438143068629541de8866851b0e34146416f88f605bc3f34589875e0f0c16e85890a8211a423d893f06521f9a2c4c6dd10f20d0c13987e7065205f2153c7c102be) (ReplayFast.packedGroup 6 0x227c41c808f103600dc183838d06f6209c19b80a108da0a7c153853b0eb61b7437287c7077221e448b8691026226fc1a1840b00fe09ac18481ed0572053424b895b0c7102863ad84670f2a0c1c050838c860f00dc1fe8845113e023c183848508ce244c3ca846508e605ec0f581cd019e046c47c87c6860f0ff4183803705ae0a9a183c307113e20e4249842506ce210c203842912da10e2214c5350f2a0ff442289170dba2aec3e34407913e23bc41c4367806e227c047849712260d9c34340a187fa21143e380a10f5d0c1e01b8469113e20e41fe884508da11dc4218161011a2bf4179c0cf064201620b0c16112490bbe25d84b3058d0ba6139847b05d21b7443c89170ef21d6c00a84ad097612cc06d82e2802b11ec139843716b2110452a851b085200541a18583076a0ef428642e987fa211444f80c110710b8e43c891706860d2c19c808706820b1e0a785e6858721e448b8a6483cf10dc0438268811f079c44e8779029a227c41c87d9011e2e1429a87c707060e1c41384670fda11b4212829101821b6c36e86e30cce223c48b865913520ab422d88e3062206dc25d849f0323003c174408f913e024c3ca87c7011e0bcc0c88382811f024c01b88dd070e029404780cf064205041e440a1844e082c05042118792155a08ac4d3111e1b64177880108c1016e23a86450522016a03dc2c30e5a1d3408a87b9102e01ec1088471147e1daa03dc74d00f6045444f872d0f72167c3d0846709261e1c5b2880e842318d440c4115822a206c48a811510360844296880e8423084439682c3913e01ea108c1ef0f72045440d8b43058607bc5a187b90f420b8c44586190ce104563dc87a1045a0c1c03d8407091600b410881150ab2054c5a081c1065221941634407822a01ec183855902a612342268b4115c60702108c20f04210c1e262807a8423227c3964115860e01ee08a807b0f7203241084115822a01ec24d881b0932206427888130f721d343d0815f0c8d084624d881a80f71ee410884070e5a126440c881308da045410786170a8204d437386e510fe1a4412d822500f60c242058409075e0f44281c5570a0615b203dc4991032101c396820f022a204c23685410db6223c2a4807b0fbe125c21285130a2212b426688ff1126117230bc211080e1cb424c8819041e152408a807b0fbe204c23683290c12185c2aa83eb08361e841b98541101e1b6c44582e31229152610884070e5a01ec3ef84991032204c2368115039a01543dc820f125e046c09a812906520fcc1fd841e81d307840744213829a084a108c2111035101e20385490c99101e3c3811500f61f7c24c88191026152440d87b9041618c420380548c6300dc24b858102f6053448c88ff09da2d522a4c0af0a91101e3dc81cd006e0cec297811b11f21e1a096c1bb095501ee3dc86310f0e126440c88130ed604b403d872c825b04b440780af019214b440d407b8416272c373887f0db6222c23684250f961d343d0812900560794113840703a601ea338c74d13021e82318c12d0a6a203a108c7b909322064409846d0192083c29d86e710fe18c43a6412d825a084432646338796155a108c12d0522126440c881308da109408a85490f72030436d86e7111e21fc22d8633041e19bc10883fb0abe228a337c3d90421152606487b8825b204c24c88190f0e11b4212876b0a92191436d86e70dba222c43f89170f721e8409682fb82a209dc21e412d8f96079411381ff013a0bec3a6812d03a6101a2a4c7870932206410587b8893314e431a4115822a1ee21c5c4990716152208ac11508fe206232ec31114fa097208ac7a1102e204c23b876b0f72167c32e811510362d9c11389148cbb082c107878701921936297881a8c8f119c3c3464381aa179a08ac22d022918fe1158a80858f0b1c0f6463991c6119a31ac5230f7200b440d45618bf615820c4c1890a8918ce3a6802d14660324107853f0dce21fc318c9f70f41185e2638a34857b0ca415e4609892e18c2221c57705fd010e021844280d3010c034428380860a0a302c043140d17b602189ee80bb010c02e45e78086219a2dec0430b7901ee021807a8bc3010c56345db8086218a2ecc043155109a602182688ba3010c53345c5808617622c5c0430b15076e02181da8b87010c57045c1808629c22d6c0431525169e02186ea8473010c11c45a3808627c22c8c04311911636021867c8b0b010c4f94571808615c22bec0430af9003e021800e8a1b010c3234489808616121f2c0430b4d0f1e02185a2809b010c0264369808616421abc0430c850bfe021858c85fb010c4c442fb8086181217cc043112d0b261068968858f023439642c18e3a002c3b0429d82a61dc2149c0430d0219fc317800f05260f920c4c50d0809043e0aa88d88163054c04f4049864e0f1c20d4045883a01dc20d404385fa1ed40c48043008a0f242f3852d101501160c487b5008601141f7880b0bce1ed40c48043008a0fa417f8803091216b41a7835704d6012c3ed84750091012e05884c10aad012617d82f90bc21512022c18905fe200c24480430b5a107420d807706520a741b4810f008a0d44049813e808b062417f88030912106c19487db0b5a0b2416382c10096012402287ef0bb628cc52144898f6a0624021837706d61702180c3cb08a50bfe2d687b505fe))) (q (ReplayFast.packedGroup 6 0x82c0048b5f0e7900262a481cd00660ebc1e183cb079228f43b582c102721de400480730ee2043c3ba801309ca0ca4287410f89161d7411381e508c2082c574825b0db6046c445887d05f901ce245875d08c2082c24d807311161b6c08788e70ee9043e19484be80e7122c3ae822703ca1184105810f03f900263b5849d0e7a122c3ae822708c2082c00481530512112a004c4610eca122c3ae81e50ec61c043b88b9d08f6150436d86dd1116183443c891703fa0d0c1a581ad0a2e021c1a0821d02860022019c0330ef201cc3ba8a3303e21dac10cc00b019107c6039877508c200cc3bc848b0eba089c10585190eca096c08d820680e700cc3bc816d0ad21daa019c549039a122c3ae822703ca118410587630e02127c27885690ed60b04019825b071a046c29f87650db61b744458879122e07f40aa873d0aae12b400a8771053a07c4264817500e60d9a019c5690ed60b04230849f09e2122c3ae82270416096c08d8423083a0f441f7876d172a02542ab82fd006608622b4c46109161d74113820b0e7a228c0ae871c893f1dd451987710aae004c1f585690ed6127c2d5837f0ec915a6230849b08da1564245875d04161c04160852d0eda0a7c2a082a704361d922a4c48b0eba2dbc230449f8ebe127c2a4871c8a33127c38e848b0eba118411e85190ec11526230848b0eba1d8411385198ad21cf224fc87308c203643b682a109161d7424f85190ef1127e049826b08c2127c3ba847d01b21db41a8838306261524372863d05520a4424d454989161d74230854504161d8228cc00309ed127e519877105421184245875d086611ec24f87610e7a22543af449f89e20e0c239849e89ef0e0c56844f3854e19120edc4fb09f201b40ed44bd884a134c4bd8437054613e224fc0130421117e22d845f036e056a245c76109161dac24f876508c214bc3bc84670a6a11d43b684f30e3a083c25e44f388c219bc0ae44bd8a8a1b9c43f8461041e12f43af449f8ec2122c3b58499093d137e1e4837f0b9112f64fb873c893f118438e820f0e7a1d7c094809103da053414e846708c211b438085410dce1b74372887f122e1a4448e88e304d60d4c1aa837f075e28944b5863f081608a403684f70bb512661c38b8489171d84245852f0ef1122e19f813883e3130c0f84473878a1aaa232c3c5069d11863bb8461005a1d82230c5230ef1116601e803b089b0794021421b892e086a214c7c5005a14bc4224407844e22220b2c20b0eae05943d543958a8a1b9c43f8b6f12d61d0210ac4c904290d9e1f583c3083d0c861908140857b286c508800f15c9086e01b838d057904f606a80d30b21033610d8519044100ce019813d0199029e29a852f014d064e4e786df0621029e3a787bb104e00b405783670192207c0498b8503da0e1c1c1814d0fc204c43b680a700fa11ec23380d10a761e8c36d86e70dba153c116860d10fe245c110825d0326238a1b3c7bb10c2024c09c880e86bb1ecc1ae80af0a5e1fb444f80c90a6a2e143f083830a761b6c4e3879a86bb11d4450433584de12ec4f44307884a11bc5ab42fd806e0e3406642eb8a7617ec4ec42e7827a04ec02c42af83a6073c17f4295883e10741948394840f0dfc194842283ef07dc38d809b041a14fc36d888b0aea1d020fbc003015e1d0c44e8153019205761c1860e819f0e344e840b5841a081a035c06b0809017e2008409025e0f02001c00304662ea2001c0030416017c2a7879680bf02d402f80030416172c37a88af0a7611b43dc80910b6d02d6001820b0169017e001820b00be02d619b83d90e0e1ec43a183b90ec21e5c2a781e5165e07dc56d86fb0cb604bc30a8345010e010a050c037070e033a02fc003041a082c3dc8723000602440f68153041615643df87970a9e079459786fb0dea1854457821f0a76269406080d108d21f0c3d9807d006e0e1c05280a08007000c4b7402f830a06042c84003816a0f641ac888b0cce22cc5d38b8710aa172c2b3858f013a145c2a6854b099a07f429f835d02aa06dc372828f08b218f434883ff0c0611a4200805f06d2013419a85d90b2e17a417382af005e000c0ae405f87b222cc2e5853f0dca1a442a6888b174e0d643338b870ace152c42a809d0b1e07f40db851706ba1164301840108120554266828f07fe11a437186590c7a1b9c2fb829505fa018c097805f055e0b9c320857d0ae20d5c27f867b0d6e0f041398275097a15dc0a18145033d018602f8061081101ae0358400852b01041ec83590a8a1b6c37286e30cce22cc3488659170e172c2b382fd0a2e15342a5835d0c060a54200862d0c5e003c35d82eb09fe137a17ec3d90ca50bce38d8383170905862be86ca81770bf405d83c681430584179408f811e1cec3e3800b1036028445c8838833702442e4835506fe0a2a050c7c7011e1cec005881b0eb604a43d7877901420c1c0f6814d07fa2114107846d0a8224bc47f832f0ad21b9c0e781d3096612ec0cd826b0456175c525835501aa0ebc0784307811e1cec3e3800b1305028623380a085d3089c0f2888c8143023c39d87c70f2a1ebc3ad822707fa15a4422408f8fb21c6444f8839011e206c1fe884501420ba43f642a78522109413986db0dba1b94333888f122e18f44a989ad055a116c4ae85d5055204240db88d709e60c32050c3fd108a) (q (ReplayFast.packedGroup 6 0x245c2eb86db111e1834212806308b6117414882a30812041404584b311c6063c06681248117003c1ab85e30b6a056c0a7808b06fa238a031c47b0a761b9c43f804700c2289402081cf0262017c13782630dca1a4436d860d0326018c14882a308120f7408281910416128c2528221024b1dec053860a80c7064c23d853b0dba017c131826f0082073c373887f008e0184512820f041609dc48b86db1166223c333860d0be6018c259812511c5018e00786b909c2059c43582290ef5018602081cf008e04c423d853b0dce21fc02f827704de098c37286910dba245c36d888f03261094129806100c62df421f810b08120a8c2f9845b024a238c259800f0d720522092c14f0841018623d853b0dca1a4436d888f084a0c34118806080c7109423d853b0db6223c011805f04c609dc02081cf03a60bfc13786dd122e164425982cf11c50106023813108f614ec373887f00be109436d888f00461b94348819304ba06e402085f3055a117415182a50462102434b810b0abe018a020c47b084a14ec36d888f008e04c4373887f04ba06e447c805f04ee09bc13180230dca1a442fb8125086a053c0ad85e50bd6010417f803b0d2e0c540d182a50a1a129422d4041808208ac1f786950ef5049623d84250a761b6c447804702621b9c43f825d037223e402f826f04c6008c37286910dba245c2fb819311c612cc1da800f0bc61ae40da8145033e00ec2c885e10216052420480618546116a023c47b0a761b9c43f805f03f601840e784250db6223c0dc8125026a011c13b82630046222c1a5871b014e1cfc0ac820303fa29b45d641258696097a030c1fb00be09bc1398263084a11ec29d86db111e008c37286910dba245c373887f00c2116c22e82a3024a178c06d840b061a0f041a5867b0afa12cc471814f02b6036c47c8a8303a60f1a092c47b0a76017c36d888f084a018422d82a308ba07ec13b826f04e6098c01186e50d22049412a85e904ca093c0a38572861b0e6c20542658a761b94348830d0679095623d853b0dca1a4421286db111e008c02f826304e609bc0fd806108b60a8c092845d04ee0994127830d0b6104963398255001e152c1e0840b080204942e88784861b0e8c1ce840084cb051c536815a84ab0e941cf840080c3064c23d853b03f6109436d888f004622cc03082cd06960dd40928137026a0c341ea854d0aca0954132437580be11ec29d86e710fe064c118825a8697082c107834a846311ec29d86e50d220c5416684250db6223c01183750bca08c4186855f0aba08cc2028409073a0a8c12785f3028e117a118c47b0a761b9434886db111e10941eb8231080a10241cf839d0546093c0a385f286eb1aec2d184e0862b0dd418a839b87361022118c10b04621024151845e81b7049409b83c680c712243c24061832611ec29d805f04c609bc13984250db6223c01186e50d221b9c43f80db0966064c23d853b0dce21fc3728691084a1b6c447802300be098c139826f0dba036c25284d903f609dc48b88e3029e0184447802304c615ca030c53b0db6223c01186e50d22178c33f844b07ce0f1c03081d3026e0c5403185a0889714ec37286910dce21fc36d888f0c1a049421f845f0546102408581051112033410782290e7d10fe1058a8281b7003c2be80db0d7219ec0e984e1078210fc2c841fb88f614ec36e891703261b6c33388b30dca1a44212888f0046017c131827304de0a4422d89a9055a06dc22584b311c6053c13b86e710fe222c0fd83db0ae606dc1e38375078215dc33c41fb85220d8c2b984210416215c0fd8bb1078d112e007857d0a1a1ae433d85d109c20f042cd886a87df14ec36d888f0522116c0db86670046222c1bc820b10ae110a1bcc29108b606dc21040db801e15f428686b90cf6174427083c104ba0dd42f0405f884a11ec29d86db111e008c36e8917087a10dc0a8814f0332036c02f857306f10e561d8834284cb099439f820b07290de609a8137024a04c429d86db111e008c372863d0dce21fc2cc83c7159e0a440dc825904160d2e39f8265814e1c6a114c0a70e4106e60dc860080bf109423d853b0dba245c21b80db097612cc21e8199029e054436d888f00461b94348863d0dce21fc0c9892f04ba23e4107834905220fbc2f186b904520d2c13283b9076a15f433d81b508ba05242f0855f062a017a0dac1b502b508a6116822902b60de21f7c47b0a761b7448b8425087a10dc36d888f02a2053c06d80230ae50ed61d9826486971a5439f434988be2b3c2ce85e881b712b406d874504cb11ec29d86e50d220dd425984250db6223c01186dd122e1b9c2eb887f032604c420584050692099413189930be610f40db819904ba042c2af830c869312ec259842508f6008c1a082a3087a05440ce80f1074e0bba1a0c425004617cc22d81b7085a138418686b907ae003a160c4bb096621e423d8273148e0b8a14ec36b06910a262a7821f02fe190a117c339076a0d0a079c2730696199433085d711022e5c4ae8151029e12ec0ce864301e501e603c833083e3075c46f41ad897213e20a1c4290f25043e0f2823d0a9e087c4fd811c801300243b040a186d60d42039c88f111613540ac822f10b500ce11881fe80230a0400b8011017d00263af848b0eba1184004861d115e03e2009c09301410026245875d08c2) (ReplayFast.packedGroup 6 0x5943c840f98406210441a875701f21cdc107852f0922210a07cc20310822e141c387e90012010423340e1840621043e18069102e04e4421816501c1037e3e188b9102e002c15540698f86057c40b8139108614bc3d5815f102e1f0c09c8843060a1e440f287c300d2154c2a8800b0e6e080c42080090eae0bec3c8820b044e03e452086db0dce073c0e9888b10fe07fc298825b012a292408d82fd077a1fa413689a080d31f0c10188410012210c3ab871500d2037c070c52f0f21037e005820b03ca089c55d88890db61b9c36e811f1116183443f887903fe087c5b780e101be0abc4df8ba480d31f0c10188410e2a14bc3c88305044e0794105833701f21b6c373888b049e01a422881fc82bf057439b87c30eae04a43d5820310820f24162879102be0c0c42143058a5a208a181c7ab0f22083c29682e91045057e113820310821d5c094820f02be20d445182e90c32208c181829c858b0b1417dc52f10850b163e187570406210410787ab045a228c30e88af040614fc42042ab913e1cda101c5390a46080a114c1850349051632485ce81af05d40bb8037065901ae053877c802f0ce41ea854d058a08a429d84d70db61b7437288b3141e21e434884e9028a27fc1ca8b0300d6101417f8629121a005c06f85770556035a172c4d308e208a2050c09301410b3611388f485970ca41c683c90126081c20d899f02760fe2156c4e50956062c43781bb0ada103c25f427780160d14041874284cf0c6c132c4890ca1092603087228363075423b892e803306c439b82490e72006439d80090e461c840ea849b0a5e11c438f820b0c462dba131c3eb05b909861f4841c84bf11f42a042498e4601841fe41b181621cec00cc0190e4502c637e8559036202c41e583c906021cb426084e50a5a24fc24d850b14621cbc194840f025a0164393856d0a46092439c87230e3e21dc23a820b09e61cca058c559016209561fe873883630b2c39c81b1016313c429785570e3e02c43914231933a0b720d8c1b1092a1ce20d8c1b10a5e1c7a0d8c46907921cb418084c10a5a1cbc24b87270e46156437e820b0362126c153848d0e6506c639d82310e4e150c0d842318c8a126a0d8c73b0652120449f854108da1ccc1808a3281cb1b9c372887f0d2209840e682548163082c05886e70a7d02c6105873701ca06c405840e58416039429f86e7036321fc38d8b5f0e41039626287330982131c16e84ad00c21cec10586fd0e4a126c23685410dba21e448b871b0e420054113872701ca0ca408d836681cb174c39140b1898e1cb426285550335018600c85590e3606c41188732803303941e480190e6628cc39b802d00c21c842a7822d13da02c2030c06101ca0f2400c873314661cdc01684ad00120754425872708fa14ec37386e310fe196427d84d304bd018607283c900321ccc5198737005a0dfc393847d0a761b6c37388b310fe018412fc0190e6603941e48a330e6e00b4390800916e2119c38f401981ca0f2401684330032097c39b82110982131c16e87210a9e08b424182630e4e11cc23d836b0a760a6c36d860d1166043c2b1871f099a058c1ff426389be039212fc0090e4212dc01684770a761b7448b86e710fe03945b8871f157e18e200cc02d08da14ec36d88b300321cdc030ca030e410066016846d0a761b7448b86db1166223c306842501ca0f2419f8725042212b426084c711c610dc00482dd0032053c135846506fe01843938721062e043c1bc4253957e10e20d8c73b005a094c105871f036214ec110c46d08cd06c60168721045a153c004813101ca1bf439286db0dce1b9430688b310fe1a442b2856304ba156c1e884cd036207340ea873704be270c26084c70a220b741848999081603441dd8221030a10b212fc497090601043934255875e0c12129c02d026214fc373887f0742096a118c8b901c908ae27f81b109f1063e194818e8453158429d4203908600b401c41fb8e5e002c40741b78a72149c1fe802d0f7506d64298590833f0e3c39141938856129a0c8c3290835063e1738004828f079411e85be828b2d3403583c680e729ec0398618824b109413982790b15022e212847b01161a6c023408b884a11ec49e8291084a11ec0a78125011619b4333863b0db61914105820f069104961488041084a11ec35386ad111e245c31e86db086e0aa42ea8645139e12ec107831f07262b3a045c29108f6022c30985d481170ab4148847b084a116c0db814f0082049410585410dba022c48b84b7086d0496148845b036e008c22f83790bd2099c172804d0212234a045c291084a11ec36d86dd0dca199c44789170c7a008c22d84370552169425d85c10b7a234c084836080c7109436d888f00460cfc09c82a680c31cb41b5872e80bf12cc25d800e808f11ec17d404188f6064c29d86db0dce1b74372888f10fe245c348805f04c609bc02381310082073c0e98061144a082c031808b020a0b3418682a306810416212847b00460bfc2f284890d12164425988e3029e056c156845d09b20f9a045c42508f614ec36d888f00460bfc2f2826f04c61b9434886dd122e101420483b30546164422f84b3029e238a031c047026211ec29d86e50d22018c1d98a2080c711ec29d86e710fe011c0308a25041e082c02081cf0262017c13b826f04e6098c37286910dba)))) (q (q (ReplayFast.packedGroup 6 0x7e00f807b07920e0c20f8111027d007e063830109360bdc082800b00320e342828247044a031c2ac8a33083e046c3b48107018615ac4ce850f0352071403180250a2212b4004833708d205d40a6801f106e1e3438887a7041607942a085bb0db61b9c445887f0066095c0e982dd07ca0e6401a401f85220cdc17b84f1084a09cc277865513d627a4045801f077a019c3c9809d0b79041612382250936031c17b87c50f621c1c3cb877d03ca04b43df842508da05ac20f87690a5a15ac4ce850f0f761b542568009003a0e6400c838d00c61ecc27785cd03f204120b5c3c307961b52096c0c714660aac10140c789ca13042ab80c7082604b2063c4c109ca05ac2b681c30a5e08440838005065201ec28280c70efa0bdc2978793004a13042ab849b00120ab43c682730115031e0b5849b09ca0bdc26082110ada01ec01281c30a5e041c00283290a0a0a44184855700c60ebc24e80c70fae1c5c00482ad106e09cc212846f066a0aa41718636818f05ac24d84e5098208442b6807b004a070c2978107000a0ca40ec850505220c2412581170aae0ebc23a81dd041615044b486e500fe18f454e80c683bb05ac272856d0982070c2978107000a0ca40ec850505ee084403d824b022e155c03183af0936127400482ad137a05f20ecc2f70982084403d80250a5e126c058815f00161f1414687b282d71304272816a825b1304287812d031612aa0bec7c50f621c1c3cb80f30f7d0096296817d0fc200943dd417d867e0ca40be852d060207740ec819083bb0fac0bb41d9871a072e0fd87ba82ef0c04118416b8aae13041f9840f0509009617b852d104a126c0e5820b0c8a1b7448b8025060205ac0314025946600942ab416b8012245c24d852d0e1a0bdc41284c10aae0ab41d7881f0582257209cc77d0f0e05b43c84133805a1f12082c5410dba245c43c8273002a011c177843c81ff0b0400a40fd8a5e023a07dc49b011d03e6212846681b7023c29c802d071d02661e1826080c71d0c0bb80fb02d61d6c09c81dd0db622cc03185650a9e1d02031c0db02d61d6c0ff84dd02ee076408d874301fa1d4c39e80f90eb204e436e846d0dc6196404c875700c60fec3a682070e8e245c36d888f0e8a0f4407f841d06d60e0c3a7871b03ee022c1ef813304de04120ffc17703b2046c3a180fd0ea605ac3ad873d01f21d6409c80db08da1b8c32c80990eae018c1fd874d040e1d1c0ee86db116610942b3805b07a21d3c1b5841c83bb1d0c0b584b50eb507663a180fd0ea605ac3ad80f90eb2036c23684b5111105de3a180f90eb205ac3ad81390dba245c373887f0e7a03f43a980db084a11b43a286ff00821d1c0bb81dd087207240a781d9039e074c5be844283b303e43ac874301b603f43a9873d00821d1c0bb81d90e3604d4236892e83bb1d0c0ec871b026a03e43ac873d01fa1d4c06d80410e8e05dc09c86dd122e1b9c2c9806309760774008891d033224ca0eec0fd0ea61cf425984bb0e8605ac3ad81390db622cc3a286270ae215341ea8a050e81076607e875301b603e43ac87430e7a018c02087470e9a05ac0498387002600dc57e832082d71cf407e875301b61d0c031874d01f21d640ec804102721d1c0ee84ad096e1fc43ab816b09ca07fc38d83870126125c009803714622bf40a041ff841e04d407241dd81f21d6407e875301b6109409c86dd122e11b421c814d00c622943a641d981f21d6407e875301b6109423680630e9a04e436e891707f61fc4129417780c61d3407c8759041e082c38d84990e7d04e607c875901fa1d4c5ad80da826f10e421b8151029e2b2207dc0f901f61d6207ec06311721d3207dc20b0e7e018c3a680f90eb2083c17940db81b6119c39f40db81f21d6424d84930eb607dc3a7406380c60cfc3a1813909361d6a044c5510d0901ce1e98a2280c7018c3a182fb044e1d02031c74301f21d6417d820b0a7e1b9c43f86db1116094412c806301fa07f2031c74300161c6c0e68063026e01cc27880f90eb20bec105853f0dce21fc21f86dd122e1bfc0aa815901b6176c04481770b0212343a381dd0ea501ce3a180f90eb20bec105853f0dce21fc3ab874116e20022031c74301f21d6417d820b0016018c3ab847100e61d0407c8759041614fc373887f0db6222c37f822703ca2dbc0ff85ef03b203ec2e2406380c612b407c87590e860bec105853f0dba245c19f81390eb6002c38d84f10982131c5158a9f12ba0f0c1f58747071a0642031c743067e04e43ad80f90eb20bec105853f0dce21fc005871b0012155c1e183cb0e822a7c5b88757055a14b43a9874f053e14ac031821b0e8d0bee39f8743067e04e4297875a811316cc07c87590a7e1b7448b88790e86002c3a2814d02a61d4c47f891d00be09fc04489fe81f303e43a1410982120f9a024c34f05160b4c19380491542108a17bc4f105eb00e407cc52301f100ce04e80328593029c3c442b78e4e002c3ef40cf923205ea046ca97011a09ac13987b3071a00dc15b80ce858b0ebc1ac829f066e1c1c4b4854100fe1b7415388790f660d0c1c68037019e09ac15bc417056d0aae2648632803b083400e420387861b520b2c391137d057e3be878700161c7a092c27f024903e629c802d011d038617a82f7069d037e04182c880d31f0c034820310821eac06f80e101f2) (q (ReplayFast.packedGroup 6 0x361fe817700f600e40c5800d070a0dbc1c087b30f761124243418b83161ecc217852908621df40cf83fd071608ec3cb418b8f7e067c1fe8039090e149c3dd897d0d5e14a43cb86070efa10c42924187866e151c1b04177890e0ff40cf81770072134c29387bb07b2018c3cb83b90256153c484840482ef0e2c3d9819f001200e4294877d069a1efc25b895d0d32199c56c81b682eb0a3c14c88590f7505ae02a8af2827f048c287408f8ada023a09ec3f3011d04b6276808e82471394047411f8712023a02ec52d011d001e003805c81cb039400f4113942a0af2088c4250391041e5d38364820b24cc016410184120ba2061c3b9018502ae0f280aa8097154402540ff84162d7a07cc02d050d03de258844481eb078414b40db8a46036a059c2f71205021604280b281e7086403d40b38efa02cc10687c481d70a9c060408d884a0ebc04640e9803e01a2068c425096e07540d8895d086e13fc08f827904cd009600f8841096e1f140ea80630f5a0794113889d029a057440c8337038e1a64351860d011217dc38b87d7029a069c0d0803b007e00f40c180250aa6179a066c7eb05ee1fa2064c577055d030e041812b01e902ae11381fc814301940fa40178762005a04ec20d09ea040436d40998926209203cc0790a1101d6132831c809712cc21d402f834e068401f802e8093106c19182dc808b08f4159402b887200ac16740298a3a07a40158576803f007c04782f7026600a41e18a330092012c29a83c307d20eb4057806305a6011404c836b06e6016c03d815f0432020c1068074808b02bc031810d033604fc02d807b02be011410c8083041a0dcc03ac0ef0f65012e02480af00520f0c031801f011e0bdc0998a33014201ec10c80830f2e1eec04e83d1052a046c03a804b02bd01d601483c3009202bc04e83d105ee028414a8a33003e023c03d82190f76018c041805b0aae12b403a813308ce11b421289950155027605082f700520f0c519801f011e01ec10c87bb0f2e0124031808300b602bc03a8133013a1df4061829508ce048c055c7b30652125c23384e301d202aa061c01f00520bdc1e18a33011e04cc050805b0442007c01482f7078628cc04781330aae12b402480a100b601ec10c87bb07da018c041807505b6030c334865f012a03e423389950f660ca424b80e90a22063444d40c390f2245c4aa863904261eca050c029078628cc169819a809300a41e18a33003e0064061838301420b2c02440c3803200a41e1801f011e28cc02d80c900f603344b680c2819b0fa41bb8686818700a41e187970aae12b4031800900ea0e643dd80c30f66086c14f80cc81871c1c3d88457018503362418329043600dc288846302f5031e19b85f50686021c07582290bcd030e19b827308821a8c35085f70cc617d42dc8343010e03ac0d280b1830606142f3407580520f0c03a85570a0e107c1f6805480eb01d401483c3016204fc0868113075902c60ef82e68157014c09f40298bfa00a41808556813b0b340f2820d14c5012e04d82cd03ca083446540298052120c025407190f2245c07f404b8052136c299850b0376062a014c2d9005201c41e4804a80e300a4194801f011e13c403d8219101201c424b81c080e3007c047807b04321c1c3d8805b084a0bdc099846d001212742ab83af0f2e1d0c05580710f760dcc0418557075e0ca400f808f0c12125c02a850901ee13341f882b5000a0a3c08d845b0d5e1a9c30a85d710f203d413b8187007e00ec01e851f051208fc2c840718106153c38387b1084a0cdc4df865b0cc2093c44081e9013a01b406a8070813b0cdc2a7827904fe027401a40ab803202ac14f821a81570e3430481df00aa0fc40c7406d8e0e1ec4212846d065610dc02cc15105dd00a60bb801f011e0bdc09984a1093a1304108805b00f608643d887070f6609cc0048557075e1e5c3a1817d00fe020c043801901561eec035806d059a079402c81df09ce1a6435186a10d3a143c30685f7061216fc14484590052065417640ab8a9e09cc21283370caa2a5c1a1814f09760bbc32d809d8c8601c61ef83aa80db0b9c1bb80aa80b71efc10c88128053079411e814708b2016c139854f034e00a4226828900da0ef4176402984e6021c2bf80f300520ef4012405b84e6153c0ca84bb0512009404380290afd01661398425172e011c4ae814f032a12ec0a386110b0e08bc2f3403584e609e413f858c8067020c50b4025843a087c0c0813c803f007c3198025018e0b72012c01f0786155a00fc4c7098a007c063803305ba0fac1e184730a0a106c281807b061214bc0124033818e098c2298190803f031c00f83eb0bf2007c2068556803f007c18483270652104c297803307061414281807b004b0894519849b018e0bdc2ab8025095a00241488035106e1e3438887d10f4e1efc0f2847505220b741cc83ad01a2082c32286db0dca222c306863d03fa03341548157030a09d413685e6806b1094237827313d100ce296801f064e104c519841905ee066c14a401f818e00cc00f852d0ada00d4276841505ce28cc4ce80b10016066c03d403589da1334297849b053e0bdc06387c5025a05ac3df87bb0efa107c4ce8557084a11b417386d5095a140405883ad041a04342a0805b00b21b743d98071122e2522019c301083d007e00f852f10e1) (ReplayFast.packedGroup 6 0x3ec0318131004e01440ef80551232014a063c2bf01c20ae2029c0a5018d01461dc8497006e10a42c080cf03d60144029812d028205ac0478ab1018a0c241e888db012a22f42014027892e00dc214802703be015408b8919018d0236049800500d20bd4214808d098e02cc145894c811b155c57d80d10e56013c4388123011903462ab83cd0e560cc409f4027804e033a063c037092e05ec0bc805503d60cec03ec10d00f902ee17c80ba80571e0429a802a815b253416e40a780ba2092046c08f00ba0fd203aca5907b6197a037c279058500e6098854512d61b9c36e86e5039e074c43f807105861a4409a8279116a102c0858074804b016c23b8068803b044c463400580b600740028025003e01a423b80630012057451f8018804b009400e80390032012610480f880730574002402587fa050a002c05d003e01a402d802508ee002400e81d5096e01ec005801900920b244d286db0dce1b74371866710fe19645bb84ff11aa0c24266803903220e3400283a9011d00e607e873f00721e02024c01f00d22ba436d866716ee018c23b8ae90dc6196436e89170dce21fc1058a7b07ee034407d402580ba007403d800b0032036c214800900b6209407d80250f2500e6139833710f2245c4aa822f0b72079a015c29b06ba047a00ec0fd014e023402d801f04220d1c015805d06fe040400f806908ee08441e4877d0e461eec3cb81e5003a089401c808f0952012201cc13d015a0374485402b8202016c00f806908ee029c10884ad0792018c3be800d011a062c39180090f621c1c3d9803913961eec36d86dd115e1e5c04d891703ca0074112802b07a2023c266887b01f500ae333809b06be0d8c28d802b086e08e415282a30076075c093806e814f01ec00f806900c6016c04687230106040423b800d03161df42a086dd10f21b9c2c980970db6199c00f80a70f6601743dd809b066e231c4b480b907a2044c1d7811b093a155c0aa841e814f0404077808300c502360ae80a7071a00dc16b80a7071a040402d801f00d211dc00484b700f600343d887070efa018c3cb805d03ca1eec19b80fb084a0a7c0468557068e03ac0c8841b083a0c8c09d82e70daa037424e84a9011e08940df81c501ae05340f581c700fa1a6435186a1012a222c12785f70cc608142a985b902ae179c13f80c681d7109419b81e508ee12dc33488a710f2245c32581930b7210dc471855304fe0b1a053c10100b6007c034807b0e0e1ecc0b180a708ce11dc07541638f66016c00f8069001212dc0b1807b0efa01743dd80fb09de07e42e6416380f6002402d8101001a1ec4383801f00d212dc23b806302c61ecc1c6805d0f76150436d86670322065420e855708360b9c17884cb0952023c07d81bf038a23fc0a680d6832b040400f806908ee0b1407d4191866e00dc1c683d1155a0d7c147809505fa1044275416384be005636e8879122e005208fc163023d055619184ca820300343e240e582ae052a02dc05b0f7d036610681d1050502ae106809b0a821a94100405b80b611fc41b405b8f4e018c004805b0f1a082c11389310269016e055805b01f902ae06c881f00c602ac399812901ca1e3408087a681cb018407e40d980c20172055c0e501b2024c0c8806100c60d441c38383053603f43c687a701fe186430e888b115e02ac2a281550942047c472419180c2082c07e878c81cb0f24072873300c203f43c6806300c204c43d3810100ba207a072c06101fa1e3410583c5079a0b74030809300c604c400480e5106a0754497847101f503961e684c1024603942a2846900f2142c01b838704e10626095818882b714ec36d86e50dc6183445986910cb2059c50483190b4e0f1c25c84b1001d0416185815a8197179c3218553043d02a64728069106e11e43f5408b82460b7201cc36b00710186079802d00c2082c10782490126022c1c38013006e12641a880cb15fa2cf43bd83c90aaa050405480f50f122124175408b81e600b4107824915a203cc01680630012022c1e48131075e083c1248371020a029c1ec84050d16119c459835d00822e0a045c02d01e6083c124809301b20d541a8826b07060414053846706ba022c5cc8b82820b00b410585390fba1dec3c4878d16e60302030c063020a01840168009026a187445783bf003e23942a24135944a096400f81d500d104160308b3d045a00b4004846709421e6c3d380410a7a007c36d8069089e1a52030c02d01e606440ca819b001212640308063026a0efc11a8237045a1e9c382879911e2041437281d30d220f1c582809100be14da0cdc195032203cc0cd802d08da23c4373887f167a00b44448a370236004c124419b832a0644079878d0466018c0cd8131006e23743d3809505a9066e3c68061026a08cc016825b0f4e186430e854f03ca16520cac19101e600b423381950f1a000c249881e832b00b40ca8249070e024c009803706a2046c57e80090aaa05040d880f500d1065659e88650059064626f80f280230cbc47f84bb0021063e005807a831b079400e418b810a1c8c38f820b0e7105de488853e82b712ec1dd803f04de16ba026c1ef001a1f1423b853b0dc619644598a09111e153c3d8870709a6275c17285cf0216056c2f485e50a6a01343dd83df0c0a076c0eb84fa823f047c2bc40e186f60a7a01cc0e104f5))) (q (q (ReplayFast.packedGroup 6 0x18c00387b3004e1c8c002810108f60034015807b00ba0e5c0de402b884a19ac13986650cc2175c4408307086e0674061402781f601a4002800b000e1ecc02d802700f6024c199802b095a155c1e687b7024601e40f6828b02e205cc2878331009e01dc31284af10e2023a015c093020211ec34d848f0201009e00580070f66018c0048005004e03f43be40278f2e1ec402d81010e0e0ee403886370d4e09cc212847b001a079401384bb096605f4043802b00b201b42f380e50d3100ae19c822f0aa61482013c273077210944ae8a970d321a8c350869d0a2e0ce430685f70cc6255c043802b0162088c10e802701c6034c0dc814f03460284221402b807e0c2c1764027834a038c11140078016018c004800500b6001c00880fa804700dc15081010e0e0ee429d86db0dce1b7437286670bee21e448b82c30d2209ac13c827f05761eec4df807f12c601fc1dc80750872008c42782688023040415087b10e0e009c0088722804f109423b84b70256273c02b86db0dba1b940a7888f10f2245c348843710a604dc09289da802304042128477096e1ec4383801100f6024c1c3835304d610dc48b86dd139d004623b84b70772273c02b86db0dba05340a7888f10f20b0c09289650689001e07d80fd0016002403182a100221c8c00280070f2e00343be818b004e01743dd40278202016c23685410db6222c51c86dd122e1b9c2c9888f03ca109409587b10e0e026c0c68a91015602f40dc808102ae0be42b7803b00ca019c313802707660eec140806c804f1b9434886dd122e1b9c2fb85d702560404383805b01e2100c1d3821700da068c25d8ac8800f002c02d800900c60a84008800501fa1c8c04183b9020211b4095800d0f621c1c3be818b01be150448086db0dce1b7437286e304f209fc447859310f21a4405f8097068a27fc28f80270ae6003c0a78157000d009e2cc867f00620f9c03384028023004407d4023823604bc07380c5034e069404a81ab030d004607e8063000a002c034801300f60ee43cb805b02021ec438380090efa004402e87bb004612ec2598027029e05440ce84350c86258449480f0804f01a402d80050012018c00587070f6204043cb801300f61df4008805d0f76008c2568557096612ec19b81e5084a00dc24b80270cb6198412788810aa60cac1ab827f01ca15da013c4b3097607941dc846d084a26fc4b0808704d6031c1848325079e0e6402f85e70d72060c0ab8b4b0b5217fc353868d08ba100c0a4835b0409008e19b83b9006e125c013842508da2a5c13f827903ca238c34c8089049e154c011401180161e5c3be807b00c60014080805b08da00dc24b87b10e0e002401580110a7500ae01b849700ae009e0a6858102f2077c48c4013806e01a40498013070e267c57e880900a1008e07285e6802304bc09083b9067e1b7436d84ad097612cc2ab82e304d610d413f80c7064a0f3c1cc85910bce05640a5400b80c60024002805b0262009c0058011005e04c4011802b0416119c3c083110d8e22bc0d7402b83aa11dc4b540238a7201041ae87dd03610046034802300160014013805b00c60024098804901f6010423688f100561c2415b8727125e222437386e5095a0cfc0cc85930d22155c00883af0c562b9a015c041056e0cfc01c402380160014013805b00c6002409880fb0a720104236835d0f3600ac3ee840680170014013805b00c60024098800b004600be02481b08047002c01380630012001407d805b096e008c03d809303da053402b4023884a11dc25b81310772273c2c480570db61b74372814f02a2223c43c8691004606e45238319080a15dc08582fe80170014013805b00c600240348497054204c4017800b00f6012407d846d007224bc25681cd15f6155c28583cd011500e6098842508da23c447f892f11121b6c37386dd02a2065c0e781d30072223c2eb8917075e0eec01184370aae0a0413584c70982189c056836900fe040c07640498a7203f40c5403988da109409888f1111223fc36d86e70dba053c0a88197111e175c48b80f10046046408180c8801714e4098833f00160ee439286fd01fa057c0c588f902ee073418480fb0a2611b42568038805f125c01b802f00f6024c0098387133e0d4457e8055101a0502017c037092e0ee401784bb096603ec1dc842508da14ec36d86dd0dca223c43c86910046291c20582e3061209ac063402f806e125c07d846d0a761b7437282c30d2209ac2058309018d009e01383fd0e7201240a1402780c60024002813100b6009c0ea802f00a601ec0b481430fd61eb4113865c80a700bc004802703aa016c25b8063000a0ff427880a90d9a1faa017c009004e0754002805b096e018c098802f00f6024c0b48143150a1eb413581ed044e053407d825d08d621d2017c1d500b612dc098833f0772078c0a187d70e2e1eb40f2822704ba186430d86210cce17c443c869100a6026419b807512c201cc18c830f011209fc163802e80a70754098822704ba187c32c861b122e186430681e5096e10940e3846b086e053c0a888d504f2133c065402780d2009c029807b0126023402a82d10676029403e4053804e033400282f501f6018c1dc889d00b6053432a8337014d009e0348005006e009c03d88e90126004c4cf8afd0166014607a8140804f01a400282f50852) (ReplayFast.packedGroup 6 0x1400687c508e21c8c003807b0a8222bc004806301061b7400780030f2e064c43c86e70b261b6c33380fd00ba1df40e580970039003e000800d0f8a001423887230f62000c2a286db0dce1b74372888f0b2621e4348800700f6018c095808303a2214c1dc899713fe02e41498109031100163e180150036004401240038002004c124802300c60024001820f025201a423889708007000400980230f8611c426987070f6209240318009000e01ec04189cf0db61b9c36e86e3115e22cc2c988790cb2007c00280850f2e153c0198a0913ae09040c98a010b22003c0eb81270cfe000c27e83e300ce04541ad80b6800b000401187c309a600240098471000e01ec12489cf0dba21e403180830dc6196400f86e70b261b6c45988af0f62001400b877d0f2e153c0198a091426064c500858502c2049c08a835b0b8d005e00080230f86004c4e786db1166005c3cb400580020924009800700f6008c3e1806308e21c1c3d8800503a200843be402389e203a4003801300f609242788063025600bc04183b902ca0214010c5350395007e50f81ac803b0cdc00e4017963e0006243800080070ee400b815a8003119c07d813301f6001c001807b01d205b43cb801f0272009c010830100020044011889d0315008e29f86db0c1a22cc087400381f604cc07d800700f6008c09c8069000605b401540278022009a00dc01b00d1001600280d8800308540004027813e0002012c4470001008e16c80008043130c000401b891a000200ac4c5000100460a980008017227c000400791720002002c433000300240008007004e13c4012853b0036119c002802700b6001c27880250002018400884b70016006429d801500f61b6c15085390efa062c3cb888b008a0a743dd401b8dc6196436e89170db6223c0038005004e13c4012805b096e12f200ac005004e016c00384f1004a000403084b70e0e1ec400a806280171c1c3d882a10e86002c00ac0150a750046003800509e2009c01280010626016c25b80c10dc6196427c84d1045607c437286910db622cc30680610e0e1ec43a18797020a2c040b3842d02dd0006002806100021df4013800700b6269436d86dd122e119c0028061000e016c25b81c7029e01343cb4001800a01843d980110002137c03d400180b6009c003800509e2009429c81ef0002062c29e86e30cb21b6c3338011003201843d987070f6212dc018848502ea124c3dd80b5013602741f0855f135a090c27d81d70a8d000600280610f6600441c680010c1e01ea000c00500c21e5c11e81e50a9e1ecc01b8011071a018c38387b1000e009c278802500b60cfc010848509261eec19b89130a760a3c36d86e70dba183433388b3005a022443c8a57043e06cc22c8aad0b72035432189c9006a054404380010035004601c800500c2001c01384f1004a016c25b87b10e0e1ecc3be8011049214ec36d86e50dc6183445986910cb207c43a187970256059c0148a09160a06d2008c4b7093201ec3a18011004500e6002802700060184003805b0f661eec3a18011092500c60138007000a016c4d286e30cb21b7448b86e70b261b6c447888b09e2009425b84d3084a015c08884d509f613e421b814f03ae0b7c18d85ad0176193c12281068053001c002805b084e03da010c05b000e001411e8145004200a2016c88b0c1a199c58e814702fe0d840c081f28053016c003846b084a0794002854f096e275c0a280a30de61bdc0ab864b0cae0492013c005002700b4080400b89ee01ea003c069003e01a40098007000a01840318029004e1df43cb84670e0e1ec4095800500b61094236853b0db61b943718691160a00c400587b28063001402d846d0a761b9434886dd122e1b6c45984250a9e1c1c03d812b0542125c01887bb07b229a420482e1099a0c2428484ad026d00c61b6809103da0d4c0a6826b0655009e0028061000e018c009802900061eec2498005025613d43728691160a1b7448b86db0006016c212860d0e0e1ec400287970a9e079411e8147049e05fc0c285df0bba01b41ab827d0af5004e0028061000e01ec031802900b61ec4124879700261ecc06086db0dc618344598105004e00fc08e81e5028e09341ea81b30da1009e02d800501821b8c08286dd122e1b6c459860d0e0e1ec42128047004e1df4337806a804f079411e8147004e0932017c08302560ac2003c005067e03cc0148063007202bc3cb800708ce0cfc017815e800f04ac02d8029000a0cfc07987b10e0e00c41dc842508da14ec36d86e70dba1b943068a5f0bae21e400386910186276c28a8405007a00ec28f80430bda157c0254039800a0924002833f01e600a40318797000a0cfc079805b0f621c1c01887b3092e00dc01c84930f76000c01fc4670ef900e6002833f01e6016c3d8870700621ecc1dc846d0a761b6c36e86e50c1a297c48b80070d2201b4135827f018e02c41848147154601aa018c3b9018201c436e402f800a0cfc07980030057124c3dd4029800a00b422a400b8cde041400580050a9e016c1ab80290bbe093a013c4a50511002e26c804a800f0edc25d806e800b001400480630016001c01380fb0f660c4c080805b096e11ec3838425139e015c36e86e50dc605340a789170d22196421b895d09f201ec2678abd0e4604ac18685c2804f03ec005805b0012)) (q (ReplayFast.packedGroup 1 0x40028007031e000c12a4005800a000c0244005800e00040c78003003214fc07e86e702be21fc03180ff0e4100060018723000203f404240018002) (ReplayFast.packedGroup 0 0x16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h58 h59 h62 h64 h73 h84 h90 h92 h94 h122 h123 h126 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4123,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1365 u59 59),(R (R Z2456 u44 44) u64 64),Z3575⟩,⟨Z451,Z1734,Z2679,Z3753⟩,⟨(R u7 Z716 7),(R u101 (R u71 Z1988 71) 101),Z2886,(R Z3901 u86 86)⟩,⟨Z1025,Z2261,Z3326,Z4038⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4142,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1471 u30 30),(R Z2486 u128 128),Z3618⟩,⟨(R Z515 u9 9),Z1818,(R u37 Z2712 37),Z3782⟩,⟨Z762,Z2036,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3944 u93 93)⟩,⟨(R Z1098 u30 30),(R u37 Z2285 37),Z3382,(R Z4056 u93 93)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4162,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1569,(R Z2567 u58 58),Z3663⟩,⟨Z587,(R u37 Z1873 37),(R u126 Z2781 126),Z3825⟩,⟨(R (R Z808 u78 78) u96 96),Z2126,(R (R (R Z3076 u44 44) u58 58) u59 59),(R (R Z3964 u78 78) u93 93)⟩,⟨(R u71 Z1165 71),(R Z2354 u62 62),Z3432,(R Z4074 u96 96)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z1632 u30 30) u64 64),(R Z2619 u59 59),Z3712⟩,⟨Z656,(R u37 Z1907 37),Z2830,Z3861⟩,⟨(R u84 Z950 84),(R (R Z2194 u44 44) u59 59),(R (R Z3232 u59 59) u64 64),(R (R Z4002 u86 86) u96 96)⟩,⟨(R u84 Z1227 84),Z2401,Z3483,Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4127,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,Z1400,(R (R Z2460 u44 44) u64 64),Z3582⟩,⟨(R (R Z461 u9 9) u26 26),(R (R Z1760 u66 66) u97 97),Z2684,Z3757⟩,⟨(R u7 Z723 7),Z2011,(R Z2906 u128 128),Z3915⟩,⟨(R Z1049 u5 5),Z2265,Z3332,Z4042⟩⟩,⟨⟨⟨Z154,Z4147,Z154,Z154⟩,Z1555,(R u57 Z2497 57),Z3633⟩,⟨(R u73 Z523 73),(R Z1839 u44 44),(R u101 Z2729 101),Z3787⟩,⟨Z770,Z2054,(R u123 (R u121 Z3029 121) 123),Z3949⟩,⟨Z1129,(R u37 Z2294 37),Z3388,(R Z4060 u93 93)⟩⟩,⟨⟨(R u7 Z315 7),Z1598,(R (R Z2591 u113 113) u122 122),Z3674⟩,⟨(R Z595 u92 92),(R u37 Z1880 37),(R u126 Z2796 126),Z3829⟩,⟨(R u1 Z827 1),(R Z2142 u58 58),(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z3969 u78 78)⟩,⟨(R u71 Z1175 71),(R u126 Z2367 126),Z3439,Z4079⟩⟩,⟨⟨(R u7 Z342 7),(R u37 (R u1 Z1678 1) 37),Z2647,Z3718⟩,⟨Z665,(R u37 Z1911 37),Z2837,Z3866⟩,⟨(R u84 Z999 84),(R Z2218 u105 105),(R Z3237 u59 59),(R Z4007 u86 86)⟩,⟨(R u57 Z1253 57),Z2409,Z3505,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4133,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1415 u20 20) u26 26),Z2470,Z3593⟩,⟨(R u90 (R u73 Z476 73) 90),Z1773,(R u84 Z2689 84),Z3762⟩,⟨(R u71 Z739 71),Z2026,(R Z2910 u128 128),Z3927⟩,⟨Z1079,Z2269,Z3338,Z4046⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4152,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1559,Z2511,Z3649⟩,⟨Z548,Z1859,Z2757,Z3801⟩,⟨Z774,Z2059,(R u123 (R u121 Z3039 121) 123),Z3953⟩,⟨(R u7 Z1139 7),Z2330,Z3397,(R Z4065 u96 96)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1603 u93 93) u96 96),Z2598,Z3696⟩,⟨Z599,(R u101 Z1889 101),Z2808,Z3835⟩,⟨Z883,(R (R Z2166 u105 105) u122 122),(R u57 Z3123 57),(R Z3973 u78 78)⟩,⟨Z1191,Z2382,Z3454,Z4091⟩⟩,⟨⟨(R u71 Z365 71),Z1725,Z2652,Z3724⟩,⟨(R Z676 u30 30),(R u101 Z1934 101),Z2859,Z3881⟩,⟨(R u84 Z1009 84),Z2253,Z3318,(R Z4011 u86 86)⟩,⟨Z1343,Z2415,Z3528,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4137,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1463,Z2479,Z3614⟩,⟨Z500,Z1799,(R u84 Z2693 84),Z3775⟩,⟨(R u71 Z751 71),Z2031,(R u57 Z2925 57),Z3937⟩,⟨Z1089,Z2276,Z3352,(R Z4051 u93 93)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4157,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1564,(R Z2563 u58 58),Z3654⟩,⟨(R Z569 u44 44),Z1867,Z2769,Z3820⟩,⟨Z780,(R u57 Z2070 57),Z3052,Z3957⟩,⟨(R u7 Z1149 7),Z2342,Z3424,(R Z4070 u96 96)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z1628 u30 30) u64 64),Z2613,Z3704⟩,⟨(R (R Z621 u5 5) u9 9),(R u101 Z1896 101),Z2817,Z3854⟩,⟨Z935,Z2170,Z3211,(R Z3977 u78 78)⟩,⟨Z1202,Z2388,Z3469,Z4101⟩⟩,⟨⟨(R u71 Z370 71),Z1729,Z2659,Z3745⟩,⟨(R u7 Z707 7),(R u37 (R u7 Z1962 7) 37),(R Z2880 u64 64),Z3885⟩,⟨(R (R u84 Z1020 84) u92 92),Z2257,Z3322,(R Z4016 u86 86)⟩,⟨Z1349,Z2434,Z3545,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4124,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1366 u59 59),(R Z2457 u44 44),Z3577⟩,⟨Z453,Z1735,(R u84 Z2680 84),Z3754⟩,⟨(R u7 Z719 7),(R u101 (R u71 Z1997 71) 101),Z2888,Z3905⟩,⟨Z1028,Z2262,Z3327,Z4039⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4143,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1472 u30 30),(R Z2487 u128 128),Z3619⟩,⟨(R Z519 u9 9),Z1819,(R u37 Z2714 37),Z3783⟩,⟨Z764,Z2048,(R u123 (R u121 Z3026 121) 123),(R Z3945 u96 96)⟩,⟨(R Z1100 u30 30),(R u37 Z2287 37),Z3384,(R Z4057 u93 93)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4164,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1571,Z2579,Z3665⟩,⟨Z590,(R u37 Z1874 37),(R u126 Z2784 126),Z3826⟩,⟨(R u1 Z814 1),(R (R Z2138 u44 44) u58 58),(R (R (R Z3077 u44 44) u59 59) u64 64),(R (R Z3965 u78 78) u96 96)⟩,⟨(R u71 Z1169 71),(R u126 Z2358 126),Z3433,(R Z4075 u96 96)⟩⟩,⟨⟨(R u7 Z339 7),(R u37 (R u1 Z1666 1) 37),Z2639,Z3713⟩,⟨Z657,(R u37 Z1908 37),Z2833,Z3862⟩,⟨(R u84 Z952 84),(R (R Z2195 u44 44) u59 59),(R (R Z3233 u59 59) u64 64),(R Z4003 u86 86)⟩,⟨(R (R Z1232 u86 86) u96 96),Z2404,Z3500,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4130,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1401,(R (R Z2461 u44 44) u64 64),Z3586⟩,⟨(R (R Z464 u9 9) u26 26),(R (R Z1761 u66 66) u97 97),Z2685,Z3758⟩,⟨(R u7 Z725 7),Z2022,(R Z2907 u128 128),Z3921⟩,⟨(R (R (R (R Z1070 u69 69) u81 81) u86 86) u93 93),Z2266,Z3333,Z4043⟩⟩,⟨⟨⟨Z156,Z4148,Z156,Z156⟩,Z1556,(R u57 Z2499 57),Z3635⟩,⟨Z526,(R Z1842 u44 44),(R (R Z2748 u113 113) u125 125),Z3789⟩,⟨Z771,Z2055,(R u123 (R u121 Z3036 121) 123),Z3950⟩,⟨(R u7 Z1132 7),Z2299,Z3390,(R Z4061 u93 93)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1600 u93 93) u96 96),(R (R Z2592 u113 113) u122 122),Z3675⟩,⟨(R Z596 u92 92),(R u37 Z1882 37),(R Z2802 u86 86),Z3830⟩,⟨Z833,(R (R Z2143 u44 44) u58 58),(R u57 Z3116 57),(R Z3970 u78 78)⟩,⟨Z1177,(R u126 Z2369 126),Z3443,Z4085⟩⟩,⟨⟨(R u7 Z343 7),Z1712,Z2648,Z3719⟩,⟨Z670,(R u37 Z1913 37),Z2839,Z3868⟩,⟨(R u84 Z1000 84),Z2250,(R u123 Z3255 123),(R Z4008 u86 86)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z2411,Z3506,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4134,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1418 u20 20) u26 26),Z2472,Z3595⟩,⟨(R u90 Z482 90),Z1787,Z2690,Z3763⟩,⟨(R u71 Z740 71),Z2028,(R Z2911 u128 128),Z3929⟩,⟨Z1080,Z2270,Z3339,Z4047⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4153,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1560,Z2541,Z3651⟩,⟨Z549,Z1862,Z2760,Z3805⟩,⟨Z775,Z2060,(R u123 (R u121 Z3040 121) 123),Z3954⟩,⟨(R u7 Z1145 7),Z2333,Z3413,(R Z4067 u96 96)⟩⟩,⟨⟨(R u71 Z330 71),Z1611,Z2600,Z3699⟩,⟨Z602,(R u101 Z1891 101),Z2811,Z3837⟩,⟨(R u90 (R u84 Z905 84) 90),(R (R Z2167 u105 105) u122 122),(R u57 Z3124 57),(R Z3974 u78 78)⟩,⟨Z1196,Z2383,Z3455,Z4093⟩⟩,⟨⟨(R u71 Z367 71),Z1726,Z2653,Z3733⟩,⟨(R Z677 u30 30),(R u101 Z1936 101),Z2862,Z3882⟩,⟨(R u84 Z1012 84),Z2254,Z3319,(R Z4012 u86 86)⟩,⟨Z1344,Z2418,Z3530,Z4116⟩⟩⟩,⟨⟨⟨⟨Z61,Z4139,Z61,Z61⟩,(R Z1468 u30 30),(R Z2482 u128 128),Z3615⟩,⟨Z503,(R (R Z1813 u67 67) u97 97),Z2694,Z3776⟩,⟨Z758,Z2033,(R u57 Z2926 57),(R Z3939 u78 78)⟩,⟨Z1092,(R u37 Z2278 37),Z3353,(R Z4053 u93 93)⟩⟩,⟨⟨⟨Z261,Z4158,Z261,Z261⟩,Z1565,Z2564,Z3656⟩,⟨(R Z570 u44 44),Z1868,Z2772,Z3821⟩,⟨Z791,(R u57 Z2076 57),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3959⟩,⟨(R u71 Z1158 71),Z2344,Z3425,(R Z4071 u96 96)⟩⟩,⟨⟨Z334,(R (R Z1629 u30 30) u64 64),(R Z2615 u59 59),Z3707⟩,⟨(R (R Z625 u5 5) u9 9),(R u101 Z1901 101),Z2821,Z3858⟩,⟨(R Z938 u20 20),Z2188,Z3225,(R Z3979 u78 78)⟩,⟨(R Z1203 u20 20),Z2389,Z3472,Z4103⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z1730,Z2661,Z3746⟩,⟨(R u7 Z710 7),(R u37 (R u7 Z1971 7) 37),(R Z2881 u64 64),Z3886⟩,⟨(R (R u84 Z1021 84) u92 92),Z2258,Z3323,(R Z4034 u93 93)⟩,⟨Z1358,Z2435,Z3548,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4125,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1367 u59 59),(R (R Z2458 u44 44) u64 64),Z3578⟩,⟨Z455,Z1749,(R u84 Z2682 84),Z3755⟩,⟨(R u7 Z720 7),(R u101 (R u71 Z1999 71) 101),Z2889,(R Z3907 u93 93)⟩,⟨Z1032,Z2263,Z3328,Z4040⟩⟩,⟨⟨⟨Z141,Z4144,Z141,Z141⟩,Z1553,(R u57 Z2490 57),Z3620⟩,⟨(R u73 Z520 73),Z1822,(R u37 Z2716 37),Z3784⟩,⟨Z768,Z2049,(R u123 (R u121 Z3027 121) 123),Z3946⟩,⟨(R Z1101 u30 30),(R u37 Z2290 37),Z3385,(R Z4058 u93 93)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4166,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1572,(R (R Z2588 u113 113) u122 122),Z3666⟩,⟨(R Z593 u92 92),(R u37 Z1875 37),(R u126 Z2790 126),Z3827⟩,⟨(R u1 Z823 1),(R (R Z2140 u44 44) u58 58),(R (R (R Z3078 u44 44) u58 58) u64 64),(R Z3966 u78 78)⟩,⟨(R u71 Z1172 71),(R u126 Z2361 126),Z3434,(R Z4076 u96 96)⟩⟩,⟨⟨(R u7 Z340 7),(R u37 (R u1 Z1672 1) 37),(R u123 Z2640 123),Z3715⟩,⟨Z659,(R u37 Z1909 37),Z2834,Z3863⟩,⟨(R (R Z969 u67 67) u81 81),(R Z2196 u59 59),(R (R Z3234 u59 59) u64 64),(R Z4005 u86 86)⟩,⟨(R u57 Z1248 57),Z2406,Z3501,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4131,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1404,Z2462,Z3589⟩,⟨(R u90 (R u73 Z469 73) 90),(R (R Z1763 u66 66) u97 97),(R u84 Z2686 84),Z3759⟩,⟨(R u71 Z733 71),Z2023,Z2908,Z3923⟩,⟨(R (R (R (R Z1074 u69 69) u81 81) u86 86) u93 93),Z2267,Z3336,Z4044⟩⟩,⟨⟨⟨Z159,Z4149,Z159,Z159⟩,Z1557,(R u57 Z2503 57),Z3644⟩,⟨(R Z544 u67 67),(R Z1843 u44 44),Z2753,Z3791⟩,⟨Z772,Z2056,(R u123 (R u121 Z3037 121) 123),Z3951⟩,⟨(R u7 Z1135 7),(R (R Z2325 u105 105) u125 125),Z3394,(R Z4062 u93 93)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1601 u93 93) u96 96),(R Z2593 u122 122),Z3689⟩,⟨(R Z597 u92 92),(R u37 Z1885 37),Z2806,Z3831⟩,⟨Z864,Z2158,(R u57 Z3117 57),(R Z3971 u78 78)⟩,⟨Z1182,(R u126 Z2372 126),Z3446,Z4087⟩⟩,⟨⟨(R u7 Z344 7),Z1723,Z2649,Z3721⟩,⟨(R Z673 u30 30),Z1931,Z2841,Z3875⟩,⟨(R u84 Z1002 84),Z2251,(R (R Z3261 u125 125) u128 128),(R Z4009 u86 86)⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2412,Z3519,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4135,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1459,Z2474,Z3596⟩,⟨Z493,Z1788,(R u84 Z2691 84),Z3764⟩,⟨(R u71 Z745 71),Z2029,(R u57 Z2923 57),Z3931⟩,⟨Z1083,Z2273,Z3341,Z4049⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4154,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1562,Z2560,Z3652⟩,⟨Z554,Z1865,Z2765,Z3806⟩,⟨Z777,Z2061,(R u123 (R u121 Z3041 121) 123),Z3955⟩,⟨(R u7 Z1146 7),Z2336,Z3415,(R Z4068 u96 96)⟩⟩,⟨⟨(R u71 Z331 71),Z1614,Z2601,Z3701⟩,⟨Z609,(R u101 Z1892 101),Z2813,Z3840⟩,⟨Z917,(R (R Z2168 u105 105) u122 122),(R u126 (R u94 Z3204 94) 126),(R Z3975 u78 78)⟩,⟨Z1197,Z2385,Z3456,Z4095⟩⟩,⟨⟨(R u71 Z368 71),Z1727,Z2655,Z3742⟩,⟨(R Z678 u30 30),(R u101 Z1937 101),Z2863,Z3883⟩,⟨(R (R u84 Z1017 84) u92 92),Z2255,Z3320,(R Z4013 u86 86)⟩,⟨Z1346,Z2430,Z3531,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4140,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1469 u30 30),(R Z2484 u128 128),Z3616⟩,⟨Z512,(R (R Z1814 u67 67) u97 97),Z2700,Z3778⟩,⟨Z759,Z2034,(R u57 Z2927 57),(R Z3941 u86 86)⟩,⟨Z1095,(R u37 Z2281 37),Z3357,(R Z4054 u93 93)⟩⟩,⟨⟨⟨Z264,Z4159,Z264,Z264⟩,Z1566,(R Z2565 u58 58),Z3658⟩,⟨(R Z571 u44 44),Z1869,(R Z2778 u62 62),Z3823⟩,⟨Z802,(R Z2086 u9 9),(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R Z3961 u78 78) u86 86)⟩,⟨(R u71 Z1161 71),Z2347,Z3427,(R Z4072 u96 96)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1630 u30 30) u64 64),(R Z2616 u59 59),Z3708⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2824,Z3859⟩,⟨(R Z940 u20 20),(R (R Z2191 u44 44) u59 59),Z3226,(R Z4000 u86 86)⟩,⟨(R Z1205 u20 20),Z2392,Z3477,Z4104⟩⟩,⟨⟨(R (R (R u73 Z436 73) u89 89) u105 105),Z1731,Z2664,Z3750⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1973 7) 37),(R Z2884 u64 64),Z3895⟩,⟨(R (R u84 Z1022 84) u92 92),Z2259,Z3324,(R Z4035 u96 96)⟩,⟨(R Z1363 u59 59),Z2437,Z3572,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4126,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1388 u89 89) u92 92),(R Z2459 u64 64),Z3579⟩,⟨Z458,Z1752,(R u84 Z2683 84),Z3756⟩,⟨(R u7 Z722 7),(R u101 (R u71 Z2000 71) 101),Z2901,(R Z3909 u96 96)⟩,⟨(R Z1046 u5 5),Z2264,Z3331,Z4041⟩⟩,⟨⟨⟨Z152,Z4146,Z152,Z152⟩,Z1554,(R u57 Z2493 57),Z3632⟩,⟨(R u73 Z522 73),Z1831,Z2722,Z3786⟩,⟨Z769,Z2051,(R u123 (R u121 Z3028 121) 123),Z3948⟩,⟨(R Z1102 u30 30),(R u37 Z2291 37),Z3386,(R Z4059 u93 93)⟩⟩,⟨⟨(R u7 Z314 7),Z1597,(R (R Z2589 u113 113) u122 122),Z3670⟩,⟨Z594,(R u37 Z1879 37),(R u126 Z2793 126),Z3828⟩,⟨(R u1 Z825 1),(R (R Z2141 u44 44) u58 58),(R u123 Z3086 123),(R Z3968 u78 78)⟩,⟨(R u71 Z1174 71),Z2366,Z3437,(R Z4078 u96 96)⟩⟩,⟨⟨(R u7 Z341 7),(R u37 (R u1 Z1677 1) 37),(R Z2643 u113 113),Z3716⟩,⟨Z663,(R u37 Z1910 37),Z2836,Z3864⟩,⟨(R u84 Z997 84),(R u123 Z2213 123),(R (R Z3236 u59 59) u64 64),(R Z4006 u86 86)⟩,⟨(R u57 Z1250 57),Z2408,Z3503,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4132,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1413,Z2463,Z3591⟩,⟨(R u73 Z470 73),Z1765,(R u84 Z2688 84),Z3760⟩,⟨(R u71 Z736 71),Z2025,(R Z2909 u128 128),Z3925⟩,⟨Z1077,Z2268,Z3337,Z4045⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4150,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1558,(R u57 Z2506 57),Z3645⟩,⟨Z546,(R Z1844 u44 44),Z2754,Z3792⟩,⟨Z773,Z2057,(R u123 (R u121 Z3038 121) 123),Z3952⟩,⟨(R u7 Z1137 7),Z2329,Z3395,(R Z4064 u93 93)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1602 u93 93) u96 96),Z2594,Z3690⟩,⟨(R Z598 u92 92),(R u37 (R Z1888 u5 5) 37),Z2807,Z3833⟩,⟨Z871,(R (R Z2164 u105 105) u122 122),(R u57 Z3118 57),(R Z3972 u78 78)⟩,⟨Z1184,(R Z2377 u78 78),Z3452,Z4089⟩⟩,⟨⟨Z360,Z1724,Z2650,Z3722⟩,⟨(R Z675 u30 30),(R u101 Z1932 101),Z2858,Z3880⟩,⟨(R u84 Z1008 84),Z2252,Z3317,(R Z4010 u86 86)⟩,⟨Z1341,Z2414,Z3524,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4136,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1461,Z2476,Z3613⟩,⟨Z499,Z1791,(R u84 Z2692 84),Z3767⟩,⟨(R u71 Z748 71),Z2030,(R u57 Z2924 57),Z3933⟩,⟨Z1088,Z2274,Z3351,(R (R Z4050 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4155,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1563,(R Z2562 u58 58),Z3653⟩,⟨(R Z568 u44 44),Z1866,Z2766,Z3810⟩,⟨Z778,(R u57 Z2067 57),(R u123 Z3050 123),Z3956⟩,⟨(R u7 Z1148 7),Z2340,Z3420,(R Z4069 u96 96)⟩⟩,⟨⟨(R u71 Z332 71),(R Z1627 u30 30),Z2607,Z3703⟩,⟨(R (R Z620 u5 5) u9 9),(R u101 Z1895 101),Z2815,Z3841⟩,⟨Z932,(R Z2169 u122 122),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),(R Z3976 u78 78)⟩,⟨Z1198,Z2386,Z3458,Z4097⟩⟩,⟨⟨(R u71 Z369 71),Z1728,Z2658,Z3743⟩,⟨Z705,(R u101 Z1939 101),Z2875,Z3884⟩,⟨(R (R u84 Z1018 84) u92 92),Z2256,Z3321,(R Z4014 u86 86)⟩,⟨Z1347,Z2432,Z3534,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4141,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1470 u30 30),(R Z2485 u128 128),Z3617⟩,⟨(R Z514 u9 9),(R (R Z1817 u67 67) u97 97),(R u37 Z2703 37),Z3780⟩,⟨Z761,Z2035,(R u57 Z2928 57),Z3943⟩,⟨(R Z1097 u30 30),(R u37 Z2284 37),Z3359,(R Z4055 u93 93)⟩⟩,⟨⟨⟨Z267,Z4161,Z267,Z267⟩,Z1568,(R Z2566 u58 58),Z3661⟩,⟨(R Z572 u44 44),Z1870,Z2780,Z3824⟩,⟨(R (R Z805 u78 78) u96 96),Z2117,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z3963 u78 78)⟩,⟨(R u71 Z1163 71),(R Z2353 u62 62),Z3428,(R Z4073 u96 96)⟩⟩,⟨⟨(R u7 Z336 7),(R Z1631 u64 64),(R Z2618 u59 59),Z3710⟩,⟨Z653,(R u37 Z1906 37),Z2829,Z3860⟩,⟨(R u84 Z948 84),(R (R Z2193 u44 44) u59 59),Z3231,(R (R Z4001 u86 86) u93 93)⟩,⟨(R u84 Z1215 84),Z2394,Z3479,Z4105⟩⟩,⟨⟨Z440,Z1732,(R u84 Z2677 84),Z3752⟩,⟨(R u7 Z714 7),(R u37 (R u7 Z1974 7) 37),(R Z2885 u64 64),(R Z3897 u78 78)⟩,⟨Z1023,Z2260,Z3325,Z4036⟩,⟨(R Z1364 u59 59),Z2439,Z3574,Z4122⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
