import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2440995 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1597519) (lf 155653) (lf 155653)) (lf 3154452519) (lf 1486246157188972620) (lf 1144045712696787118)) (node (lf 918828892453707908) (lf 130304007577765) (lf 6376054807) (lf 140204578693311)) (node (lf 963857191810515078) (lf 32988905898004) (lf 69825498701911) (lf 3293509)) (node (lf 15100813471) (lf 12819308705) (lf 9076870068535266394278) (lf 98966515908636))) (node (node (node (lf 2483101701) (lf 138551887888456) (lf 2483101701) (lf 2483101701)) (lf 26391030841380) (lf 14027432133) (lf 2023603)) (node (lf 3288604689) (lf 11879702699) (lf 794711) (lf 3219847)) (node (lf 102815008792731) (lf 1531963) (lf 1843297) (lf 3342687)) (node (lf 3615787041520735256611) (lf 1859779) (lf 16040960235) (lf 13087604776))) (node (node (node (lf 1630343) (lf 117661971955796) (lf 1630343) (lf 1630343)) (lf 8560081976655523119240) (lf 1958095) (lf 8389615675)) (node (lf 10403111059) (lf 3288702993) (lf 549490837693284378) (lf 3260687)) (node (lf 1302559) (lf 9224227823600260169882) (lf 13060772241828668530722) (lf 11543830572)) (node (lf 24741763391493) (lf 125908377247941) (lf 7315693645) (lf 13892943916))) (node (node (node (lf 110511187435657) (lf 138553766936676) (lf 110511187435657) (lf 110511187435657)) (lf 129205167055019) (lf 6107603027) (lf 68727732019261)) (node (lf 83418980732527781374738436) (lf 483379) (lf 15101239453) (lf 3260715)) (node (lf 14966579355) (lf 4228341791) (lf 130307497435301) (lf 94568200896536)) (node (lf 99517413531813) (lf 4899528713) (lf 1135037413930598572) (lf 125356405981236)))) (node (node (node (node (lf 1106053) (lf 15033983072) (lf 1106053) (lf 1106053)) (lf 6912532515) (lf 1925325) (lf 7382859856)) (node (lf 1216014783430770704) (lf 1062946280693907596) (lf 52232641372183) (lf 9445881521099733975230)) (node (lf 101715094462601) (lf 12148162724) (lf 105784551419033653416149022) (lf 3342663)) (node (lf 10805813393) (lf 12416589985) (lf 9076870067985174806694) (lf 10469629980))) (node (node (node (lf 4630814725) (lf 14362001487) (lf 4630814725) (lf 4630814725)) (lf 97318121824421) (lf 13758931085) (lf 1859795)) (node (lf 11879456909) (lf 11745452199) (lf 712729) (lf 3285391)) (node (lf 120409073868947) (lf 4501284810151336165402) (lf 15101321377) (lf 3342691)) (node (lf 11476983971) (lf 55531042054213) (lf 16846282987) (lf 116559507521576))) (node (node (node (lf 40134925950981) (lf 138552693194836) (lf 40134925950981) (lf 40134925950981)) (lf 1400875) (lf 5436448785) (lf 8255266875)) (node (lf 945853788618670227) (lf 11879702701) (lf 1794203) (lf 3227927)) (node (lf 2080595991) (lf 33539064438813) (lf 15772475619) (lf 13422878792)) (node (lf 55528088969221) (lf 8412670172895966150788) (lf 7315497005) (lf 125355869110316))) (node (node (node (lf 24740957921293) (lf 139654889193596) (lf 24740957921293) (lf 24740957921293)) (lf 1053944579064422562) (lf 14430150867) (lf 8389492796)) (node (lf 1677910035) (lf 12550840499) (lf 16980287693) (lf 3326257)) (node (lf 8191210140627843104918) (lf 8523341871) (lf 1044961022799544484) (lf 109961363914776)) (node (lf 125906229469349) (lf 114912455614601) (lf 1957999) (lf 13087752250)))) (node (node (node (node (lf 1204359) (lf 17047249022) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 1925315) (lf 1007715)) (node (lf 1302663) (lf 3288719399) (lf 1108007568553951430) (lf 141304359002337)) (node (lf 101165338640520) (lf 3355754518) (lf 123710025162911) (lf 3260747)) (node (lf 123705863905425) (lf 140750240546992) (lf 128108474212521) (lf 123155772080156))) (node (node (node (lf 13221568645) (lf 15301640271) (lf 13221568645) (lf 13221568645)) (lf 128104984289447) (lf 1695823) (lf 17114783975)) (node (lf 14026940553) (lf 16040452263) (lf 696345) (lf 3178761)) (node (lf 33537051025429) (lf 105015911211163) (lf 17248821409) (lf 3285391)) (node (lf 8338730055520019054755) (lf 11953868503918762827780) (lf 1941613) (lf 126455112319016))) (node (node (node (lf 9740205143287027277828) (lf 126458199326806) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 10994736874783114616866) (lf 101553310987325458780586000) (lf 16980599003)) (node (lf 29139004497941) (lf 11879686289) (lf 15101288661) (lf 3244315)) (node (lf 6375858207) (lf 68723570810925) (lf 59930162520133) (lf 14362402902)) (node (lf 88255274378863047984037892) (lf 1468229559387799623) (lf 139104127639781) (lf 102266661453876))) (node (node (lf 86321394720901) (lf 33538393350181) (lf 14430134419) (lf 2089087)) (node (lf 5838659603) (lf 12550824083) (lf 1135030266031145164) (lf 3309885)) (node (lf 18143888220177) (lf 12819325087) (lf 60480052543558) (lf 117657945423896)) (node (lf 125905692565637) (lf 936859236700815496) (lf 7449927727) (lf 116560715481146)))) (node (node (node (node (lf 1597603) (lf 117661166649416) (lf 1597603) (lf 1597603)) (lf 1035923583082487942) (lf 5436448837) (lf 67076786634802)) (node (lf 927837191354318982) (lf 7449468971) (lf 1108007568553853078) (lf 141304291885280)) (node (lf 32437673631771) (lf 12416622745) (lf 140202699579551) (lf 3342673)) (node (lf 2617548835) (lf 140749837828256) (lf 128108407095464) (lf 139648446742556))) (node (node (node (lf 882795696314450053) (lf 16912449615) (lf 882795696314450053) (lf 882795696314450053)) (lf 128104984289417) (lf 909391) (lf 2056315)) (node (lf 1204243) (lf 3288719405) (lf 598041) (lf 3244301)) (node (lf 88521223397517) (lf 1126004372998078634) (lf 7181475939) (lf 3219847)) (node (lf 55528088969251) (lf 112713432342661) (lf 68726792478821) (lf 102266124582956))) (node (node (node (lf 92919001325701) (lf 126458870415456) (lf 92919001325701) (lf 92919001325701)) (lf 102815948431523) (lf 941365585509941392) (lf 17114816699)) (node (lf 29139004465157) (lf 434227) (lf 14698586269) (lf 3211559)) (node (lf 12819112095) (lf 11658900734477227950124) (lf 59380406452260) (lf 16912539772)) (node (lf 125905424130211) (lf 8486466157489704943750) (lf 139104127590573) (lf 13893009460))) (node (node (lf 95118293049477) (lf 97318390292645) (lf 5704818709) (lf 69827176415294)) (node (lf 118207768879251) (lf 32988906012708) (lf 1135026967093543068) (lf 3350935)) (node (lf 10805829789) (lf 140200551866543) (lf 135805726957799) (lf 138548666662936)) (node (lf 8412526037914533249156) (lf 647245) (lf 131407411994799) (lf 126456320278586))))) (node (node (node (node (node (lf 286725) (lf 1695939) (lf 286725) (lf 286725)) (lf 56628003282983) (lf 1695949) (lf 1144045712428351662)) (node (lf 647185) (lf 792728653582860428) (lf 5839052823) (lf 140204310257855)) (node (lf 1253401) (lf 101167217918116) (lf 69825498701855) (lf 3342661)) (node (lf 88521223381137) (lf 17248542905) (lf 8781695141208057757862) (lf 102265050841116))) (node (node (node (lf 4630585349) (lf 139651399532616) (lf 4630585349) (lf 4630585349)) (lf 22542538801160) (lf 1712333) (lf 2056419)) (node (lf 5436219409) (lf 11879702695) (lf 6510272537) (lf 3227907)) (node (lf 102814874558611) (lf 2287666513556575436826) (lf 53332622835744) (lf 3195235)) (node (lf 11208532131) (lf 1613893) (lf 15906726115) (lf 109962437656616))) (node (node (node (lf 1122313) (lf 123159530176596) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 1712209) (lf 8523833451)) (node (lf 12013723795) (lf 3288670225) (lf 1827035) (lf 3326223)) (node (lf 2214846487) (lf 33539064504365) (lf 15504023779) (lf 12080701492)) (node (lf 55528357437477) (lf 125908377182341) (lf 7315693613) (lf 116559775957036))) (node (node (node (lf 110512261177481) (lf 139653278580836) (lf 110512261177481) (lf 110512261177481)) (lf 129205167022243) (lf 5704933395) (lf 8389607532)) (node (lf 83418980840614172431630340) (lf 417827) (lf 16980385997) (lf 3309867)) (node (lf 12819095703) (lf 8523341883) (lf 1062977070778040516) (lf 98966247473176)) (node (lf 95119098552453) (lf 44535120437257) (lf 1067481769849749676) (lf 126455917625396)))) (node (node (node (node (lf 1204357) (lf 15302418532) (lf 1204357) (lf 1204357)) (lf 6912598055) (lf 1794255) (lf 7382859824)) (node (lf 1302673) (lf 1062944631225090188) (lf 122609976533143) (lf 9445881521099197104318)) (node (lf 828750302635278472) (lf 12349513892) (lf 123710025195735) (lf 3162443)) (node (lf 123705863938193) (lf 17248493745) (lf 128108608659657) (lf 13892812828))) (node (node (node (lf 2508919334607006007301) (lf 14362992726) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 101716168335525) (lf 1941709) (lf 1859763)) (node (lf 14026940557) (lf 12819226795) (lf 794709) (lf 3293443)) (node (lf 981871590655615122) (lf 4501275802401721630746) (lf 141302345490641) (lf 3162479)) (node (lf 12013854883) (lf 46734143692805) (lf 16040943787) (lf 117659019165736))) (node (node (node (lf 22541666230281) (lf 139652204838996) (lf 22541666230281) (lf 22541666230281)) (lf 32438747504683) (lf 6510223433) (lf 8255135803)) (node (lf 29138736029715) (lf 11879702697) (lf 14967070931) (lf 3277079)) (node (lf 6375596059) (lf 68723570860077) (lf 15504007331) (lf 1105999)) (node (lf 29140078338053) (lf 1630279) (lf 68726792429645) (lf 126455380754476))) (node (node (lf 24740957888517) (lf 1417261) (lf 14698586323) (lf 16980599021)) (node (lf 2080579607) (lf 12148170915) (lf 14295867549) (lf 3195197)) (node (lf 1318945) (lf 8523341855) (lf 1062975421309026468) (lf 10201194520)) (node (lf 125905424130181) (lf 128106595147913) (lf 7449960551) (lf 109963645616186)))) (node (node (node (node (lf 1335431) (lf 13422420040) (lf 1335431) (lf 1335431)) (lf 127005338427555) (lf 1925339) (lf 1007667)) (node (lf 1433759) (lf 4228259887) (lf 999917328870719638) (lf 17249067261)) (node (lf 828750302635278472) (lf 4161060886) (lf 140202833862815) (lf 3293515)) (node (lf 15100813465) (lf 140750240546976) (lf 128108541542600) (lf 125354795368476))) (node (node (node (lf 11074117765) (lf 15302516836) (lf 11074117765) (lf 11074117765)) (lf 101716168335497) (lf 663631) (lf 17114783959)) (node (lf 11879587985) (lf 16040583343) (lf 794697) (lf 3211529)) (node (lf 33537319477269) (lf 102816351084699) (lf 1153045214564843680) (lf 3309935)) (node (lf 1351717) (lf 11953940565911115702276) (lf 7315742821) (lf 138549740404776))) (node (node (node (lf 9740205152083657170948) (lf 138552827412566) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 10994736881380318609451) (lf 123709085556937) (lf 16980598971)) (node (lf 46731190542357) (lf 11879653521) (lf 16980386011) (lf 3244321)) (node (lf 3468267126628559306774) (lf 68723570810909) (lf 59380406698052) (lf 15033491552)) (node (lf 88255274414894044026257412) (lf 127008023060679) (lf 130307900350637) (lf 13087703092))) (node (node (lf 95117487743109) (lf 59927477723173) (lf 14698569875) (lf 69826438225983)) (node (lf 5838725143) (lf 837768498751226002) (lf 1008926177527169180) (lf 3326269)) (node (lf 53328528777233) (lf 17114325179) (lf 60480052543526) (lf 123155503644696)) (node (lf 125906229436549) (lf 1044945627757707400) (lf 8523735087) (lf 117660227125306)))) (node (node (node (node (lf 873787397950718084) (lf 123158724870216) (lf 873787397950718084) (lf 873787397950718084)) (lf 1035923583015338118) (lf 7315529805) (lf 2056439)) (node (lf 1187857) (lf 4228243495) (lf 9076798001593970114710) (lf 3162371)) (node (lf 32437539397651) (lf 101716973658265) (lf 8265145767599913156766) (lf 3277139)) (node (lf 2885984291) (lf 1614019) (lf 1925227) (lf 94569274638376))) (node (node (node (lf 1122439) (lf 16913129596) (lf 1122439) (lf 1122439)) (lf 128105521160329) (lf 1712335) (lf 8523849851)) (node (lf 1543675923) (lf 3288719401) (lf 1794139) (lf 3162383)) (node (lf 10805813403) (lf 1126004372998078618) (lf 6778806307) (lf 10201653272)) (node (lf 29140078338083) (lf 125908377215173) (lf 59930565189677) (lf 13087637548))) (node (node (node (lf 110511187370117) (lf 138553498501216) (lf 110511187370117) (lf 110511187370117)) (lf 129204227498147) (lf 1008921229322190992) (lf 16846250171)) (node (lf 46731190509573) (lf 3959857203) (lf 16980336797) (lf 3227943)) (node (lf 14966595743) (lf 11658900734477227884572) (lf 130307766132933) (lf 17046757502)) (node (lf 99517413499043) (lf 1646665) (lf 130307497500845) (lf 116560312827956))) (node (node (lf 112711552966797) (lf 97318390292621) (lf 14295916741) (lf 69826371108926)) (node (lf 118208171548823) (lf 32988906012692) (lf 1135030265628426396) (lf 3178821)) (node (lf 123705863954589) (lf 140200551866527) (lf 131407277777095) (lf 139648178307096)) (node (lf 1368103) (lf 745551) (lf 140203773485231) (lf 138550948364346))))) (node (node (node (node (node (lf 286739) (lf 14228676692) (lf 286739) (lf 286739)) (lf 6912548903) (lf 1679555) (lf 7449976881)) (node (lf 647199) (lf 1062946280693907620) (lf 52232641470487) (lf 9445881521099734106334)) (node (lf 13745439023113) (lf 12349513906) (lf 69825364451415) (lf 3211591)) (node (lf 10805813401) (lf 17248542897) (lf 9076843046387410583718) (lf 13087506460))) (node (node (node (lf 2483200005) (lf 14227767375) (lf 2483200005) (lf 2483200005)) (lf 26391030841352) (lf 1679557) (lf 2056403)) (node (lf 2951695242168969035784) (lf 12819243183) (lf 712777) (lf 3252619)) (node (lf 120409073885339) (lf 4501284810151336230954) (lf 15101321425) (lf 3228003)) (node (lf 11476967587) (lf 46734412161093) (lf 15906726059) (lf 11274936360))) (node (node (node (lf 22541129293829) (lf 125358553464916) (lf 22541129293829) (lf 22541129293829)) (lf 8560118009301034123400) (lf 5436448841) (lf 8523833435)) (node (lf 12013756563) (lf 11215841098488869093392) (lf 1794259) (lf 3178773)) (node (lf 4228128799) (lf 33539064504349) (lf 15772459235) (lf 12483354682)) (node (lf 29139809902597) (lf 7822338331541218279556) (lf 8389501005) (lf 117659287601196))) (node (node (node (lf 110512261243017) (lf 138553901154406) (lf 110512261243017) (lf 110512261243017)) (lf 837765199746654370) (lf 6107586579) (lf 68727664902204)) (node (lf 1237015) (lf 417811) (lf 15101173917) (lf 3178801)) (node (lf 14966579351) (lf 69823216705583) (lf 1062977070778040484) (lf 102264782405656)) (node (lf 125905692598437) (lf 360328107062231048) (lf 1135037413930401964) (lf 138550545711156)))) (node (node (node (node (lf 1335429) (lf 15436636262) (lf 1335429) (lf 1335429)) (lf 10847144907794660253730) (lf 1925327) (lf 7382630448)) (node (lf 1433745) (lf 1062946280693858444) (lf 135804653068439) (lf 9445881518900173848766)) (node (lf 87971199107208) (lf 4161159206) (lf 140202833862875) (lf 3195211)) (node (lf 15100813469) (lf 17248428193) (lf 128108608659625) (lf 116558702215196))) (node (node (node (lf 9463472261) (lf 15033172047) (lf 9463472261) (lf 9463472261)) (lf 92919941079177) (lf 1679501) (lf 1728691)) (node (lf 10805715081) (lf 16040452267) (lf 6510256153) (lf 3326211)) (node (lf 981886983952621714) (lf 4501284809600976371738) (lf 141302345490593) (lf 3211631)) (node (lf 15235080355) (lf 55531042086981) (lf 15772442795) (lf 123156577386536))) (node (node (node (lf 40134926016521) (lf 123159664394326) (lf 40134926016521) (lf 40134926016521)) (lf 32438613270563) (lf 5436416017) (lf 17114833147)) (node (lf 29139004465171) (lf 11879686313) (lf 16846151899) (lf 3326231)) (node (lf 4228112407) (lf 68723570860061) (lf 15772442787) (lf 1695879)) (node (lf 55528894341157) (lf 56630687899719) (lf 68726792429613) (lf 138550008840236))) (node (node (lf 42334217805837) (lf 26941055131685) (lf 14295916691) (lf 17249050861)) (node (lf 5838675991) (lf 12148170899) (lf 16980287645) (lf 3244349)) (node (lf 18144022470681) (lf 11732696719070832476190) (lf 1062977070777794724) (lf 13892780056)) (node (lf 99517413499013) (lf 128107132035209) (lf 8523735147) (lf 12482895930)))) (node (node (node (node (lf 1335443) (lf 13893173320) (lf 1335443) (lf 1335443)) (lf 783718705347707014) (lf 1053962173398220994) (lf 811091)) (node (lf 1695903) (lf 7449485359) (lf 1108007568553951382) (lf 17249067233)) (node (lf 101165808427144) (lf 34088216215574) (lf 140202699612375) (lf 3342667)) (node (lf 15100813457) (lf 140750240481440) (lf 128108541542568) (lf 126454307012636))) (node (node (node (lf 13221601413) (lf 15435874383) (lf 13221601413) (lf 13221601413)) (lf 97318121808009) (lf 647239) (lf 16577781975)) (node (lf 14027202705) (lf 8781505959783715651750) (lf 6510157849) (lf 3227913)) (node (lf 270233571774644244) (lf 138001260044443) (lf 1859683) (lf 3252619)) (node (lf 24741763391523) (lf 117111747322053) (lf 8389501035) (lf 139649252048936))) (node (node (node (lf 84122371432581) (lf 139652339056726) (lf 84122371432581) (lf 84122371432581)) (lf 102816082665643) (lf 123709085524113) (lf 17114816747)) (node (lf 29138736029701) (lf 797232803100295312) (lf 15101288605) (lf 3227941)) (node (lf 10805829787) (lf 68723570745373) (lf 59380406698020) (lf 15301927012)) (node (lf 95119098552483) (lf 7896134315035445444742) (lf 139104127639725) (lf 109963242962996))) (node (node (lf 95118293082253) (lf 3984766962290204688420) (lf 1744981) (lf 69827176546398)) (node (lf 10256777031044749778962) (lf 1482805) (lf 1135030266031145116) (lf 3277119)) (node (lf 10625756950164884652056) (lf 17114325167) (lf 56631426072614) (lf 125354526933016)) (node (lf 6641602578041397330052) (lf 1044949476249747592) (lf 110621361574202983892762670) (lf 123157785346106)))) (node (node (node (node (lf 1089541) (lf 125357748158536) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 7315497029) (lf 2023651)) (node (lf 3288473609) (lf 7449468967) (lf 712789) (lf 3187075)) (node (lf 50031738724379) (lf 12416524441) (lf 9371954918371161129118) (lf 3277151)) (node (lf 6644080675) (lf 1630403) (lf 7449960491) (lf 98967321215016))) (node (node (node (lf 1237127) (lf 17046683727) (lf 1237127) (lf 1237127)) (lf 6789194545579406164104) (lf 1695943) (lf 8389615723)) (node (lf 5570207763) (lf 26941055115281) (lf 6376087635) (lf 3211535)) (node (lf 10537361549) (lf 1126004372998013082) (lf 7181492323) (lf 10470088732)) (node (lf 55528894275619) (lf 117111478853765) (lf 68726792478765) (lf 109962706092076))) (node (node (node (lf 110512261111941) (lf 139653010145376) (lf 110512261111941) (lf 110512261111941)) (lf 129205167038635) (lf 1728595) (lf 16846119099)) (node (lf 46732801187861) (lf 3557187619) (lf 15101239501) (lf 3309863)) (node (lf 10671579287) (lf 1564735) (lf 130307766132901) (lf 85772107743256)) (node (lf 125905692565667) (lf 40136939708425) (lf 139104127393965) (lf 117659824472116))) (node (node (lf 918820095555379332) (lf 95119232770189) (lf 14295908548) (lf 572024230268092478)) (node (lf 711652314142883974) (lf 29140413874196) (lf 1826911) (lf 3195205)) (node (lf 10805829785) (lf 1144019321196232862) (lf 128108608413863) (lf 92369446043676)) (node (lf 2751782947) (lf 876623) (lf 140203773452463) (lf 139650460008506))))) (node (node (node (node (node (lf 141839281831940) (lf 14362894422) (lf 141839281831940) (lf 141839281831940)) (lf 3154436131) (lf 1794253) (lf 7449747505)) (node (lf 647215) (lf 8707655931444491223180) (lf 47834326425623) (lf 9445881521099734106302)) (node (lf 144128933447761928) (lf 101167217918116) (lf 69825364451359) (lf 3227975)) (node (lf 123705863938201) (lf 17248542881) (lf 9076870068535266164902) (lf 109961632350236))) (node (node (node (lf 4630683653) (lf 14228774996) (lf 4630683653) (lf 4630683653)) (lf 26391030824968) (lf 15906480325) (lf 2056371)) (node (lf 9731940489) (lf 16040468655) (lf 5839069209) (lf 3260675)) (node (lf 102815008776339) (lf 4501284810151336230938) (lf 17248821471) (lf 3309923)) (node (lf 12013838499) (lf 55530505183301) (lf 16040943843) (lf 13892911144))) (node (node (node (lf 22541666164741) (lf 126458065109076) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034107016) (lf 6510223437) (lf 8523833403)) (node (lf 14161240211) (lf 97318524526761) (lf 2056411) (lf 3211543)) (node (lf 6375612447) (lf 68723570860085) (lf 15369789603) (lf 1597575)) (node (lf 55528894308389) (lf 8412634141899923931268) (lf 8389500973) (lf 123156845821996))) (node (node (node (lf 7379454313395251101828) (lf 139653412798566) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053937981860438178) (lf 12470404365078758055954) (lf 8389607484)) (node (lf 17044108140563) (lf 3959840803) (lf 16980385949) (lf 3244337)) (node (lf 14966841503) (lf 69823216705567) (lf 8707908163813707907236) (lf 13087473688)) (node (lf 99517145063557) (lf 110514274869385) (lf 1135037413527748780) (lf 139650057355316)))) (node (node (node (node (lf 1597573) (lf 16913031292) (lf 1597573) (lf 1597573)) (lf 127004935774371) (lf 1794243) (lf 7248412720)) (node (lf 1695889) (lf 3288719403) (lf 135804116066455) (lf 9408965512754617893054)) (node (lf 101165808427158) (lf 4161159190) (lf 140202833862871) (lf 3244363)) (node (lf 10805780625) (lf 104465954111648) (lf 128108608430249) (lf 117658213859356))) (node (node (node (lf 11074084997) (lf 15034081376) (lf 11074084997) (lf 11074084997)) (lf 97318121824393) (lf 15906480269) (lf 1126035161941164210)) (node (lf 11879456905) (lf 12819226791) (lf 696393) (lf 3350935)) (node (lf 1286173) (lf 105015911276699) (lf 17248821457) (lf 3244399)) (node (lf 15235113123) (lf 55531042021381) (lf 9224444023324234498218) (lf 125355600674856))) (node (node (node (lf 40134926082057) (lf 125358687682646) (lf 40134926082057) (lf 40134926082057)) (lf 58827831877675) (lf 6510223377) (lf 16980599019)) (node (lf 46732801122323) (lf 97318390276241) (lf 14967070875) (lf 3195163)) (node (lf 6375596055) (lf 33538661785629) (lf 1876069) (lf 14228185172)) (node (lf 55528894275589) (lf 1468220762757857351) (lf 68726792233005) (lf 139649520484396))) (node (node (lf 9887797121271134789636) (lf 59926403964965) (lf 14698602707) (lf 140754468946156)) (node (lf 2080563219) (lf 12550824099) (lf 16980222109) (lf 3277117)) (node (lf 53328528793625) (lf 12819325103) (lf 1892455) (lf 116558433779736)) (node (lf 125906229502117) (lf 1044949476249747652) (lf 8523735143) (lf 13893058618)))) (node (node (node (node (lf 1597587) (lf 116561655005256) (lf 1597587) (lf 1597587)) (lf 1035920284480454790) (lf 1679437) (lf 811059)) (node (lf 1695919) (lf 4228243499) (lf 1108003719927611542) (lf 17249050849)) (node (lf 1269787) (lf 12416622761) (lf 140202699612319) (lf 3244369)) (node (lf 1335331) (lf 1153025970560958624) (lf 128108541313192) (lf 138548935098396))) (node (node (node (lf 13221798021) (lf 15436734566) (lf 13221798021) (lf 13221798021)) (lf 101716168319113) (lf 778319) (lf 139654554501334)) (node (lf 7674638256168252833928) (lf 1450033) (lf 794649) (lf 3326217)) (node (lf 270233571774595084) (lf 855786745484361882) (lf 6913040483) (lf 3187075)) (node (lf 29139809902627) (lf 125907840344261) (lf 7315742765) (lf 98967589650476))) (node (node (node (lf 92918464454789) (lf 125359358771296) (lf 92918464454789) (lf 92918464454789)) (lf 129204361732267) (lf 1008921229322191048) (lf 17114816731)) (node (lf 46732801155093) (lf 1466419) (lf 16980336853) (lf 3326245)) (node (lf 10805829783) (lf 11658617006051033448476) (lf 55531914428452) (lf 15436144742)) (node (lf 99517145063587) (lf 8486430125394151096454) (lf 139104127590605) (lf 12080242740))) (node (node (lf 112711552868493) (lf 3984766962290204639244) (lf 46734814781461) (lf 69827176546366)) (node (lf 87421443301523) (lf 33538661834773) (lf 1135030266031079580) (lf 3326271)) (node (lf 88521357631641) (lf 17114325151) (lf 60480052314150) (lf 126454038577176)) (node (lf 8412490009117514285188) (lf 1044949476249731208) (lf 140203773485287) (lf 125356808634426)))) (node (node (node (node (lf 1409359877) (lf 126457259802696) (lf 1409359877) (lf 1409359877)) (lf 26940786647049) (lf 486432745389064204) (lf 2023635)) (node (lf 5435957257) (lf 7449600047) (lf 5839167513) (lf 3195139)) (node (lf 10404368998033204142098) (lf 101716906541208) (lf 9371950412022486253726) (lf 3318163)) (node (lf 2886000675) (lf 1728707) (lf 4501501009324950700074) (lf 102265856147496))) (node (node (node (lf 1368199) (lf 17047347326) (lf 1368199) (lf 1368199)) (lf 8560118009301034123428) (lf 1827023) (lf 8389615707)) (node (lf 1812127763) (lf 3288703017) (lf 6376087579) (lf 3244303)) (node (lf 87971467575436) (lf 1126002723126591642) (lf 6913024035) (lf 11275395112)) (node (lf 29140078370853) (lf 125907571875973) (lf 8389501029) (lf 11543371820))) (node (node (node (lf 92919001391241) (lf 126459138850916) (lf 92919001391241) (lf 92919001391241)) (lf 102816082649251) (lf 5839167571) (lf 2072701)) (node (lf 46732801122309) (lf 3557187603) (lf 16980386005) (lf 3195179)) (node (lf 12819095707) (lf 4228341807) (lf 128108474179749) (lf 92369177608216)) (node (lf 125906229436579) (lf 44535120453641) (lf 1135037413930598604) (lf 123157382692916))) (node (node (lf 918828891648401540) (lf 130303739125925) (lf 1761367) (lf 141304358887647)) (node (lf 963857191877664902) (lf 270245118056103956) (lf 69825498701915) (lf 3227973)) (node (lf 123705863954585) (lf 12819308721) (lf 9076870068535266394310) (lf 94568469331996)) (node (lf 56627600613411) (lf 876635) (lf 1076488969238724782) (lf 13423370312))))))
set_option maxRecDepth 524288 in
private def p2440995 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x132419d4a2b8806102c2784a2986ba276c3ad88ef0ff9289e05b842d00ea13e21e4c39b079128961ae839494470dcc1ca4a218fd222943c14a1f807a00ec39e81870e75287609784f894370c741cc4a1985b2224250bc91901320b241ca4a1580f204f448a833e88ef185423b8556942703e424a4a1183ca283e2a185688acf07942a18566941b06140c984f4941703940854a0982c60262503c4c5098612424f9c42508460fba456c5e91159239e1c9839902c6239a43cc6950c66143c299842308aa21e44f94a05888210fc3d388370d160d744b84a03839a06fc3d74a0185b222624ffc6250d0927f63d088a50ef927ee1cd839d07dd27e60df89ba93ef0b4c47349f588aa14ca4f9c9190d11241e48385fe93e31274299843f0a1e144c3a880988d1b017c05b468b8d1a186c345487f881221fa118c231071d27be02d859693db101420784f093d70d444f448838896183a27dc883021513d627d840709e9256602e895893d3171c33449e78c76199a4f2c0e509fa12524f1c5ab04cd27860ea82590505277e12c81b093bb24ec17d49db8c7619e234dc7370d36001a37fc7350dfd2766148860a93af019412249d58896183235ac7350d69258e312839f0cde13144b149d3859a0e424e8c42d00f9273e18b830a8e2b1c5420049cd85d20c224e5c1c7044d272616c8310938f0f9c23e49c5868e24024e1c47d0c5a0c224e0c6290b1126fe183862d08f926f603283f29367010c4d949bb85b225924dcc0eb01d222224dbc1c711e526d61a3888e936707ec11249b181da0c3a4d7c3cd0ae926b616882c901311b9616286e5011126ae1a282fa8d7b1af404449a9879a269e29b8570910b193441f864f102221d4442884a93330c5c182487590ea19344cc8319134b12c43bd4999933221d24d1c2bf12d1268618c8998933f189c47dc1e911f526760f78308933710a42b549998c4e0c124cbc62706111c3e3878400932b0ea42ac499383f608824bfc0c112fd263629b85c30aa921d63268811107e193c43a898c9323188c2c88564931f16342b2498d8c9a1f9c32987fd05b61e641a2898b81ba0bea4c4c0d705f9261e15b838e8e23070411346a988021aa4388498580f60a324c1c20106be0c324c0c2a9035209a24bfc15d025925f61df856892f70d0c4bb497984ba0a2a4bbc2db1131253e2a1858d129d25d64a981eb048615942b4842700620f124b9c5430c6a0f4c2c5858492e30814186496f8b1a08fa4b6c63b123d25ae2aa86110cc925a6102822092cf0814111496586a20be24b1c42b0b4a10524b0c4c90255257e174830292bb1964310863106720cec12e81610bfe1a2a37ac6c10e621bd24adc5bf0cc925660f5824281c3001c070869b0e6e1b124abc1f103ba006a4aac5430776162c2b4495383d60f0c2b442658c9a150c2fb85d10b021a1c2d78565041e08441b981e504c925460d982f8929f07642b2494d8a8a158a4a5c05b077a0fca385c0b3054e026234ec69d0e1610024a4c5370aa9251e39c869e928b113c30749438c7619924a0c647064924fe3098678924b0b34492493d86c60c3a47ec19311f924ee3098666924f0954493493985960e3c1578244926f0eec2b149358bde1822499c693117124c61e9849a8e1b1c34200492f8a261a22496c37906f60262495c6911253143c3198688924f048404c492583aa08f2491c259067d061e0c3810c92430d1417f48ef86de23ba48fc5010cf1244e0aa833b067e0564489425f85de097c19c491d830a042a48dc693072624661ba83770131245e12281a3048d245617882ef0035244e1558098922311a43198496921f150c2b1490d83b60c22485c5d90ac924260ed8302920f18c4344490587a618d424b490388da11f2480c6410ccd23fe30d833a91fb1a5c1cc48fb862e0c0a47cc3bb0ad123de00d88f587360e741f948f385b20bf2478c283050a10bc03e48ef86e20262476c43b087a0fd2475c3550b9a19a2474c3bb11ae15a2473c2cb013123962e1860e91c7075c18148e186e60cea46fc5370aad2376175830291b70fd41f98421079123660c9810c91af18a423e46cf8d8e1ce436748d58b861562469c2510dbe1b62468c5d90cdd1b7e39c86de919f07843e44805900a006a466c46d0191232e3f48745003523260c988568dc31cc437048c78326044a462c591063607a412148c382c204aa460c3630cf122fe2f885eb117b022420086bd0e721c3245dc3a308f922e6326866e916f11a424b48b585da0c12459c6530c5d22c62a1858d0b0122be0ae80c101f922b627e8674915711a424a48a98b6219ba453c2050ae5229627284d50829228e2548818914311a4248489f8ae6185c188489d80ea0a3244dc31b06151b0e38486af81121abc3614899837e0be244bc351112b073417c48938352086a448c1c705f1223e16d82fa911b0c5c1c8488b88e618ba09bc00b002a07da09ac137026a01ac08d81191113001c044869f0e721af2352c0070d471a94351488785b20bea442c4d709d21052441c0e5061d220600384010d461cd4387487f882613e243ec6410cc91b9635d87370dc921ee198828890f3195432b841490ef06341ca44118822006a350c6bd0d421a7c0fe800690eb136c277841490e7082c2f8857290e31284437c4b3103121b625084b70ee121ae42084a11085) (ReplayFast.packedGroup 6 0x15fa4dec3d313791b063608088928f03d400389470d8d29be4c5879094db0b7c16e81c50d49283e2c68a0e8d3f1a7c0034a6b81461b92534c5ef0ced299e2f788a6830f094c0c34a6584b60a12531c641068e1992530c1fb14bf0b641864a5d8cbe1a6252dc5210d3108be117810a94a7185c2aa4a4f8aaa185c17e4a4985b20d4c17d4a4781ca07ec1884a4384b20ce2368c65b06711a8e08f80070d461b4251ac49d09621dc2263c4c709861a22514c42b085a0a22513c0650229288632d825d0671287e31d8662942b16fc33149fb81ae0bea4f8c0590215262e1a9847981ba221a084c10913d611e448ac4af0f79229632d85a10b4a229434341ad835a06ac317490786a60d1c3c148a58c420ce243fc3730d1511e623c8109095e12c43b44479920e04242578479138a1faa23cc4af05b2197c23a8a0d08f2262c3c34479895e1d2440a887f095e20543ff88a50cb61d2412e8a15122a0a0c2d885d30366207447984790ab121fe16482d110fd255e528830e8d431a840444915914a097432d8a150511241e084833c90ef151c2b5433d895e12ac40d418783fa0682084c9eb067a04240c3874589621d820c3c18705b212c44c5875c830f061c43b823b0e8a0b44164818d10ff02644778a46830f061c43bc4b10e75061e0c682f5030e0c7c1cc838f0d2a08ec43b874490f30234045837c90ef23bc03a84b10ef61d9c31d88a504ba28f4144418788ea197c11d81870e8b12c44e2876487db26c43f9423b89621db20c3c4d5031a061c4778877071e14bc1f6839b073a27ec11d83f087db229412e865b066e0ce409e891503c60a0a0c3c45500c6289a084c10905b2061c4c5877e830f0b643e087bb0cbe11d450688a5030e0adc1f6879b138a1ee432d8a4d040a1f2c3a2863b0f9e1a541b986310fd317dc34347458cc616fc3e48a4307d50fb63e0874105960b4c18e80650132231c07d83ea830f197c23a8a0d138a1ee40c3863b0f9e0fa634a8a22830f197c23a8a0d05b2061c3cd86630b6216fc3e483e907d712743e243e98f821eec452854514860c4418680e506ba0e5429383eb0219061e18e8065118e03941c7835d061d042632f8475141a042416683ed07d221fc4e281870e8a12743f48a5a830f042416883e9030e197c23a887f141a0b341f682c910f21a5432c89f10a4a241c345487985b21274527898b10f21cf404c48798f1e14443be878f01f621e20c3c37f030e297243cc95709250fa632f8475141a042416683ed05a20b241f4849d10f212744e2879f0e8a1fcc3fe809901f6144424983cb07a612643fc43ed8f4e27f416c8695107e18ec33185bf10660fb44aec49d10550fb621e843f0926039418881fb040a25cc41b43e982120b3416482d1025e0fa432f8475141a040c1f68a48925f1a5432c895d125d0fb60978a1e87d3197c23a8a0d06ba0e141bf818713fa23bc04c891902ce058c29988c707d20fb416c89c5144228d43fe830d0a9218ec33b81fb0bd2160a4fec43f087614ca0c3c03d0076231a084ca29030e042243cc9c50e8a1fa63f488790fe5042632f8475141a0e3c1ca831d0d2a14bc293849d0cbe11d4529887f05b2293c31d82d90cce198c1a985bf13fa1e3c0848792949f1e644c5c353131504264ab849301ca042418883f5040a162c3ca495787960f4c3ca8499840a17bc2bb4187820604bc0c38a1f0931061e32f8475141a28a41c788770a4e14bc34a849d030e293c45289c50fdd061e24e831d05b227143fe879f0fe618ec33185b10b7e1fdc2a2818702120fae24983eb07ce158a0c3c18701ca0c440fd82050ff225cc476c49d0fe5126632f8475141a28a443b852f071e0c742938695093a293c4ab843d0f4e20fc41582d90c76198c2df88330926042447644938926187c24c4a4f87360e7c1ce880707e2042424948ed830e23b4072858b0622081441b4957914a097432d8337067204f40908123122a0a0c0178957006e061c1f883f702020f4c2ca4a298cbe11d45068a4f1452297401e803b0219297632f847514a621fc48c88ef14b7271451087fd14b30d4c4f34a29820604bc5144a5783f60c3252ac63507a61262514ca1f1451294e201840b09f128a64e2865f08ea293c1ae8a0d14a624644778a290ffa13f416c830d061e18ec33b81fb01ca198c2f485ef030e043c2df87f907061fdc2c585430a660fa42c14a5386ba10fc21d853305b20c3c1c18a5181ca043a527ca0d08aa018451384c30a660e0c08a433d947627ac19e84ab0f8d2936188822514970394021810c948b03940864a4383f608144b987ca924f162c2b1433d8cbe11d45068a43067a249c1648a449493291c04c4a458cbe11d451584f509561d4c04c8a45148f048413dc33704f604fa493c92709561d4a520c2bb05861bd61b686f501111b0639886c0924f197c23a8a43067a28344938a40948b27143fa4a43867a290c01d833d0cbe11d45068a43007a0432521c65f08ea28ac4778a41938a28fe25587f4867b197c23a84f5141a0b440308075016e108c27884c9027d0cde19e8627066d28f62d88662947712ac51cc4b10ee527b60e387c8924f27b427a8a2f124e28de21584f0946b27143cf87f914670b644b84a31895612744264927945627b427a8a2f09e210b409f8927051128be2648a2d027e01e448a4a2d898e)) (q (ReplayFast.packedGroup 6 0x2d063208b3f869a199a4c1c2e113052cf6387853b0d492cee2a2856a96730d8c5344b3786120bb4175873c966b0adc3054b338972205a598c5ed0ced2cbe2e28662820b04141114b2d86c60c32595c433087218220dcc53b03712ca62a1858b0ac92c9e41888bc964b0d8c33b49318c6a24c2388cb230d4a011e0238710964706d40fe822096430c3454d830e963f011c0e48226963b1de458dc4b110912c6607582e106c20c3a58bc83b0032003c00b8740962b034417d40db904e036a54fc6510c9e1db40078a9e96270adc1ca4b1185b627ea587c7b70bba175455a4b0d86d60da435e4b0b89621d920dcc1b90aa92a7e3b6864f0ca22a7a562c60f158a113c35e4b0983b6261400c4021844200841124b078f8e07bc42b4b0585da0c22581c6930d2e2172580c4330872183257fc39f074218ba378c0070de12bf6349883c95f7215c15f81ef0f8d2be61ae8a68959718d42c58aca95ef0adc1104af5897e2bd256dc647029e2b6a0a3c145028e19e257ac0bf0d452bce21c84370ce911de173847695e3191c2818ada88ef06e429d84770c312b16307860b088e2b12577c64706ca17cc33b4ae78f4e2b9a576c5e90b012bae0f6830a95d317043874ae7801e006400b872695cb0d741c74ae389fa2b862f7867495bf16cc29c855495bb17b42d9860a95b70d9c33c4927876e249a06dc00f01b52b662c488368757003c1d549ed837e27b256bc5d70ba22ad63ec8ab495ab070c2aa4ad38b4217fa48fc647123d2b463238a68959f07bc1814acd8afe1614158860095970f4c2a189730afe0ac430082150b42068c2b24ac9857e170c4414ac78bd2182a562c5ed0e192b0e05582869583081429b85748f0b003c3c24abf89fe140c45e4abd809e089a4e0c9c109352aee126853f03412ae615e806904ed1b3e00786ce956f012c1618226956b006400b800f0e712ace100830c9563170c4ca4aaf85d61d02556c0e512112aae22388bc955313f41e58492954f1674552c0070dc60942367c01700321c9208fc0bf023e1b3c07a4aa38c521242550c1b306112a7e00c80170e7d1e1600c801711950eae00c80170e61036e00c87848057036c03583ab009207040154a9b84022a6a38ec71d0a112a7625f86a29113092c4444a9b83fa26e254cc2bf0c1d2a5e21a86c307a12a562b48565084e0f12549c08b05a92a460ae80c102012a3e4168888846707ec18880e5021a08cc0874a8d859a0c741c74a8b84b21b4400c4a8985e2288400b4a87905e12dc3b64a7f94fe20ba542c73f09521cda541c01b096e1cfa540c86d109a12a43b94a7f894220aa53ec77b0972208a53dc331070a0a22451ca7b11461da253dc4a509721dc2518c4b7145f12cc3b4496d8926125431a83d6925f151431748ff85e20bbc20748f585ba0b7c35248e18cba1eec19d48938cb20ce2408c65911c1203e16482d11009203631088fe88cf13fc28087150d52119c356853b0c31202e17888cc901316fc3d7480785e211b407b812701912016477809902420cda401c2ef067d2006312847c8fff1df40e387928fa70b6418745838b0618742c347bb8252103a3d0c82704b209740078785802e1cf23b3c35d06e625b441f475584aa096438f80988e9f00d403e474b812a24ba132c58d04c91d0e04888f480371d4c00d47418eb21e1239fc73b0ecd1ce63a187388e7b1d3c40247378ea21cda39ac7570e691cc639e87308e571d5439547298eb61ca2393c73f0e4d1c963a087248e471d2439144158e9a105237cc74b0df10e76020839c8e8f00fc44943d9887a0f621eac43d07a90f5e21e83d68e3f1d3438f43d1886a0f421e7c435079d10563a384148033006420a400f801e105200bc0170829006e404801a8f0b203c00d47678ece006a39cc7d300351cde403801a8e6b203400d47318f0a006a395c80b00351ca6408801a8e4f1e8400d47258f76006a391c7ff00351c7e401801a8df3200400d440f881e006a1cec39d00350e7e1cf801a880b101400d439b8736006a1d0c3a100351ab637c86ac8def1be437b46f38df21bca374c6f90dd11b5e37c86d68d9b1be436646b78df21ada200c71f0801001e38f80068e031c7c38046a78e621a9a389c7350e251b6e39a86da8dab1cd436a46c98e6a1b22383c7350e0d1aee39c86ba8e1b1ce4386469f8e721a7a37ec7390df91bae39c86ea81131cdc044471b8e6e1caa2a0c7270a811c4e39285408d7f1ca42a046bb8e461502233c71b08cd1006389840081131aec04446ab8d7e0222003c6ab000d1a9e35380068d5b1ab40034135869204d24bac40f145d24be1b9892e91cf00f44734913801e25d2132c63104c923d604a891291b723d446d45678b1a159a4bcc5d512f124f6175890c92130b8449e48c580ca23122fac4390be9142621b850888a310cc228470b88821c2a22cc2eb12110f161cd83c480cf00ec033443b8876116222dc43b08b5115e21d8456820300f408040fd807a03f207fc03d01fd224e1548892843300fc10c45ff888217fa10ac03f0429086e01f821a90d728c4435451d887e14721e3c39b078d180622086008c071104301451f887e147a28dc43f0a350f661ce83d887ab0e741ea4217807e085a1ebc39d07ad278e15689e2915f00f44574a798bde29de29b857294eb126c4154a73938a1e0a538c63507a6) (ReplayFast.packedGroup 6 0xcfa631c61d0ac9309e1698c2698c317641464b618a0213fc5b049598b22256262fc5910ac525361dd8591129931761e1856b0a8a135c274800e96ef16345bb4c5b8ba219ba1eac04107a93166316849080af0b4c02b824698af0e441c982cb17d531562a5820f0b0126be29b89ae8b3f18ec33a424f8bd6093c2cf4c5387320e441ba8bea986f102461b4c518b8607344a44c4f80e204fa0b3c6870d0a059c28d4c4d88da312c31683069897075c0f3839e989311f421283c6988f0bb41834c4583c6091a621cc430fca0d0c3e64c43868e0d2c3db4c418b8e250a61fc1eb048d30f631d8a689877075c0f3872898731cdc471c2eb11c530de20984f2986b0f4c1f94c3386c62b42155c2ab04cd30c62d28266985f16fc4a44c2d961a1af42818678985716fc50f4c29888210fc34244a389462102613c063048d15f62be83d685ff294c17f4c2580620f22611c00b002a07e2610c4130b560cfc060812a983f0374068876e983b150c0f581d9073a16121d5c78b0755161e31a858f07a6161a60dc6530cba2c5a60cc7fd069a1e6260bc5d9126527fe21e843f088218cc4ff849a933710bc4cd4c1583be2372609c2ed18230c641824c0f86920c9a179c01905e5302e16c82f885e7005c007841505e62bfa5bfc3bd13852dce0e382df01960bf259ec5cd06a207345df428f85b22864479835b019e037c37686ef0d4a1b8456f81fd0a760684110828f04a528fe16c8467869e225217bcb7f0fea0bdc605445d83f608f217bcb7f0fea30245bf8a3f0fe2301c3fd8b7308ce19b417b831d069e1ee416687f500ca2cf40f181d51196044407c845c967b0a1411e82470b1e1d1a51fcb7f147d14e629c8b3c981b17bc2b94b7396fe1fd45b98c0b896e1d925b9c2f7063a301c3fd8b7f0fea153c16c82f905f606cc0e680dd0f721fc41668b730d261ff4605856f0a6e17bc2b981fb047e08f4032859298171fe460580651811302e123858f181312cc3f54c0786a630162df866897f70d4c4eec0d113b92fde3188bf696ff1fb45bf87fb06a62ff40de81cf17f60bec06686a50cd2172c2dc8c03978a1c3a5fdc35312752dfe5fd876509622dfa5fdc2f711fa1ee41a781cd060203745bfc4df0fe123f618e82cd11f90bde3cf81c705ee2ff43fd42f785ee1fac25787f116fe2fec2334b7f85ee1fac5bf8bfb8d2e12cc3fa4b7f97ea0bdc3f584af0fe2071c2aa85b116fd2ea616b82f885ef071c5fd87f517fa1fec1ed84ab0fe20bdc2338bf506020be42aa8557019a036416e841d883a3002233c34f16e61ee217bc1c717f61fd425587f105ee15641d1847d08d2117625087f285ef071c5fd87f517fa1fec2e083db18062b7c34987fd0fda1fc417b82fd0c26185c16e82df0aae3004011822705860aec3028ba885ef033409880d905ee117430886150a76119c35284c10e1d11762ab83a3076211f437d845d0d3a191430c4c03838e2fd418082f90aaa155c06e80cd01b20b742e08c018d361bec1d84bff86a6250a5fdc1c717fa1fec26f8bfa97fb0d4c49d82f897f71fc45fcc0dd11e52fde2fe83750d0d055e08a815702210f461f284a507a12fd630b889097e7033417d4bf185f2185c2ab4bef837a1a925f6c1c70ab12fae0c4817901312fa609f842d00fd2f9e2a1897316a229c25f2c35116e21f425f1c09d013e183a5f0c18514352e2e26184c717161a1258ac2d916292f7e4b88bdd840a185c2b94bdb8c7a16f43324bd98f7217343fb4bd785b226c2350c2010d412f560b280fc97a706cc2b44bd1862215d45e7c0e50796125a5e6c2eb05da232a5e5c6250d112d5e5ab8310979329842c24bc78c3e11f25e2c63f0ccd2f0e0218114978318442a94bbf94a60be25dec5bf17212eee5d785529773071c1104bb78b6a18f43324bb58be617b445e4a6d860229b417d4bb3889624d25d5cbab0f71269e2f789a6976307bc5b749a98bde26a25d7c6110cc52eb61d18552975707740f888ca97532afc33a4ba794d218442b84ba58a8a07e25d1c1bf044d0f361e68576974307841814b8f971e158a5ccc64317312e7e3e881c70fed2ba62d98ae8973b08940218112973717bc534867b0c862afa5ccc64511792e5e0728492972b191433a4b93877a11f2555c44f15552e460e38948971f00dc1e24b8d8b86182a5c5c3750bfd2e260c48b8785a60e625c2c64f0cdd2e0e378835a97030afc55e4b7396fe17545b94b7f8cde193c5b9c7ef09ae2dca5bec4250ad92dee0ee81f108212de63f785d10bae1e125b7c307137e0bb41758b6e96ef150c2c24b7581ca13f44b64b7389d21e125b8c1e9139d2dbe1e1839a96db0c4418686a7029a1b2c07a4b6b8d3e1c141e74b6585522d925b4c1cf05f9290e1778a4296cf0bc4091833a96cb06a41334b6383c2257a5b0c3cf0e0e1c3a361c5730ae2080c36183ce96bf030c08041ab8c4218ac2bf85890b1e06ac10a4b5d884a20024d5c0d113552d1630986768b7716ec5a24b5b84c606c25acc1c313452d5e17182e50d3d2d562fd868696a7173456a4b51856208525a7c5c70cc92d36182830b05da0bac0f78b4b83e61c9245fc60f0c16113c22388be923f0d8c48f4b4985c20d8c4b8435f86c20d7c355447388e60bb43174b478696279a44ec2d111392d1629c8ad496870e4c1cc82d112310a5614e82950441))) (q (q (ReplayFast.packedGroup 6 0x87403c8109104e0f0c2b6856b0072150c4f7419b997e10342058403022e28142be4117997e045c2058095064204b405c8d010476190416d8347192226d41958327176e0be4012819b052e2a92680cc130fb133fe1a3834b0fb226743e04cbf8eda10f421f84a9115e32fa676c6a10621334e254882a999727e411d4b73847606cc66787c1057e171c110860b03f617bc66a8836834b025c20681a5199e099a4e0c43d087e11044e04a0585d23042147c43f08820d741b18cb5107d08ee41d828f0fb228144178697047528162908ce9150e1884608428f907610f42058095081a10fc20182d9140a15f4329828f0d2e20bc53f8ce909562a1c66884930c42209c1ae80f9067613b40954b1f840a29e2147c83b088210fc206840b080628142be8cbb107e194c16c82f5043a10c404b808f051e1db418f8ced06ba0dac1c882b705aa23444198b7317722c7c4e5804b0d410a3e41d840d0816100c502857d0ca60a3c67f866f11e61764665428f881a102c2018a050afa20ec66984ed104e04bc3298833038e0a3c13585e30cdd33fe206840b080628142be883b19a613b441380cf01be27f441781030ca619bc2d885d90f820afc0df8cfd9646183c113869b0896113c358805099a727f441d840d0816100c502857d0ca60b641d5866f09e616c466988330bb21f0467dc34f1131334e0e38949106e334c53f4c2981ba26da502c2d9140a20fc1b186471212334433c84811055281616c883b043a1a4c3268c29140933e60c2838e993b32741804cf788d211f267ac1df03e633ce236839e99e314ec0d04cef887a025c220862b05de08542c441a983520852676ccd1136220aa675c35513cd33a6417843d087e29fc25588a1104d339e0df830099cb1d5419f4ce383e2077438f4ce1851a01e43aa4cdf80a21ad43554cdd83de273266dcaa30b11336618b88b5139e238c0f3871e99af07844e74ad98c36188c21e844103f6081456c4cd5887a1104311861b0b11334e21e843f0c6a2282668c43d087e11044b8830d061e20dc0fd80e51381333e0ed81ed0e3d33361488222999706fc3e0423b93fa137c11d4cc9895229fc663c76d13fb064c4fe4cc5838e088a661c0bb0621330626f8826997f124c415423b8476209a43fc43f088221fa65ec2e501d20c42614c6311851270631a89c0965b0b845964cbb86e632d6349868a9967139c276882f0956209a658c693185132be18b88e2995b0acc3014cab971223bc62b4ca990be071c3f1492383920ebc65146f185de09646558013001a248c65686f1101e32d25fac65b0cb218024f2c9e50cf1277e067869e92b3042c486c0e50fa51bc60778013001a248c12c8cab195a0c840cb812f101e2784144828303b632a414181b3051216c413588490fca21843d98cb917da185c5fa83af05fa0d6c06786f081df004c006892304b232ac656826b05de0c840cb812f121a13b4658854b13be32ec4ac835d196606c40d98cbd051216c465788390fca2184449886919722fb430b861117ea0bf433b80270be60d6c47786ed0dde026c35286c101de1f4a657ccb11956004c1778259001a248c656854b196606c40d98cbd051216c46574cbd84b2004c4074cb39956004c12c81a319652566009800d124613ac4ac4cab80260034491807b195625624efc20f13bd32ee0098259101e0bbc27687b3002600344918259195a32d614482830b6206cc657c893195d32c612c8cb1002600344918cb512b132e614482830b6232de0d98554996b203c5144cb19956004c12c8cb1036632ce407828299630bbc6558013001a248c12c8cad1962004c12c8cab0b62203c1444cb189da224c657886112922192657c6630c2218ec2aa8862995b07741458ca78ba6329a655c01300ea23ba654c5dd0baa0062653c5db0031329653487e2994716fc2ac4ca1885619ba64fc2e90609327606c88f49247049432e88ff1245326e05c86ac99332ebc2aa8c9783660c2a64ac34b0cc9224e1b9889299270dbc19b4c9185b60d4419582f904de1992401c2631005323e0ef8308991b196c645c36f04c20ce2401c65b1005322612a8282990f1974092833a8da316943684c8585d60c12504c03b07320e4c15280af1411284e2388a12990707140db86a49903076c0f6874093bf0bbc2a581d513bd31fe5ae8c1a95db07ec57643418cb616941a04c7d863a017c0854b8b8cae2e2a155c0110555249e2a6892698f7196432a86570af9179e21e84410b0517862f084090bcd22fe58088be9717104c5c54bb588722ed2555c43315552afe21b8abe96c310dc5b04c218cb6308260ec83d11792a2e3c488bc92b30bbc545474b81261d2a489c95912252f9e2c68c1c97cb0d2c5f24b5b8b162f9a4d5c2db13552aee1738aba84cb1a4c1324a658ba62992155c65d0555249e1778b5a8f0b150c493474381161d0a367c7c10d9d15f63f78784807f00fc2be4c1b8cb6306a5e6c2e917991d3e214874e87b301041ec43d780820f5a532c1dd14c9319e41f800f18cd31e630e8a9498ef079c1834c7582ae0402056c0ad00cd31ce12e833e98e30eec23e4c6f8baa19ba636c1f7061131ae2d8866898d304040894c67907e006400b872880e701cc005802f04f20cec05b813b0255319624583f091c30dbc19f81a504cd0aae09482f1002a002c20988e10556) (ReplayFast.packedGroup 6 0x20ac280882f08071a5c4fe42318c361884047883b0816025c04a840d06720cec3a681a5011e20ec2058095151a23f40c2812b018208c453f4117811e025c2068403022e1fbc60d85cb0bce1c7c19d833705de1d54133471f834a0c7404784031836102c04a878b06720bbc178812b0e3e06144f8478b811e20ec2058097012a10343aa874d84ce00543a64755811e20ec0d288fd19d1179e047883b081602542f380c10e9b32cc09545e7811e100c60d843d012a10fc19d862d09222d7a2e5c08f022e1fbc2018c1b012a172c45780fd01860cea2e5c76d0462334a224c08f1076137c24e8826846310f421f8492822f045c047883b087a10fc22082e1051e08c43b689b1061e20ac072849b1382189441b868f15a220fa118c08f10760a3c08b82310fb21f4c07281a5063a023c41d828f087a110422485cb07260e3c3498239107e160c56888368b97064c6744485830a2a32224c1a5063a0442118c1a5063a08c208bc1fb022e08643f74231995e304c38f81b183ce0c2a08bc117046228143ec82d903f610f421f831101ca124c0d84231811e100c60d81a5063a10f42058097012a110419b83390c560bbc178821b025615fc0c282308363023c41d81a5081a2d9447e8a7e822f07ec04781a5081a100c3b682190fde306c08b882b01da0c4416b82d906721f645b283171741045e08b81b08433023c41d82e1051e0c320d8c08f087a025421f840318360cec31682f101fa126a08bc43d087e22bc249408f8432112408b883f0fde172c2f387d903621884449840318f60dcc5b384850bce1f6432f81a50e9a0254047840d080620cc2ef8b3d0f820b3467044858e9a025404784850eaa27ac3e0476786a219a2242c61f090a209c35fc3c308f9112608b883f036218c441b81b3089230bc41946998196035435645cb8b96197c205840309ed172e08b883f0d2a331c08b883f10fe1fbc170843f08821a2c1ae89b1061e20ac07289fe890b045c41f8485022e20fc319895c890b06c410cc641034a198c4e285c70fb2335c3e04117890a1f6408b8218890b172c0d241178ce2197c08b869909c21e2c35f89e706a612143ec46bf985620ca2f3ccd90349045e0d281170fb2172e6158b71106510c62e38a1e84770ba4567411782120694413823b1056045c41984850fb210c418e82d908d210f421f8493092203944578909061e1fbc1ae880c886308ec4158117106612143ec863b034a172c31a883714d20d74333835108620e422e5c43d087e2282242c1a5062e07a44af87ef0c760d8c5348485106d045e0d2811719b21f62218c2cd0f81045e2df823b105611a431d81a5022e10c4332835106a60d1c3e0878b0fde0b345f085cb106e17bc29b8a690c12182c439836b14d5172e16c843d012a10fc31a849b01ca22bc07e87d30622030c1ae81fb19aa0cea242c63b034a10f422085430b1a15fc4a985e70c42186c0fd820f0e3e112463185b10cca23ec3ec8353068e297c3c587ef06ba2d9a224c1a5036607a40f287d913761f0211dc47f199106963d38117902a045c20684490fb208ec1748811107e12142e581a516e6238419b45cb847611244e687d8890b205422487d9199e273411dc23b0fde19042428a151065121611d87ef0c8228f440a84490fb208ec3f7876706961f046678403081610341a683ab012e1214006807904d20a2a242c4490fb2205438f82eb1339112622489ef0fdd112616c823b102a045c3a6843d012a023c2208ccb0f8228ac53a835d06e625c41868cd10fa620fc41b882b01e618ec33c867701e2141424285ed0c3214d422481fb0b1200743108ce4889307f411d84310d4a1ab4350870f05861afc2e584490c1d29d6190823b022e087421e843f067620343168cef036220dc41f82050bde18ec18886750aee03942448a7494570b6408b821d087a025c21f84410c46189430d863915b219641888a5f107e03941ae849b066e20ac0d48589106e17bc57084890aed27be4e2823a902b08ec4f78219081a102c201823b102a27bc1a3857d05e2045c46680e505b21f4c188835d15b20cea4f7c7d905da205408b823b0816103420189ef07560d341aa857d0f8233744088833185620fa4f7c7d905da205411d89ef106616fc3318611196e0c224f7c2ed002a002c08b823b0816025c047840d080633fc4ce857d060a099c03f8337070204fa40ac23b0ece045c178881113ce20fa3b3c23b12021fba0cdc5c50cd1045e08b819b0fb20254205812b182632fa0d8c40d0816100c2be843f088231ec1b9868e83370254205812b0172100c20683ab047610c41a98bb7178a0b6417c8c830cd217143874117881a102c20181170afa08ec0cd87d905b206c41ae8cd110561d9c41784e10433042441341b1881a102c20181170afa066c3ec8ccb0f820b6411d81230cbe10c421f8441036219c463d868b0d1e290c34a86310e3e20dc03c8bbd1466081441983111456338c0a683c3148200e40218224836320fc65f818503361f6411d865f03620adc1ca81090d32138441341b1847618ec331819b0fb20b64206840b0806045c2be823b024632fc10e874d087a10c404b8095011e10fc2d885bf1066338c4f787550e3e065c1778a430a8e06c4312861b15b208641888021044a0c3459480e5102a126c026882b161a03c434f49ef8476)) (q (ReplayFast.packedGroup 6 0xdc1cd4d25809234926a4c4eb09b2344a688c06500b2312266ac1e71a912d16505890895ff2d144d84147801e006457f41438286051c309830e927f17cc1008d108293052c0a4893f061d242e2c6890a80e7101c03949df81be277a127c5b7049d26f62c789bc98ef077466a44639a36118a039c08b00e52ace1b48ab29897102463b46498636312a127c649049d24b6215892c97cf150c5f345e78b1e179a6b7c1c712d127d60c889f49adb194c19d4a118b1a28426b5c18f18f934be2908d2e9687137c5a14c918c6632423f4c6310fd108c623a8230878f0c6418542a988520f1a0d4c2a90351242e2a1890a9ad3033c16f82fa9acf182c306841b08a135962ed85d31569358e1358c6c9ac3014469c845098db178c2d282e91a2a002c00a8c6c9abf175c36749ad802e003c4d64d5d8c9e19441d54d5b80aa02da6acc1ed1399355e30b8b209aab067c1064d538cba2d9a6a8c04f0449344e689865b002d0f2621283c89a9f22d46a14d4d81f6044a6a5c05f022935260eb87409a8f1df40f387309a0707a46814d458a6e2b526a1cd4303c2075c0f387249a871e6c0f681db0e4d2bb65968aed0ced350601a83c49a7f170c42b4d3d85da1c9269dc1d703ce1cfa14dc29b0ae534e635b87189a6f175412e82849a6b15142b24d3391ea0be2698c64509fe19e2697c4b714761dba696cc150e5234ae0f9830a987722d461d830a99eb0eec67a89549a530eec4e18cf599ea11f2693c1b31399349602686a0974f17bc5d34d2383aa083c1204b738a8a2dca664c1cd181531de2ea825d12f20a14167807c989731dc625846d060e07a46644d21869a256a68fc0df16d1347618d8ce3916a338c1854d1b887210dc33d4d19858e3222669ccd3061527964f287d296eb2dd433c40ef81de18b4312846b08da0e7c19c84eb04ba003a224c6530c5a11ac23684491a2b0ce468a833e9a2f152c680c2ef11650c4e48283d306252ed61df856c973317bc6804463976a2e6433b445f88be118c07a403980b600e268ac15f0255222e178888a999f07f46674d1385e2048c6398016972f08142bb889f07962e5a53bc20514ed34465a2830c91b7236c01b83f29a1f0084028431381ca0c4a66dc1df03e61cd2189c63506260c3c0fd8613127e19dc27e85e919b531663108c589687135c5a143c7806a0f1a064c2f101f20322686c2f10191068e2c2857f03462d42685c55d0cdd342617488b29a0f17646654d0583da0c22681c1f303be1c9a064c471019133ce624803708f931de032805900760c1c0eb81e919e63122625c111060e31dc01e81d718960e6c23e4d018ae618445704cff80ca33be1dd859107e5327630982f882ef04840bb4bf397e63272674c1170f1933960eb81e70035338e0eb81e70e7933860f981df003505de0bb813e99b313bc6334beb80762faa66ac5d910ed1336266815f027d334e0f6801a99a30bdc3fb4ccf8176038264ecc8319392fce16f8bf2993b327417c46c580f21cf234dc69b0d89332e329866e99930c1c0f38c488193048c0644cc789d231ea4c3c10b0086261c1124c7b801e006463d4cc180aa060c08647e98caa1fa265fc87f022901b62e4806d04ed32ee32c8b66996f0f0c65ac1f10ad532ce0c7817d013132c623e8cab80623122653c0610229324632b85150d09242e0f2890a98f7005c39f4c5d821e045407d805f0131315e007801700321caa496c77d125a1e6a629c7c70baa285a61ac5d90ad530be02a811497d7018404c4be78b1a244a599c4b116652f5642483470fe12aa60728aa896e717442b54b4389d2285a584c125142d2b6623a811703492b3e2748a8989ae319a543c4710c5d29fe3498ca094eb32845734a6b868a1e5a515c00f002e006439b4a17802e003c00c801a941306fc5c049ff868e0be20fac00f03e927f61e183c1082a27de00b8019073527be2d8893293db005c00c800f0e6927062a3862e935b0064391499b9086139c3c6496390ba139c3cc495d89b6036a496c4db0baa2b9a48dc1a30429246650189ed0f3523f61e1873091df0bc400d48e797aa1242470c5b10ac9023e0478caa8de3023c378487f811e282241fc08f13ed20ee0478ca6906f023c62940ef811e03ba419c08f18b920be0478c5685e7023c179482b811e2faa413c08f168520560478b08801f023c0074017811e005a407c08f1511201604789ac8fdf023c40747d9811e201200cc08f00311f060478a168f4f023c496478b811e24623b6c08f11cd1d5604789628e9b023c48d471f811e23ba04cc08f0131179e02e83b91869172e3e7835110d1133609f84c902591126276811704ba1dfa220cbe712dd10fe15b8246887b02c405a8244881b0ab4300440b899a18ba201c34712b50a3e01a899b078908c620984d70349086642785d90f890696424879709d6136458b411789da135c27483aa812b027c306408f822e025441f835d011e20ec220843f19761fbc170864d196218cc41589b10eda08c453f4095822e19c410c882b012a1f641ae843d087e2e5c3e94097869e221a04ac1a5012e025418b8c9f06f9086622482188463023c201883a843311fc53f4117822e1db4047883b150e12c466041178432045c41f4219811e20ec21f84411969045e08b808f107608c43f7828f0432191c4848ad103f619e407288371382) (ReplayFast.packedGroup 6 0x97414181e3096e1ddc07387e3036221941a98795030a0d1c3fc83510f96375c09f84c902ee1bc409187350c0610ac4f685d310be16c43d88ca91b31180e3ab88051bae14846f68289051a13c412a802f084602dc04c41b1836213a466d41b1896e1ddc0d880e70fc637f4097834f068a1f2c3fc860313da135c66d4c37850a09543a38cb3047a2a3402f871e8c0714840738c370baa09746ff8de71c02180c00a8ba48c07104c68a862b0b5e32b43018337012625825d2cdff04ba1754209800b101e32b41c285af174a34da700c25d0baa0c741668d37051200cc0ea89d10e6a063c02f82f1021603046394dff8d260dcc45289329bfb1e542768cda8363039c3f1865303621fe427783450f2937ee31f870e9bcf13a46f34df989ae211a6fbc44f0586183a6ebc6f10eae375a6fac1851be70c74513481f8966207a61ac1e5186923d647a85ce9be3019418e8246828b0d745464143828a050a6f7c39907260b4438f4ce7869e339a6f6c6f10eae352427584d90e6a27b403c8c9293ff0b6c4ff4d6d8e3e02640908d6c9bd70c746244c3f80b230fa6ebc07500f201ec38f87351bae2d9a6f4c82b0e36095409c82889bcf06c433748cd85da23326f2c63f0cc52a666938220927f171c54c492986d224fa460c6471181039e07383190eee24a425b88589bc7224c1b985ab0d152d3e1a58b4e9bbb0ba4449492981ce24a443283191bba1dda6abc5c30692070c1b18ab91aad377e27184d30362316c4f64b458b62287a494c0e706321ddc494879509621384423492981ce0c643bb8757095212c425c8851108e207c5a2866706aa0d343e587f91252219c6f18ddf06ba0e0438f89db08aa13f41c185329bc713746eb4ddf85d20ce412e84dd09a227b2494c3730cb224a25a2c6390c762d1443389298d2a24a2073c0e71bc5355e15f80471aad06c6328864f13d9039e0d884b701ce21940d888591bbb137c258884681cf039c6ee87cb1bbe0d2c64f87f89bbf17343328b458c8218ec3fc837310cd06c60d8877689f7022c0578c688363304c073835d036221640c98b4506160c1401782d709f506c66098757095606c442342a185d223ea073c2a1108e039c6eac4b10eed336e255884681cf039c1508847032637525ecc6330d0d2d16642873485431d5c45a81b186160c1431682eb1ae211f2073c393071e0adc1508c8503621ec445a84750e6a0c2c18281b319b6377c01782e90f961fe4073879509da21941a58bd881cf1f2c3fc834910be2f64110886503fa1a4c0738867168a1dda0d8c8b511c606c439a42a18542378e42f830b116a336a6f0cdb90f9535360328d4c8543211c1c982a110ca211c25588590d2a30ac43342a18d2e3752073c83501cd099e13c82a104cd34863208d209bbf07b40ed87349bbb22d422c8aeb0e69376e43283531bb313843ca4dd78cba196c4f64dd5895621626e9c83b10ed37460d98c0a9b9f11a46384dcd838a03544794c038b7e36625edc5b117d92ed6032858f0485263e2a1898e8b9f2f6c2e78c02838316445da41b5836a070444046c185760b0c3604c7588e203e424b4c4987320e440c7871e9113191c19389410232046c4444299989211f40058c7481eb0c44186814d01e9066614c802503312a9e14c802506c606664848b2d128219dc05d8199154d372e61181a71ae127de3168414876b0ef41da89f696ab19545aa4dc991d2164467f895303b20e72535cdc9120e29aa6e4c7e5069a1e026e3c1cd0ab1080e2f882030aed37160268dc3858608926e0c36316e92c963238b2499db06fc1104b1985c22c646764dbf86c61f4a6dec35d14bd35ce32d8d7298eb00c463a4dbb85860aec45e4db98b8e36de1aa86688b7318f42dc86629b6b1bfc38b43678cb20ce46c8868682970d9c193814b0cf1331e26b8cc69b670b6c0e68db186860be264ec0710999324e12e87ef05111c6e415825519251bee131833886cb16fc125429986ca0c9414c86768d3b176c2e9801684eb18144b4424b993a19920b6c4070826178a073c3490b86252455e860f157209d413b824b00d6182c2ce8559083230041d8811b0df61c6c34e80890bea141c1b3816d01ce054a6c7c2bf1b1d36be2f78dad840a36ac5cc8aa90aed36ae2f78205113d31d663a81109b5307cc0ef839e97b3199c334864117b1369e4aa81df03e60e726d2c3611b47053c3e94da1806604fa189c4690625367e05e86189b3b03b44294d358ba634d26cdc5bf10892fbe27584d9142d073e0e78bee9b332ebc2aa4d579aae2b526cbcc1516b5365621285d7121d364e650866f0b4210526c8c5ab055a17fa20ac4151b21131e49586331942131c2794d91802e051a6c7c1c3044136363cb84e510b5249e49387289b1720a445e48c3899e230a6c4c1f3061133c62d58b648b9f173c334425384a633c2173caf30c7620e2126c2e7049a25022a8c6190aa2198a6bfc9951041350632d8d7e98e7196c6394429885235025c7cb8f0ac9361e47a80df03960c0247ac6a511ea06ec4b24d858fc60f4c3ee4d838022002439f4d81861a0c3c1058209137122ce68b88b29aff169419f4d7d8baa31b26bdc2e1136135e6253878e916722cc6bbc2f1073935d62e785bd0e2924be32d892e9ae719744fe40b1816210ea5bac64716ea2422640cc810f9923a62c888e89ae3)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc468a45e184d6178247ac4690c6a18ba004c00911e932b60048dee995300246b64ca5801237aa649c0091bd131760048c9298ab00246d4471b80121c6a1dac009076931360048dca989300246e04c37801235c25fbc0091891051e004814696eb00245ba40ef801203ba565c00915952f9e0048d28979300246264bb5801232ca5d8c00918b9023e004808e907f002441f4837801220da417c009105d2dee0048bb0905700244154b6f80122dea413c009104d27d60048b6e8f7700243dd48ff801223fa402c00910090e6e004839a874300241d0440f8012103a47bc00911ed10460048410873f00241cf47ef80121fba202c00908091f6600487d892db00244b647c180121f023d3c0090f4d1e2e004878a92eb00244ba470b80121c2a3a6c0090e991c7e004871e8133002404c4215854608521f4c18d07d122261a488889257070c4ca487b8012143c49589f50f150cd6107858280e70024211842b00f204844028a29051a21ec12a8335066601cc04c467d8c36189c181831706321c9c33e873e974b0afc30548e791ce125a5c5c317073119f6004864706c60b841cf83a1073a2cb44848971136207ec07285890e6e126c2f484fd0cf92a0e39f84b11506137c39e456f8ade2e92189c56f1b21039e18980e6931f263c07343678ade0d9a5bbcbb501cd2da66d380e695a715bc5694b5b9b2e039a594cd9501cd22ce45980e695db2bb40734acd98aa039a485c90b01cd2b2e67a80e6941f283c0734aa79a46039a538cd1701cd068e0d180e6916322c407347e98fd2039a508ca1101cd26f64de80e694ab2f9c07345e78bce039a4f6ca5501cd110622080e6926324c407349738ade32922c3c58701cd25be5bb80e692ab2fdc073494f8ade2e2a487cbc901cd241653880e691b32b340734867921e039a432cb5b01cd06ae0d580e68f0b1e1407348599652039a423cacb01cd159e2b380e68ff3253c07347e392aa039a3e5c96f01cd1ec64b980e684cb09940734795920a039a109c21301cd084610880e6841f083c07343d387a6039a2fec5fd01cd17de2fb80e68bf317e4073454b8a96039a2bdc57b01cd18c631880e68c6b18d4073458d8b1a039a2c7c58f01cd162e2c580e68e8f15bc3a345ff8ade17fa10dc56f043516262c480e68b07160c07345818b02039a2c2c58501cd15fe2bf80e68af315e407345498a92039a2a1c54301cd0f662b783d8842f15bc10b45958ade16522c9c56f0b250f5e2b783d68b2f15bc2cb46378ade18da3adc3730cb22f623acc2e910211d5e1ca8393059a0c7a3a9c34508f11d4634586311b211d261c183388e77088404e822281ab0adc4414091856e2af2020c641142900f66f288be80770c5c64f401381aa2da2008c5bf0c11002604880410026002401e80110e7600ec00d84a10ea222dc24986330986147201dc73b0ea61d640208013001200f4008803b1b062a1425c8469116e124c3a489050c6613f4073875b0c762b8201dc03b007a236239dc03b0026002401e80110e751d4e01d8013001200f400887570e771cf425584b10ea6236439d475789be02440208013001200f4008801b09421d4445b84930c66135c28e474b803209a239ac35305f106c61a6887c81cf039c3ab88470e961cd40d888590fc6139c23c87948eef21fc08747578362216426f874b90ca1d2c3ab87350eee279c433477790ca06c442c87770326039c3f183e9186d1d2e3d8884703622164270879510ca378407387e310ca1cd40d88859138a279c3fc874b10cd1ec655388648eaf039c3f18757107e20143d889f90f951cd60d8885901ce1f8c39a88651bb62a9c42347358362216434b89ed0f62039c3f184df09ce1cd4423879519522fe2553c0e702121f8a4f6c777063a06c442c819301ce1f8c3ab8399072620fc16683710f960d0c3fc48f5863a31241c982d30e3d217e17d80df019e23d2301cbc5176e180a40fc6590d0e1a2440f89e306720cdc17888c2903f005417788c306751dde07387e31baa211c0d88859103e376c443877701a2376241ac641169d207e6ea88470362137c42c47358362377c42c460383362fcc387442d86a231020d8c0e70fc6180c3d881b1106a10b4432810913f219a44e28bb70cce211c3e585b10b8a1fe431f8ded0e1e2fcc3ca442d903e217c07387e30c061ec40d882d9110e226417c87cb0366176460b886710a21fe4683842d07160e1439a442d81ce1f8c69b828d1bae10b43ca89ed01ba37e2428c647154d1cd640f885f0362039c3f186030f620b6444c87cb0bb20be40d98887096e1ddc3ab86531a0e290c656838f100a043c07d80f710a21cd4419849d108d32b62ec80e70fc60e340c2818f051a1e544e880dd1066211a40fc0e70fc6180c3d881b11431180e3018cda8333191c0cc46038c06219426b84e913da13b407387e3103e217c0d884b70eee1d5c18e8cc90f960b342ea89331c02219c3fc82db0c8e0be417d81b303320a141ae825719660e3a40fc60310ca336c26b84e913da17444a6881e8c07039c3f18603186f27143fc46038362180c4f487ca8c07039c3f181b1096e1ddc3018c37036607941b2885e986f0b3418e8757186d180e63581b1896e1ddc07387e30eae06c44328353068e0d443ca87f90f9606143788dd7027e05dc2648123100a1cd4301842b13da) (ReplayFast.packedGroup 6 0x304c60a8d2b0035095e04f87df04ae1eb40738843075e1f1c35a84590e2e304c669471781ce21aa35ac843063228ea1d7c1c30b8615641d682bf0c1e070c4ca82270ab22f8c1d784510e2e03f635a84b100a1039e42d80e70c9e2d0a073c85b013e1f7c12b87ad01fa2c0c073820516921fd41748309036629e457d822081cf216c07385491685039e0738b6511ea2a02426c9e30b11039e5b2877304ae216c07e8b03013e1f7c31582d70c420ba417582ed0fea006c323836311aa2bb44d8859901ce21325b2c09f15fe1f7a07ec09f0fbe03f457fc3191826304418589138c5a0bac0b3cc3708f903f642d809f0fbe13b43378b430ba2095c65084d718de31b43fa87ad10ae314c5ac81c3057e16842d18791105a1dcc4898d5710ba1fa4318837702ce11a43ca88f505da03f24ecc3d318e9235642d809f0fbe07cc1e18b731685095e04f87df029f0c5c45a8ce50615027e42d814f09ae027c3e3814f10b6095c46a49138ee62af440d48ef869e2802433c5d10b1a219a46ac77309da1e4431bc34f1629095e04f87c710b6053c12b87ad05b218dc44c456f840a247212bc7c70ade0e8c12b89fd0e9a215a12bc56f0f8e095c1d182d90e9a215c2e8898f036618dc17c474d839a235212bc7c704ae18de1a784ed0f2111ee032810c84af15bc32782d90f8e095c23d831d112a215c2a286bf170a2c0c3498c3312261fd43178c8b0c6e2ed45d8456f8ade1f1a2f9c5d1129915be5a184ed0add095e2e882568adf1e441a782d9181622540d98b7310ad095e6648856813f216c0a7809f168509261b485f313b2297a04fc09f0f5a0b34204864f0baa13b463787911606092412e8d37051206cc0f181d511de006c03e833f11e603040688d6b0ee509262768791013e1eb43fa86470baa0d1416d82cd1356285c3b981b3050a092412b8bb5151a0d74192409f843a09ac17a874d126621745a184ed0f22027c2b787f514ab0b6c4e8c345142e214417d456f8a8a193c63784ed08261024499885d04ba16bc2f489d103e207745b788ef0ade203c19f88f506ba0e0c1c3871f14f62134053812718422bfc085877293a30974276828b1a6e20cc16889d0813f13b43c88857038e285c3fa809f11e5285e16d8925868a0be204fc74d126621745a1864f09da1e4406680d910ae104c10e82f504ba2c7c49485490b5e17a44928d37056e20145dc89cb0c1a05040fe809f151d24966118d150c5a313423e474d8baa177426b8a16893723bc3dd833a845b1c7c19d414f924a126c42d8773029e1eb452a883f02fa00243fa82d3063a1d341164a55863a210c5f0879114aa11e2116c85d186608b252ac34517ee1fd219ec5b11995053e24d884310b6053c0e381bf10ae1f1c60b8d0710ba0cf43fa414f8ee6126c421885b029e295442e4a9d8f161a2252ac2f514aa1fd416d897b05fa0be43e380dd19ea1e440c284ef153a136c50b4a9d843a17544b4878b00ea227461184cc92d30e543f482b712d1295647980dd0f2213bc26d8dff142d053e421814f067a210a24dc84310b62c0c24d8a55067b25ec3e38aef0c8e216c5a48b2d164a0d8c46081fd0bda369453088f3136e06cc42b85d910b20cf2530c2db01be03740678aa5153a0cb252ac85b1606126c3498843124a29540a7c8f301ba033c06f882d05b2302c0a7835b0dda1bac35281fd061a1cec586414f905a0afc48e8227164607ec102869f0d6612744268a610d422c3402887d3029e19e4321864511021724222860e94c30afc026809f1036183c3d88d3e94ab08740e38857093a213419e8daf108d24962588842923b0afc676449b8f5a126c435ca3b108509ce336885884e309cc138860a8937216c5818843063a08b42f78b250fea194c24d891d071a20fc4358d4d0679247618e891d00be016438f88ef071e0ce40c28bb50f22095423c834f0f8d126e2f78b250fea0b640fd874714f20c3442b835d09360ce248ec31d047a06cc47980dd0f2206141c7890d82160d74486491391de30cc3fa449b8c5a188416b85ef164a1fd417782f10036244c0fd8b99062215dc27e848901ca0f2c24d884c922707ac02c831d047a0e3408a422d863a210c52a862b0c4224742c6822d122622c42f48b25124908b62c6862b063a07ec1088bb514c2019411680591529298616b8a0b0621247616b831d123a07ec108830d06222ed41ae80e5045e0e3a48ec8570c4218ac18e833d00ca163c48e82450b021f1c15b85e9171924963fa88ef85de23ba48ec2cd063a08f449281b303c623cc00d80dd018624743c84a55863a295442b8a6103f608445da8b2d14be1fd41ae8653071e0cec546883f02421f1c51f879094c30c744218a6116ee0cf2530c31d036623cc06e8791030a294448487d30fea0d74329838f0676048441f4a55863a210c2a1890b0b1a29845b28a55152a06cc0ec801b0f8e23cc60580dd06861e443fa81230192194c19f83d513c6160a5b2c90b063a07ec1088bb5165a297c3fa835d0ca60e3c19c822916ca17444c74a6192161f1c2c6831d00ca345c1a1834f0fea1e440c2893919520b4c1c7824506ba298268bc4791bea1e4267ac343068a1f1c3c888d109de136c3278a1699bf03b4484409d840a0b641888a33029a25a46628293013a337a66dccad17ee05f4402468d85a61a32659c01504b2)) (q (ReplayFast.packedGroup 6 0x2a0c5c18b0015139e273800a89bf137c00546918d22002a34ac695001506360c6800a8d2f1a5c00547898126022c3ec46f988562df21eec825028a1e942cf881303a210e421982f507ba162c41881c704ca183415b82bf09be13b427484d70f7e002c3c4879118de285c57e84a10fda346c4148d3704ba0d7431a83d308d2308c19b88c309210f762cf881303a20f742a487df0df220c23efc5d1126d1be6276878909be002c0a287a50b3e204c0e881c7142e1fb425088290c6a1eb4482846914e22d421eec4e909ae1e42132c437087218e43268675107905160e8859f102605143c286f9104a1fd43c88265107a12c43b587df07b91fd60e8859f1026051437c88250fdf134c1ee47858bae1e1237cc5430b1e1f8c1dd895309d2135c0ec8867002e1be23c8c019002e003c37c41459062167c40981d10fde1fb40a2876b0f2212dc00541458b1e10e42198b010c120adc2e18ca511aa1efc57e82111a362ed40a247ef8f22002c41881d10b3e204c2c78db30f7e0b3425b84a10ed620a40328df10c6a26f44ec8aa7186d1f7e34b859f102601943f747918f22167c40987df00ca1a5c3f7c31d0326231c00480e51b7e1fb23efc76b0962137c41247ad8c6a0f4c2c247918b3e204c41e84df0c9a1a4441284b1093a1dac43d88288ee712bc41246e783ca263a2cfc4b90ed60f6c25984a5095e002c412859f107a137c173459f905211a4287896d01ca1f4c1ae8b01056e064c34a8394859f10dc21c859e83a3074400582cf07d312cc40942cf859e20940e883dd8956002a167c2c70a6e20c429a8439086a10cc1dd85770c1216c462f82050f49074621a843907ba1dac2bb82cf107a0b1c29b853f0c2e08140e887bf07d2221c4fd80d1104a13843c443e986a20d3c41c84e70f1107463d28831010e020c21c843304d60b3460b88390c1a0b1437386d503a20d4c1a3878907d21fb20e8c88705f200940e843dd887210d41ee831d0ee50f760c982cf107a1a541ee837707251dce3d28603840a15da1eec2c70c2e0e4c1ae89710f4a20fc1cc42cf858e184457942c7886a10e42b8424b9942175454440ff86c62bb204fc09f11bd039e1dd88d6813f259c1ee8ac0813b071c5fe401b838e237c47980270139002e07f826b013e002c3ef801b0fea1904167809f00161f7c163801b0fea190418480e7006e285442b40378c560f0c51e856a803703fc00587df013e09ac4e681b318062c1a005c0ff013e002c1a387f506a61e4437882c717de13646a4825d0cb6006c3f7807905120a0c2d08037049621741b98893066e1884090868f19ee146a125c09f00160d1c3fa83530f221dcc435400b80161eb404f882d10861fd412588570ee6180a125c5bf038e092a301c6030f211dce16380ff103607c43b948439202027a3b9c2c701fe206c03c87c717dd126e5368c8301be34ca163c7730fea223442e86591086002c3d680ff013e20b41b98a431332006c24d80b9101e105c16387df19ba215c2df81b9124616e433186a51bf5266642180ff133228ec51bc31915d526663ef82c7813e210c53787730fea223442e865901fe0dcc521809f108632ec00d8079058e2a6c12a8a37113a02640908759133128de3b987f501fe223442e865906e6290c65d801b00f20b1c51c809f0cbe25d451b4a9b8fde0a0a51cc1791056201464442c78ee61fd4446885d0cb203fc1b98a431976006c51c80ff151e01e46498da100e60b1a547c2790fdd28e607f87730fea027c32f827f066e049451b488d9086027c446899982121f7a446c0ff0ee61fd404f82e9133a21ae615885690b732b40bc882b100a0dbc1c847738ee6216c3ef4773813e190407f826b10d60c6418582cf942a2c1a163c0ff027e3174584414f859e0b1c04c400b813e053c3c8800b16821fd238bc2cd1119002e07f800b0fbe0c5c5b1400b8e2e03fc1668773194a05f45da818f070e095419b80ff04aa0b6404f814f0f220d4c16682f9036623c400589608ee7027c0a787730f211c5e07f814f0f220b3404f8717194a1dce5fd87728e2f027c0a7879106a603fc38b8a8d162a1dca0a7c9990fea053c3ef809f01fe1bc416681091086352400d81e300f20a0c12e8bee933303fc42d8cd70fbd216e4e2809e903703fc3788d4900351f1e12e85d305151c46388822500961aaa07fc85b0fbe2f2c07f8ce505da266207fc7c7013e206c1aa80ff0f21206e04f89e90f8d03fe04f885b0fbe2bec3b987ad179606cc3e382bf157a28e441680470442089c49f804b1536202c651885719c202e407f8b190fe9202e20c83b11b6a114207fc7ad15f61dcc3e382bf179606cc113804b0442081410081fb1646011c55e881b1472210c05c813702462a3c3d8880b028203fa51ccafb14712f2e04f885b0fbe1f1c2e38bcb05d21fd45fbc64119292f2e42d83090fbd2e362f4858895430afc5508abc91bb0c5c46e4b778b2225f25b2c18f1a952d0e0c7878a92370a8c48d4afb90b61f7c18c8afb013e1f1c2e3809f0cca190464f87f495f7216c3ef87c7013e0d2c50287f49503098c208485f86a2217a52ec3bb19fe33dc1ec49d78a8e0e8242dc85b0f8d235618e89d690b727ac04f4717813e0dcc52e46b58a8618ba1d7c2a705a9095e5e5849481cf0bac176801a813f039c421825710ae28ec04f87df0632) (ReplayFast.packedGroup 6 0x21ea467c2e9063222d46c48c150e79231e1ae83630fe2321c5b383391502036a45ec18d07292236319850f0d1122266568391032a1c7a2a0c4010fda15046cf48818952210243dc4d301b521ae32d865d01b5219e18c810e90bf0c646798115195626fa42ec4cf0a39215e26e84d118cd20f60688ce6907304ac68a8093186120c6053823c886f18d4234843690530ec437fc6ff0b3d006e3ed80db0cb60ba46c4830903be1cf40918b671a8226743e183050eb20e0c425866f08622122008c01100351c460088710904b004442f46c180221b022e7c0110b9d206e0088ae8902b00446dd4813802222220dac01103691fd60088d748fdb004444047d7802236023dfc0111a4914e600885388dcb004437247a5802230b23b9c01117351a8600886a08deb004437a46c380221b0a3b5c01115890d7e008835e8e2b0044590470f80222c32386c0111179100600884008d53004435446bd80221c32357c0110e291aae00886ae8cfb004435e4089802202222cfc0110e1d132e00886aa87f3004452043e9802226e209ac01102690b9e2cf821d05ce0fe41f481b3110a194432786530c72132c06d857d156a07d416d826b06c62acc4798b2d12122c9446081fd15b617b453044cb87f20b9c27184cb0cd712ac3ed44cb8b3e0b9c1f481b3110a194c26587f118160d14277878c8997138c32982d903660bf406b80cf01be19ac27784ca8cd72bc4301cb2d1212247c0fe89468b3f167c33583e9110a194432786530c46005c00c857d15ce30dc2b18c330b19167e1fc859f07d207940d982e70ca6180c3ed87f10f860b6c6d846038956138a2cfc2e707f20fa40d986530f3a1e7c3d482db09de1df406e892087f3167c257859f07f20fa40f488850ca618e4301879f0f462ce42c5460387d2221432981df03e619f460988cb0c061c8a33ec4b10eca180c3b4459f87f20fa40f482e7110a194c3f887a90b3e205c301cb490b15167e1f481e905ce1ea40f981df0e7a304c3b781ef0f8606cc5c043f987d2077c33586510c9e188c2b18c37084a005a1f4c2e707d20fe43ed86510c9e2ad43118ad70ad60edc288c4af0fa90fe644286510c9e194c31183f9002e0064007857d073615a42b585d90d9e30cc2c6897b15cd0fe631183f889971fc406e878288731e344fd875c886b024c549440b98661fc21f4c62307d20fe62eb84250ad50fa644286510c9e194c00b8019001e19f42be41f5803207d2173c64f0ca227f440042cf80ea1c7a0e8c4cb081505165328814810b07a446740838be20ae43064011802220942558011104a0fa40a282cf07f2020c0a283fd010a1e940e8878b05cd02160428439086a180a0e8c083010a07443eb814510721c5c3df881b107a18cc34486390cb22d3c3f6443380ca064c089839701f620fa1fec455032a002a042c0850fe90fee1e983ee810b02141fcc81300221dca042c0850ed600442588824810b0044412808507d31274414408783d2311a042c011104a162c1e987b10a86241415880850956144404c8beb08aa0fd2042c3d3002220944f680fb01322fac1fa84ab08a9020e00888250956051421940118fea0fa400883fd07f60fe404380850106128467b8d8a87d300441dd83e88023051400884338d2a0b9a058c193021d00460a288390162004441840b18162167c3eb8857105210cc18c84a90ed510ce2198b7b0f7d10ce0a28839087210cc2e38608859f20e428782cf1079215e40d850f107902c6058881b107902c605887f51052167c3eb88571596129440948578fea167c3eb8145107210e42198609160216c42e382b70f7e07bc142828d06261a2c3c581950156002a3fac7f51061167e595859f102607440a2883907fa0fec1fc8087010a020c2d885bf164e210e2c58543126d02c60a280b10c660b9e173883c816311a41fe83fb07f2021c0428083114202c41eb87f518e22c9a3fac1451072004621c8433002102c63fa87d707a6204c25c876b0632064c005811509ba02c240dc14505cd1fd6234859f03a2204c31a843787a61242163c1e7139d05161638145086e10e42198ae10c1227bc41e42c78c220b1c0a24791876a11f20a2c81b028a1f5c1fe83fb07f2021c0428083086e10e43fa84df104a12c424e876b1b160c640c9863507260d7427184d30f22193c33785a10cf620f4416c50f0d091fd61fe83fb07f2021c04280830fe9206e0a287d707fa0fec1fc8087010a020c34b87f5896e1284255876b1b162094608831918260f76234830b08fa069c61b414587ba0514132c4ab0d2d05160a287a507ba0ff41fd83f9010e021404184390866099430682bf0f7e234441881c70956139c5fc8a8a8297191c0a544038c82100a3efc31d16c91a360c7868c8a670c84535452189be266a27bc52109ed13ce29084f289e31484278445b8a42116a22bc52108ad1476290851c8a37148428d44f58a4213d2005c533001506460c8800a832b0654005417b82f6002a0bfc17f001506060c0800a8a17142c00544d589aa002a269c4d3001514c6298800a89a3134400541938326002a297c52f0015115622a800a8a5314a400545258a4a002a288c511001514b6296800a8a5714ac00545138a26002a286c50d0015143e287800a8a4f149c00544dd89ba002a272c4e50015138e271800a88a7114c00544e189c2))) (q (q (ReplayFast.packedGroup 6 0x148205ec49d0aa212843c680bd14de08142bb8573113e184424486748aa317bc2508a81151202f63c989b7032608743ff82d9020611d450a81fd09be1e5c31d8ca3004e038405e855095032a04544c49d0f192a1e27184d318b60eaa540c4a114df29bc538c4a50f0d29be23a85430b1624dc2d88521143e1e5a536c31919f129961658bb49073005c00c883892bf29944af8a6b86320c5c3af4a65939e1e7a530c1eb16ed292e2a1856494731f6c3b1879d0faa33fc3f0445988b228e251dc181107e0e4238ec6a90e3928e645a8aeb0e610ea61d484e1109525d622e83108b97197c1a383530b961ff413d8798913b0bb4543471b85e208b4093809886631f4c0728d6a859f2ed408a427d84ba174c2a287c7050a15ac168874e84f71bc413d840908260974689872900f2317454d85d30baa06cc4318c0310d109ee51d871b04f610ac6338975059e04fa13dca3b0e3609f444e871f04f628e213ec33114760cdc13e8a4a9477049451d8c6694972a3c649813e94771bc409180730e5128e63788985051a0a1403c825d0e52354c633424b910a092c3374a29916a2bac22c87288097012c6e14a1585b2331452583109373136c66c48cf86a619a2198c71f00ea0dbc4158371100a04fc19881251452319a251c59111f110fe2698c6688430c5c61d40298052009c18043f38b7e2eea043c31b010d0f9e6b48d86860f0fd421083f284af08840fd8580808b0b0c0228226809f095c027884905ce19bc2e8874311c634ba027c257009e1f0c18387a903d20c5c4af89b8860f013c3e182bf0b8e0c1c5fb820515321fc2183c257060e205c1f38b710f510f9e027825707ce10fc25188490f86171c5fb87f105d2233c550876e8d23171c3054307809e095c1f3843f094621243e185c7060e1ea415f8ac7009e1f0c12b83e7087e128c424858b0a86241442088350fe2233c254876e8317062c04c44a3825e148221fc3e704ae10fc42586911092128c4994691887e212c318878d009e1f0c1aa85c70cca19043f88373103d128e2e88690887f1e3402787c3087e33ac424443f87ce138c12b82e709a6316c06d43e784ae013c3e1843f0f520f9c42485c717ee1fc446784a29367171c1fbc2bf11050f9e21f87a9009e1f0c15f825705ce19bc2d883e71106205a1f3c5430b62162c307860b088617a44d983e707ee15841df8b3687cf010c1f38bd3044d26ce2c189b307e927be1738c5a937320d43f844a38b8e0afc2a1876f0c1e182c22585e9102e162c48284a2887f095c21f8817060f0c5c0f48a15060d10fe0f4898f0b62150c2c6856907b6112c54a8031062e10fc30748e38632202e60a88b51a561cf23ebc71f06711e960c281148e87134c27180da8e03026c3eb42678846002a12bc84504ae1fc4380803b0f51055618b82e907220e4c41f874302aa196c19b895f11c6099a399c37307c51c0602787c30dfb1b142ddcb59057e070c2e183890c1e182c11382950b7615642258447004617d41d887010e651b1615f81c30b860e24494860f044e2b542ac844b088e113c011861107621bf43d2425784ae1b123e0c3770f1620fc0ca83988d8b1ea425dc31719c5095e42282570975046e08d811d0fd912ee02783890f850f8e18b83910726060441f43898b86070c15f82270ab2183c5f1802307c6202a12bcd2f0642013c18c82570ce20e243c68185078e0e641c982a510f20b543b6823502150e26422804f0f8634743d482bf0692191c2e182e106c62acc0a58327023a1daa12bcd2f0642013c3e1884b015220d4425804f04ae2122054c319030a0f1c41b839306ee1e2c41f80a9026e133212bc885126632842f1841309e5013e51d85b1009e28e4424419783de21620a2c42509f1013e53089ef009e1fc41708a3b0b62366c2df85b50b8a273c3d48b49040a212c4b8898306220d741b080e5032e12ec40a878d061622741e38b050ede03b4420825707120a340a286c484af18cc3e0851904ad20561a68bc4832f09ac17a88150d5e1c34110822500421b5c02581d30ede065c4dc4a61947607bc6cd428f8a862164147856a93df28ec2d88d9b03de2164599876f063227ba520c50f092128ee02787f11476259c4244a3b933228e6337864f0ca2036c51c84e29333266442485dd0baa036c2698a399a5e0c6422c89b8942b18ac17682eb16ee1cf24f7cc15137328dc4cdcc130e79266602787f112cf1904331492187a6166248fc4070826177a43dc63507a6281a027ccdd009d1d462f78b96809f1d446cd804f1096287c3a8c2e9109221ec3288ccb0992134c19f827f12ce257a027c04f05d20dcc13cc6590d121d4419c404f809e0ba43ac8921123e0cec32e82790a3a056c6568967863234ba13cc04f1242247c19b825504f2251e0c08195013109e6490891f009e0ba419b839504f20c22491cd9b143d2486261887a923f013c3ac835d09fa276c425404f89fa133c43d891f1096013c31d835d0cf1013e0b084cf0a3a013c490809890f72124329887a924320140ca8394809f212c27e82e904aa0ce431c89cd009e17a433a404f85d2095419c862502c2133c28f81b303da076c0f0873d01821ea44028c13056a1dbc0fd82170f2a088c0278816923f058417488051126288c12a8bb5013234bc0ca487b909219bc65085d501b51a4632686911942) (ReplayFast.packedGroup 6 0x31643ca87b704be03944e4833703f62132063c3390676097c0a285ab0819030634b86950f9a1f3c06080c70b1630ac3e442df81ca1e520a2c6350922316431486250b1206a419c40c78bde36b42f7879b0b221f242df8c3d06d60da459040c18d2a1f3c06085ef018e05141d783cb0a6a15c2063c0c10d2e1f3434a87cf05be031c24980e51b56039430d86210bde1e6c61e835d06c61ee444f833b03f6057445783fb907e235216fc6210bde016c1e5848f09321e6c61e836306d60da43dc8b21134e16c43e48c6311f60b7c3db8d0d177d0ebe06086970f9a1a543e78145079612643cd85ef0c7630f41b583691642269c2b886750b621f2430b84fd126e1f0c25887610326284c1d782df148d0ebe18e832989321e6a0a2c0c10d2a1f3c34b80c7092222842498c590c4a11bc3e184b10ec203ec0a2845308aa1b3c04c8c8b18661ee20a2c7c30f9a0fbc08481a70289031e34a87cf0d2e1f3431d8ae281831a5c3e6869500b618d41e983290f6e069c3bf834d0f720ba41d787ad120a236467885a908260cfc68a80c701821e521d7c3d30c6a1a5c1d787cc86531a5c34a83d30c6a1f3c3e6863b06520ebe29a86290a8612443e4852b0b7e2eb41fd4329920a22b4549416f8422235202dc16f0f9a016c3db897502121f0a0b7c05b0f6e0b644ba87c3095e12ac3de869708f2221c17c877f02de2bf448c416f80b61edc4ba87c301ba035c3bf8df50ec10216287888d07fa1e2a02dc9750f8612bc25587bd096212743b087c50632064c02d87cf0d2a143c1fe878b08660e5c1d7868a80b7016c3e6867112ea1f0c24e87c509621d8425787bd02de16c42df87c9065217bc4628085173221743cd43299672211a0b7c05b12861f3202dc9750f8612c402d414b82de0dac5fc40a989621f0a02dc76112ea1f0c48a8319060a2e0402d8ad512ea1f0c3b08aad0b62304c1e38d43161a1f240d9855506320c145c0801d05ae327c3dc816d02961f3c34980a9085613ca0a5c3631212052c19480bf0c052ab618c83050c5a189c3108c9f0f722454499866f0f9e1a5c3238363094229a43e283d3155a125a4bac975166930c623684690201133623a84cc92eb25d46188c5f896e1d8262dc4d7172130c661884df0f9925d64ba87b706320c145e0c62d178130c64ba8c3098a70c6403082ce989b12a43b04c4583021c2c1c84c31980a30c43e44c3b899e058428d4c3197ce1eda616c63308d218bc5e0cb9317012cee049837517b229043454975966a0b645e087cd12ea0eec27484d705f22bec36781b3167525d65e087cd09da1dfc59a82d9110e03443b082f90366246418e806502ae044441f80e512e92f0659a82d905f206cc33485b10b7e1f241dd88d70ad52e4631a8b0696cb128426f4b3596ca1ef238ac69f0e29277e234863513c91cb62df8bc10cc91b7e5c881b9136e17d44ef872c84a717a459a41cf85b2272452f814d0cfa132c36f869f039e094a610cd0f04492fe607581490a06054a462c1fb040a23143cd42df83b20b7a266c7c3099a13b43e644cd8f861edc5f387c9099a01043dc44cd8f6e27340d98be70f9213b42664bf18612270c17582ed077a1c923d2c4690f29069e0d384e10f85069e0c687b709621d841e38319034e289c0d987a514da1e6c02182b7044d2fbe25787c297d312ac3e144cd98061f320d3c1850f6e0f1c18c8c9f116a0c1426681a700661c92064cbd30f6e0614064810c90bb13f45cb40c98f7a016c030818517d212843e28671019228cc4f6825f82c22172064c05b06ba0d8c3dc865301920484392825f17d52f4e0c2831918260f1c0858305005e069c3924bcb8db6132a5dfc3530efd2e6e2a382ef0c5d2e2e2a185e50ad52e061758d3c96fb31541844b6596ca1f3c25287c509721d8425983db09be13843e6877f08d231243dc89e706a628143db4b65895e1f0c25287c509660f6c287863311420f5c34a8b650bee2dde26e84d10d9d2d96319850f19221a1432a8b5d96ba1b3a5a7c85113fd007e00f802504450b961728cc296970c645a64b218c162c843044a478b22019455e8a470485021604283c68e2b1c3c38a4b39810a263a59bc6750cee0dac2844b2b892e11bc28e46b585ce1ad2583c469160d2c9e305860905262c8605186e496330d4c0cd841d86a62f145f98bb70b3d0b7e0f5872480530be45f88bbf05ba0b7c014841c961b077c5a54b098b1e2a8a251c54709452c1e1e9879511422c160b2851c960308144e44afd85ce19bc26d8afb8ba2357a409c06b00d20b844094af38d2e2e2a418c1e510623182576c5490b5d0ca630b8611064d0c8e191861306512ba602c8c4495ab064c08a4813849a204a563c5ef14d218442b94ac5809e31443ed4abd80ca044a559c05f08b92906261851a832311a43198a4082ff06440bf80988b9f11b41cf43e787ce173a553c19108aa002a551c54b041e1eb254ccaa315271eb44f68a8b83f62a2607289c89503016c0864a51817a12a43ae49078632154645a877d195e351c4e740bd817a1e0425083190326154452889088aa302f43c08a050f050cc65a68792817b128405e877d0aa21e5c483819315020d443bf8a8d06ba0cc438f4a81863a064c48389430b8e1dfc166838f14df1f7c38f490785b21e0c483836313fe26d4531894104de06622a8c4a1093a)) (q (ReplayFast.packedGroup 6 0x1f6c250840b07f6082c23d8ba70ae20d7429a8b6714c21cf417788c688f717bc1e787090e0e11ec49a860b0146111c355836b0ee511ee2db85c916c22e542cf43fb8bde2e6452f85730aee13fc28183690a7a2aac5b085c90c110d6625088408037136c3d484ef0d26212c34b84a11082211c1028b490fe2247400d41cb80ae13b40e583fb06b210ca1fdc7a9108a0fec564869688a70afc47243fb8f52013c1fd87da886713bc4f7895c87f70afc1ac897b0fe2332c27385b11105072e0e583eb89761f6a0e5c1cb06b312cc34b41cb83960c7425c876e839704bc047882f17121fc41ae878b1096139c05fc64706860b644848327049a19e457882f9017e12fc0e586a2865312843ee4307842208f2157c4a10f55032632380fe81831134307405b8cb60bbc37d405780ae1ef45f78b3500af015c3e284a101821f341ac87b901921f0c02b87c500b613843bf83530f6e0ba46088c4c834f1a1434383770a35030606087c30193015c1f540c180ae2d943e240a9843a0c5c6a789ce80af015c06087c301521f3425580c9060e1f3c157863507a61244285832902121f0c25581a709f10d6602d834d068e069c3bf432980ae03043e180a90f9a0c1c3e782af0c6a03241e984910f2a12ac25887610326114c08484250f6e319418c887e860f03043e184ab09621d840c980570a1e021432a86570016114c36742af895612c43b081930c760abc3bf898b0f6e0c6457c8392855f12ac15740c981821f0c05487cd095618b4064877f055f04240d340c989621d844c58c110f6d02a606087c301521d12063c6530c5a11bc23887551a2902a6054877f00b603243dc83450f6e304c1e38d43161a0c6402b80c707320e445da818f0f160abc15987cf169218d41e981ab0b11031e054877f00b603243dc83450f6e304c1e38d43161a087418c82e1018e015c21a89710c6a0f4c0d5891b0b121c2c15381af97d604520d5c6230a9219bc65085e28193031c02b815d0ca602a432f80c100ae11fc1ed805b0f3603243378afb10f60d643e78633129d03263cd86530efe1f2406487b70cde32840b68c6c819330a43e140c7818e02a40608057019105766528a6500110326064835d0cde328426386cf09e61f3c2d2819306c60e4c1ca87b9063a1b4419b8435018a2582064c653110a0d8c3dc40c78ca20d7405480c100ae21ec33784c70b621f3c1b583690bde36bc59040a989b603043e1874500ae030405487b7030a031c23d818515fa0f6c3cd891909de0434367806109ce03243e7878b12d1031e0c28057018202a43db80c715fa1f24072815d063a1e6c27786cf0fa60d741ca866f056e0d742d185a11ade2f6431a83d30f9e16241b182a30f7206ac368415d830a32fa054c0a90ec20c640c28cbf17a5031e312861b0c72194c44287b906c627943db89a101521d82060c0c109da016c06084cd05ea310c3dc815d00b6030426682f518861ee43e6835d06e61f3c31d80c1099a30f44ef40c188d2016c3bf80c10c5618845e087b706a60d143e687b91a02031a060c77f00b603043dc834d068a1f343db8c1118be137a060c0c10cba196c5ae40c18efe11a402b81af0f6e2e4c60880c1067e08b462f83fd16ee200c2d687250c5e1234466425f90f62e420d7c05700b60d4c3e6866f1942135c36785a10b461b443ad88f506ba0ebc3e740c188d22e4c06081af0e4a22d418b8be703ee2fc20d7c057010a1f3c2348c11115e1e5400a88c307fa124c38f83cb07c60ca2060cc1118bd015e02d80c100ae1f3c34987cd09561f0c234825f0efe0d341a987b90f6e37743ac8659172630b42d681af0f761e4212fc0c100ae1f3c34987cd09561f0c02d84cd068e1ee41b9815d88d205746438b9309d61b3c32d8b670672098c392415d85de031e1788b930e49015e06080c700ae097c3db8c5f078e304c0ae425f80ae1e6c06386710182296c6d7863507a6211c3e4891915be2a644db83d3125219c427e825f11821ee432982df03f6160c3d685a70c0218ac1b7833a85bf2ee4172801f0586073a0aec79b06322c343e48b1f0c6a0f4c0d1862b0609015e02b87b91866015c3dc8647018e18d407f89090c520b7a02bc0c70ce2030452d865302ba2a8c62d83070e4a015c0f58272860f0f4c31a847105561e54582849080af030402b8aa307a618d439288e70bce0174314862d07ea236c3d6890508b633c43a48c2680af2a8c1e98635137a2764032831d0e4a30dc18383f500ae116a0aec3af0bde19c40608a5b0ca60c8410e80c70cbe11fc1ed805b06ba0dac1b484330f920fec2b883cb079e0574382870909fa1bac355835b089e05cc29143fb8bde14d459085b1126e2fa20aecc5909260ce419d88af02ba1d1c1fd44338bde10cc4d340c7818211fc1ed80c7043a16442c787c90bde14dc43983af134e0dac219c3cf16421c1c2d985c110362d843228ae0875f17bc5348613174e0c3c554867a818f19c40608a5b0cbe11fc1ed805b0f360ebc1ac80c7081b230448484fd01ca27b2063c67107a618d406087b9018e0e0c1b8840d0fa6039459589ec881b1ee464f87b686b32d2451983590dda1c1c1e78498875f1e6c33880c114b60d741b187b90ca6031c1d7833b04be1d421d7c6210c5a0ba43db8b01179e1262063c0c114b6194c31a83d3018e18ac31682e905de) (q (ReplayFast.packedGroup 6 0x3b444f40eb81fe12e4102804b197a229c2bb889f0a7e118c1e780eb0576146a241c4dd162d118e6a8802116d50b9617280e0884b1144355871883c30b945b641a785d6323a071c01f05ca1a6c07140ff94ee1dd407f84b310da34bc6e7876881ff081444f857709061dc46d78b970a1e1dea047c0ff05fe07840d386e90bae1094499877b011e1d1429a862b0a8623ec23147458ad622740ef81f30e7d1ba60f081a718f61744499877b0dd21d941b1864701fe151417f808f113a29a43a2862d05d61cfc3a48b748e8b07840d38c7b05fe03fc2a2808f113a2df431746e981fe07840d3854505fe023c44e82e916fa3422231ca670ebd078626b8462834f1dd40d386e90d260782374c2e901fe364c29581e18ef61ba43e041a78eea1d943e280ff194231ec63780570cde168c2d082ff0f7a1dec0d3874503c232bc3af81c3057e2d6411081fb0dfd1f1634987bd0ef5078639f80ff194231ec63780570cde16843b282ff0f7a1dec3438b3b0f161f143e1847503c21bf43af47c59056327207fc61b01fd1f0e65084f28ec31a543b046e987b61ba433882ff011e316c69746e9963e0bfc23dc4a1058b14dc2f789a710e60fec1e7847b0e121c1c374881b0c12182c22782c48f8328bc17f47bd85fe118c51782ff0ce2023c23483630c8e279462d87631692188e0f0875e88c734bc17f41e1862e22d469d89ce81ff0b9c3ba80ff00ae194c3b2864d0ef60d8c54f841705fe170c5778af11a62118c160876a81ff194c3b2864d0ef60d8c54f86390c4a0bfc2ee80ff0ebe0b3404786230eba26140f089e50ec5188e326875f0ef609ac329876505c2189c3de8ba10c451ef61708a6b0c4727443b140ff8c4603fc3b4462385fe023c326877b0ca61d9431c86230f770d8c5a483d30f732cb433b81fb171903fe173864d0ef6194c3b286390c461ee45a480fe8f730f6c10e85988f6f31bc663479b8d66014433e8ccd1395179e2e485e68ec31f041f14755893a1dc217fc2ff09be1dba17fc49d0ee20bfc34b87610eea138c3aa8a9f18de19bc45484af00ae16842d189490ed218d41e989050b12163c0fd8d8f0ebd1dfe170861885ff1a5c17f87610eea06cc185830914d6189c0e1805718de1d5217fc76309c6139c26f8755153e1d746378c1f00ae0d3c3bf85b10ba21dd40e682fe8eff139c3ae84e3153e1d546378057069e137c60f8ccb111e1d923b0c9ef0eab134c2718c7a8ea316c42e3856b03df07bc02b474983e6162c4be47458c9a2272131c2631a291c964f78cc68d8724cc32983730d2629fc40f88a50c42203426b88388a7b09ac23a801b06520d3c250878e8a03213c3ee8a190f5507962c881e51be1080e2f7844b089e111c28085030d8614f455f8b6104051c160c9846910bd1bfe2a486350b42162449085808df7193c2d0866e8dd7134c62b46d989aa19120cbc19700ad07760ee8056828f31c4316846d08d610ac0a346d18032003c00b839c89f31a5432b850d09f1152e2a583a08d9f0b9c46846a383ca015a10dc9170435191632284e31b19191658b84e70755180e41a87e48bcf2aac304424f8a7a093a2d6c1930d2a0e5a2d4c2e106c625022d3c4b709621f6c26f84b90faa12c43ed84a90fba12dc2d387e70d2a021432a865709ba2ad22d3c4b10fb612a43ee846909721f542d38c710fc1169e61587e48b0f19643d3868e83ff14fc0ff8c0c8b0732d402b457186d61c3c3508b568aa3139455a452b8cb20dcc343451b8e0e132a27cc3fd153913361cd8568833f0c740cf8bb506ea0b2c1c844c787260e6443c8163054a026225fc319032612ee34b8392823f1e4c08f87970b7e190425d85330cc912ee32085bf0cca0d2c05444a3862e08742a8448f906a015a08fc21d0f26047c3c08caf062e22d46a3830a833f0e4c1cc8377107d047e08f8799033e1d74349864d1b66015c24684b10f1912366378116833f1a4c10e831d120e1e046d98057059a274c5a18398823f047c528878f06c619c4170832111822b4459284fd0bd2067c3ae830d03f6161c25c8786886711a4624419f8d2e0c740c983930016138c43c843b0eda27b208fc36314a2191c170821d096e1d7448387811866242452f88c115e22bbc5928db309fe17b408f832d033e234c6aa440b935633421d9c6ff07650fee27f8b9485370a7c14d424d8692191c607824d0235062e209840913de13cc581417b82f6062a056c10f015a04421f5c2ed0821006e276801a84e70b044a241cb83b2128a051c5bb0f69023e25087708037072c02b801b009e10cc3ed8845039a170c0518273043a0fac47982491b6615642aa87f1004e14ec047831d0ede032c34f8c010db21064106860f14be0b0438743eb8866211402b85c3009e1f6c42588850c6225544158db30fe20dcc343825384a60e52139c057086621143d485bb108a1b1402b40a388662b14422401b803621142e180a3129231446a281b30fb6273c3d440a38d26212c40b80a30d8a1ea2051c3eb0b1e1a4c42586970b8607346e38555074614d430b853b05fa009c2508249108224143d689bd0bd207ec3b786090c16272405183e880371a5c40b801b09760fec20584a110821ec411582728817150c25d87db0b221a5c2508841120a1ec4158827303f608a44158ae514bd0fee349884b0bde0b9c2778697102e) (ReplayFast.packedGroup 6 0x78407f87970f1a1e1c3c782e50c6611a445b87810632271c08840ff82060814170897106ba0f2411180ff10920b943ed40ff8c66040c10282e10622039423480ff17a214dc43082e50fc1088e3ee82e510a50786326869317b21e3c2768840826b067425583cd026a0784071864d079a0674170897106ba00042f484630d262f6419441e196821f94424831902d6015c4d181b3038627d4430416b86322bac49e8c130e8104d60ce83cd0206081409a40e3879a040c102819d165a088c3cc843f01c604d61a284a103c1038e1028b2d05c225c4081831101ca0d744c187e7063228a402b8987061605ac0d9822115760af40718134887f12ac0ce4223840a2cb41118869033a12ac276884a8447088c1e6c205033a2cb41e6826e883b296c1ca43cd833a0f3410282e1096621b469787690c6611a45e8853718e21dd21e6c4b703390d8625b877884df12dc3bd419d85c225c41b0835d040a0c4459680010bd200840ce83cd04de1dec43489ab0d2e1f9c26f83e18962013a137c2e106221a54345850f04de143428782e10622260c17f864d197a03b44998ca10a5228ac1ca85d5056e1c4402b43cd879a1a54345850f07c2139c137cd9d0ef106760108205165a09bc0ce83cd92c621a20cec0010bd20b844b8819306ba1a540ce868b12f6144c112c22500ad09be010820505c225c459680010bd209bc1a2847912f6015c1ae819306561a54345851304490cae434884b0d2e092a137c02105c225c41ae8205165a067443484bf0fcd0676170897106ba0814010831101ca064c0ce87e5063216b415b8b9c833b0814170831101ca00844b8835d000217a434a868b033a143c25f81d3893a1f720cec1930d2a146c43380f189be1f92025c34904de172408d832a80430b84102831112e2000432083cd0096040c078843f069a20544ad8665176e20d40cd8605083a1af4357822100421b1c36b81d3000a067407a8575090e186221fc10305c20c4407282e50d2a146c0c984e110ce1e02078c10306ba2cb442580f10f320f243f382e5936a27fc0e281b705c903c6320834d12b620d40cd886300ae107407887e680970f34170897106c2081459689830642000421f877b109613843cc8c19102a2edc025819b183910fe10282e1062225c41ae86410bd220d402b8b3f087d0f36170897106ba08141888b2d000217a45a083cd106a015c4d2843f8d2a1a2c2878513100a22f41f0c75d01da1e3a1e6c2e112e20d7400085e904460f340c986950432123a1efc46108be1b3435743cd83261a543458513044a197c02b897b0c050896402839484472d04170897106ba08145968799079227143f3400197ba089405680010a5a088c0758205062203944334001972e0002112c0eb04460c640568193040a2f7c1ae8397056e0894021811301ca227a15dcca1087d088e11180eb015a064c055800117be0d7415d87e70a1e223400586550cae108c55a42bb9b5e0002111c0ab015a000434a8daf0fcd078616c81e1036e0be2055c0eb015a000423f8103040a247402b8a771b5e229c5cb853f0a1e07842e580ab043f1a5c43440ab832602ac43488610c66143c509800b129e108c58b85d30caa2dbc44686850f160c4c05a8ac2815722143678863111a18cc413850f0f160dd41bf8685001602ac1898ad30511086618c882681130eec17c81b30ad62f1c40085d3028d0006102808900020892044c0ad01d6040c10280010aee025430683df184234e46b3400181d602b40c9800114ee0afc00f82b717be0d741028395071e1a5c34a831910d21f9424c8b0109122e6200fc853109e086417386970cdd0006102857700020f845ef8205113e053404a857701d6040c05682230576022435886ab0e12087c15b819306ba01441e7801f091223cc5cc8395071e1a5418c87e684470254305860d0b8a0f7c2288d3918410256161809481e30c645bd400181d602b4102810317be227c0a688a70a7e185c53b8223044a0afc16186c10576132c36586d501e203d400080bb03a6221c0848353108213843c740f1840a15dc11282bb17be227c0a682c309960afc02b82b7044606cc45386110a6a0d7453b80ad01d60f340788489190619d424e87c10e8a1ba43de88228f831f8443187bd863216b23a2c74511c61f6a3a2c3bb09a215ac34e86b71ac9078616c82f9110e07140f0406780ce00c446b8cb68dd31f741e687d48a37013c3ed40ad895608144538a770aee227c30883cb01ca1ba45cb84fd0cea02b4422891110c502b62558205113e039437480eb043a146c05688e28a37229c30886e9172e13f433a8205113e128430b80eb020612cc2bb83cf0e121b3407a80bb01722f7c0a680e5079614d425587450a361f6a3a2c469116e1afc31987e710461ca417d88f30b960eec0d981bf10d2135c38ccdd300ad1ba6102889f0942229c30b80eb020612cc2bb83cf0e121b3407a80bb01722f7c0a6853514ee12ac427884110320eec35b87dd0a3723cc0d9851a8d6f0c644df8c5508f902b623486bf18e20c64056469b908a218427687928a37087428d829305861aac38483cf07b6112c2cb88e10c11146e4ea860d079e113c38486b718410f261e38a6d03662bda1dcc3b90791118e326869306320e4c1c88bb502fa1c2c59d40ff88d218cc45b8c7107ad03ae07f80eb040a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ac0d784e31ab906be25586970cf6047c3be8793035e1e64323865f041619bc26986450baa15240e18ab10f0e29443c786350f7519ee1738a86835f24cc33d84ab0b62082c349864d12aa197c26989470c8a27bc2d085d50fd21e4c08f849906860d741bb877d0f1e0b843c0892b13621e1c3ae8319035d19ee2d8820b0d2619344aa865f0956134c4a3864513de16842ea87e90f26047c24c835d06ee1df43c782e11256070c4d8878705f21d740d783190f0109c63cb866f1942134c32289ef1af9082e33d87810daa082c18b827086630d5c37986ae84170cc41058797143e1b52198c67b0f02082c3cb85c70b7e0cc237ccc15182634ac39846d58f3212ac33d87810daa0c6447046d591c21a54105879703261b542e38bf70f060dcc1c9467b8416179e0848796887319c452d4271857a1df2105c20b0f0609c410587830bce1e0461987991172098c1a189770efa11d416d819f0871179e10587831172038c5b8877c84e31a4c6198798841722e4105877d0cf61e042f382e905ce27bc65083ab145a0dcc138467b84161df445c867b0ade098a33dc20b0efa179e3498271857a1e62105c8b905421e0413886f90d261a5c1ae838507061c7c3cc8ac7044634c404d85ef03f6082c33d88310ee6140c2f346f9917211d413886930d2e1e642578a510f0e1e3c3ad866d0df11d6e16c81b303b207ac4c487310eba03e418e806502211be62c886f9038213cc47f8a2c84e30b6445c847504c605743ae875b087209c44c448b984ca22e43be811f0efa1e0c0ae88e189621d723adc5e90bde1e643ad849d0f1d22e63c982bd16b21e6445c85350baa1fbc1d54275800209d44a448d391a611f242dc7eb10b61e1a38cc1dd0e3118f644f862b0f7916f617687bc8a9b16f431e8662848b09ec3fe421b8436091212dc54d04b616ba44dc31910be20de5e6830488c70f1c0f7872b0366118c601874088c70e7c1cd847d08c51f0e0f7852d0ad5118e2078411080a226c1ce83a1078e0c6464f857d01c60c14313862108c607ec2c485e9164a229434989330f860a0441b4463860a0b5c596830d114a0d74231489b95ce350c44d48d98bba22d443c872a83db07b45bf48d383da076c2e7485d8c4a217442685ce894f129c3bc48d18f0e35e43ae48cd8baa33a2253c853094e2082463c64f104d1e863d085648f6f076c61b445f826e311a02bc45f00ad05ae0b5805686570cac02b42198432015a044c08900ad1d163a2805680cf019c02b46c38f6e015a135c26b0d8507960f28056918b2ba402b48319062015a45bcd6500ad05b6135816c803709ac00d41ab84d606aa456c26b171522a66308056891b123402b427b84f6015a453c26b18852226444805688b3116402b427d84fa015a452ca2900ad227e65b8056913b266402b424b8496015a21ac26b08691f1e3e3805690b7216c02b488f99b6015a43fcd0500ad21e6575805690bf28dc02b485d9ab2015a426ccb300ad20ee54d8056829f053c02b4839951e015a417cd4900ad1c5e38b805683eb09ac0fa46e78dce015a416ca1100ad159e2b380569057288402b482798de015a3abc75700ad207e6568056902b30d402b480f84d6207a039c07300ad202e62e8056826f09ac09b469d8d3a015a242c48500ad201668c8056900734d402b47f598e6015a3e7c90b00ad08ee11d80568f9b34dc02b47c99896015a077c0ef00ad1f1663b80568de31bc402b47c199ba015a3dec99d00ad1e8641d80568f1732e402b47119486015a155c26b05551c064e980568dd3305c02b46d796de015a36ac82700ad1b3e5b180568d9b1e8402b46c1901e015a358ca8d00ad1a6640280568c8729ec02b460393c2015a2f2c26b13c5178e4bc80568bbb24f402b45db91e2015a03ac07500ad0b261648056810309ac040425d84ba015a12dc25b00ad176613585e485030a0402b45d58baa015a2e9c5d300ad09fe13f80568b5b09ac2f1407980f2015a12cc25900ad0b36166805683ef09ac0fb407f84d601fa16ac26b05a90a2e1458056850f0a1c02b42898512015a03dc07b00ad01de03b80568aef176c02b45358bba015a142c28500ad0a3614680568a5b176402b41e383c6015a0eac1d500ad076e0ed805683db07b402b41f183e2015a168c2d100ad1266319882c891f0d74380871e89132f2442f42b3856617fa1f3c35107cd121e1a882d905f22f1417d81bb0d321fd433440bf86c602fa131c6cf00ad005627684d709d2137c3298487002a0bbc1318018890f0c7423487df08fa024c38f848700ca2e4c08880f90735024e18e809302fa2ec2243c51d0132024c234896d01f22584406833711420984007839c84ab095402b44618d26067a22fc31d14be27241ae80e5090a2a340c788f100b20442228c31d05b2153c233805708be10fc22881fb1b7a0e4222fc1b303c6075446f85cf1175114618e854f087e1d1c3368284887f08f411f80650b250a7614e829f14bd0f360a88da285070a0c02b43c98c6a27641e980650b1e2c244a588f685cb0e6c23e40a1889e18340508522857b17bc00042238c862cc20f0ca910202022c116419d88d211f40c9831910ce27d407c81df186d04d62d3876281ff0c644058c13182a1adc1e1839a81c706741e680e3026a040c10282e1062203944b8835d000217a425584b30942) (ReplayFast.packedGroup 6 0xd4349820a823f00543be80210f26286417a80bd0f1a14cc08f8799040f1934349848c823f00543be80210f261ffc13a80bd0f1a2944323836313be1e3a074c0bd0f1a00d432f844915b21f342f182d10e9e11f201ac01500421e4c3ff8c030f2d00560108793023e1e0c01a875d063a00543cb8b3d059a223c06386b103262ed452d82550cb2224c19b87110c420bc446187310d1e01640f182b10479031e1ae871f070e1f4c0728c7c802b00d43ae8021023e1e0c05e878d08c21e6452880150f1d00d60108793006a0b6400940358042047c3c180bd0f1a00d41ae837301d21e6452882d9091e1e3c0d0846913ca18ec26f8796806b0a4401a80c681d30a44010811f0f0608743c980bd0f1a0d741b9871f0f32026c528814b044634c416c848f14be1f4c3c780e501d211a43ca8787089608642e0870d040e1fb2148c021023e1e0c17a8793017a1e346648c5106a21e5c13584df052614f2063c021023e1e0c3c980bd0f1a0cdc4068255096e137c138879718561e6201ac021023e1e0c3c980bd0f1a031c31682f105de0ccc398829109be1e5c59e82cd03c60a0c01a847c8523008408f878305ea1e4c05e878d0522314459e8cc90f2e14f4135829398b61f22148c021023e1e0c17782f10e620ccc16681e3050a0a0c21784c907561f3427b40c78042047c3c187930522186c0d08c510672095425b8021023e1e0c16687930a6e21cc10e80bd0f1a137c4a38797018e16fc3cc8c3d0bde0dac5904291820622bc0108793017a12dc1488b3d0a421e5a148c021023e1e0c05e878d05221e64528878f08d2125426788c309ba1b02148c69506ce203a124c29d0c160a441498a5e84330924372860e822f0d1c4f3402180421e5c05e878d022e08640108797017a1e3430285ab0a161e1c1dd85f316e61df40d982bf0df20882285c0bd0f1a008428587968c0b00843cb863d0c0a1e1a31ec54500421e5c17385d10b5e17a405e878d0be6210c000877c8c0b02f43c6850b8966137a10cc0210f2e14b410c877d0dd21e641318697057a02f43c688430f91086605e878d00421e5c56c85450dd21e6413186970a5a087435182cd0432205437385f3051a1e0c2f787870e9e2bc4577844b01361b9430640218c7a0084423850b059a1a8c31e875b0f7616c41428255128e031c4f38798818f1a5451140218a16031c3ad877d057a00843cc87830d2a18143dd463d8a16031c32f863d0f0614cc22c831701c61df231ec50b018e1d6c3dd85b10cc2217430286a3059a0a84652828504aa251c51187570f3218761ae8c3c8c0b16c43be820500020af42f486050f3214ac110861d036618f42cb856490bb1eec2d880c70a161d6c34a8799187a2b841ae84fd017a1e3415e8a510efa1e3c35182cd08d20a1412a89470d6223a41eb896d114222bc40647bb818e142c3ad87bb0d2a1e6431d8c3d0bde2b84305815105260af459047bb8f76287c3cc47bb8a161d6c32c8373111a1e3c538863d817a1e341dd87bb08f9142e063875b017a1e342e38bf70f0627a41a8878105d20a84608877d057e182c2f787990d2a142c32c8373111a23441dd8bc6818f18f43cc863b0a8602f43c6885d10ee22e447a80c6917302f43c682eb05da1cc40f9803690ef18f43cc878114e610b442e80bd0f1a21dc316846b08da1eec42688fc90ef18f43cc863b0a86068405e878d173618bc1788731147a227a42ec75b017a1e3442e878114e6196c32e84dd0755217631380bd0f1a2b2c4cf8c110f0e1df43ae8aa10f7918f60d0875b101e1e0c539878110ba0d2c0f789970eb606844078a730f0202f43c6878310ba0d2c2de81ef0c82150c31e85770ba60eac23586d50c5e00dc398463d817a1e342de863d0bba1cc242ec75b0342203c423c9010f05203e34a850b0cb2255413847e990ee09641778d730fae0b4414247c989661e1a3ddc0bd0f1a18a4235846d0e321cc444f85770ba60eaa3adc0bd0f1a12cc25087871b9e1e3a37cc1fb040a06842a186f38b16160236ac2eb13811ade1dd89030d6d19ee2368c548bcf173c23e449b811a314a13fc31b137d04a6235885c824f1aac390407785e20ce419d82550252049c04c86c1029e01dc14642198d4602f43c687970a5a20cc3e48ad8841702f44668cca83cb0b340f240bd817a08643cb820b143d08663cc849b04fe1e0425588e10d2a064c10c420b817a1e5c24d827f0f02082c2d885bf0f2607bc42c875a84e30dcc32c8695128e1a241388a228a170dcc34a880e893712c413f87810eba0c6405e87970b8e09fc3c086f919321e4a16fcc9713290a5e2c780651612276447b427f817a179a138c5130d3109966b48bc503362edc24d859e835f2d4c2e68bae817b082c05e81a18c6218d43cc80c794a21e3a05ec2710f0219ec37989b701ae1d740e38adf019e286416c8d1f035e0c8432f80c70f1e02f43cc86d51706071c16c853b03fa297c0d0829705bd031e13282710f0219ec379854f043a06bc10584ab0eb6031c329865f07a61e5424880e50a1627240fd866f0dfe1912138c6f30a9e19ec10e81af0ca6197c23a82e904ca19bc650827109e605b4264833f04fe2732379c7930de619ec10e820b0f3229443c788470eb712bc3c346f38f261ba41058631035e1b563498373101d19ee3be81af11c209940ae41af8f06)) (q (ReplayFast.packedGroup 6 0x2320a2c6270c560c8c2d7408d80f205dc0c2813f05de0bc41d48c37011a011c01781f103660ccc0a7832f0b620a042d082b5042e107427082250a4e0434548814507a60ae450f88608573287c6bf8848811b102404683330992189c310862b0bf60ae416783650b5e29043368cf709e10ea603c8185027e0ccc41d4365811a0ae429382ce829f053c0f182828657136c277800e86470a9c14442cf8f4e2d5215dc1e310090ae62fd858684fb153c13cc8090cc509be2e3866284d712dc3af426585ce342a12fc8350f3d06763d184b30f46129425c87ab0ebe0674382424b8776134438c424587de0fd41dc8c24843f10043714201830a005207ec8c709c61baa051ca91067e0cdc0b18b5e81130b341cc405185360544590404781fa011c3f382d900a21dec0518989039a08040448b0310ea209c15d420181fa091443441058526332207ec863011201443bd80470fce0b6405180d705f6172c4348b0304c60d3c4b140a38112212c05184df10d1028e02387e70b96212c04480510ef6221c04ac0d103410226028826e80db06dc0fe88f3020a2722028c06d109612ac0288089043d0146044886900a2028c43188c70129028e028808904c621a204ac06d1096011c3f38095002a037405189b70f69025604489b910d101460448869008e1f9c07e834f002a092c431826b01fa0224434806d1096011c3f3834f002a13bc05187b5057e06fc0818b0311e6037c067822109b607f4102820118ce089c352869f0b361cbc35985f5012a2754028424b808e1f9c05187b5037e01b442585c3174a092456f86de81fb011c3f380a314021ed2036c08910d2028c3da80470fce11d4036886301fa0a4c50c40fd81461ed40368863011221a41258b03008e1f9c0e382750966208c12f84a110a901b6044886908ea011c3f380fd00da0a4c276852d002a2b3c27484d7068a1ff413e825d0dae1b041ae838707060e1438f8959014e0a2207ec0a30f6a011c3f38a01011221a429680fd10460eec07387c50317227c2f340fd811211d4259832a8113011c3f380a30f6a172c04482651095022602387e701461ed42e58a1910c6280416c80fd1046039c04440fd81461ed402387e71632005425984e08147028c42a80fd10c6062c18e8279008e1f9c43485cb05b20be40d98a47094a208a051c0fd10c60ae4425818b063a09e402387e710d2172c05182d908d21afc17c86670366190408782330ffa215c07c89268573062c15c886881fb011c3f3818b10d2172c0518c07002a03f441183a90e5903f603280470fce062c4348c07002a172c1b281cd01f90ae602381090fcd0a5e1dd89031b9109e6051819283170a5c425818b10c6028c5818278852f028c26f4277869e11e2136c635052d062e05184e709be134c271818b18cd046615c82c104da0d7c33e81190645028e051827710c50a561ae871f04f7017c4ac40fd830a0c7402387e7121a1212051c0a301f909e602387e702ba1ff46d982cd17c21d4c00a40a388ea09e443480470fce09ec0518293869e006c00a40a384f221a4051829189da0052051c0a3008e1f9c13c8869059a114403282cd063a163c46a8211059d09ee02387e705b2225418e80470fce0b6416682f90366028c0328111151608f213cc65f14b60c7402387e70b9619a44e285c7111e1ff213bc4ab094212cc4258855104629741e4426b93de26e2122c0470fce172c6038365002a27140e682448343138400a411f8d3e1e6a036c9ef159d01ae15f81bf00d9011e13b877b04d610843da827700d6011c3fe80e3159629f2023c9cd023e21a4023806b1b7207ba023c06b03421dec00a804709c209aa023c2770ef609e408f886908421ed403585c7106a0afc49f80471bca1ff422389cd0a9a077c0f986af0e522c8c64d427988421ed403587c10bba1ef43fe862b05da038c39487490145047e08f827780d6068618c8c131a59047e3bd811f096e1a5a08fc77b00d627bc567826a814712cc411406b80d6218c051811e80d712ac431811f0342005413b886910ea1a5c3378ca109a601ac2d6427788421ed40e185cd06aa25aa0d0c1a110c5028e21080a2834310843da811f034206bc43441a1803612ac273411f83421dec08f826b8962212a08fc11f03421dec10cc4b709bd068618c88a4831b063400a411f90d2047c6028c031a4e306208fc27b00821ff2035c06b09da139c07ec4ab109501ae442866f0baa27bc43184210f6a16c42cd8409002a358c3fe834916b20afc0e185bb1562182c55c8277052a17d4035822701fa1cba074c77910a635ec3fd40bd85ee1e7c18b87d0806b0bdc0e38a1680430c7418c879c802b02f40108793002a1e0401a879901d21e5c2df81a10efa047c37e820712ce1e0a103c69505d237741b9827904aa144c4a38224834300542518780823f00543c080210f2602f437e8459063212dc3ae40e9806a1e6405e878d002a1e040108793040e128c37e877c806b00543c0803508b20c643ae811f0f2e12dc074411f804230ac3c9403580421e4c05e80150f02128c362877c802b00843c980bd0f1a00543be80351b6627e43c1879704d61b143cc40e9817a137c3c64035802a1df401087930ffe09d40d080bd0f1a00d43cc8a510f1e11a461587970a42135c5838cf3023e03a43c1420b87161f3201ac11f0f06) (ReplayFast.packedGroup 6 0x3be30f86290c8e1ee200dc7d5010a1da400d87a3063a10b407587eb13ce0d4c00a8185052a121200dc9f905b202143b4863b0212205c00d835d12e21f4c4ed89df0902206200dc0eb0fd60b6407782f906a6005400d882b190e13ac4d640ef838e20744f38353002a1bc4077882f0d7e1c8a075c2d9068e2d3c4da4085810a011c25b8b3309c200540ed84d1135a06444108103114604dc0c88821096e2ccc270801502062fec075813483b72ccc25b84dc8323086459941378a92279c5a081370cb61faa09bc353069a04d43f582e911e9021625c84b70d2a076c0428b3303220f5c09b84d109ba26b209bc6550bee1262042c4b703b6143c31981370d2a12c404284f90c4a193432a84910da21374424851b040f27143f841db8206076c09a84a9026e1fcc15384b709be271442941db854e12dc25481db09be214a0edc4a9026e1fcc320810311460a9c25b84e1002a0d34075895b1596213a09bc4b70d2a12a408183730cb2223415388a3026e04d413881db040d09c634a865906e6223431682ef05e22e4c39b420789be214c34a8893040e187c1378b3d04f909be12a89470ead081e34a852b055a1794138413791461a5417487590e6637741848be709a2138426e8a2b1bc6097409b88c283b7016c26884dd003103ae17a84a9097212c425b810301d6011c34a826f0c7219040ed837305d21ccc1b3888d040e187c45187ab071209f6638884e83b71fcc04287ea81d70bd4075863b095212e425b8a6906ba076c15e835d0f561e8c1b1846917261e7c39384d109ba10c436041db862e0f8c2988431059a0e3a075c103026a12e425b89e7034218ec2f7835503b62374075827d0f46092c3d7426f820604d425884b70d2a146c13784690c6606441eb808509f219543c8426f895212dc081826f0fe620d415a884f0b7e252429b855303660e8c4e142b5914607b42de824b150909be25b826f040d021634a808484a30efc2c1421f86320e4a08ec325064e094408e821e854f12c444042a38fb60a4c44340d381a603443ed426194a62622112c343162105fe56683350c6a0f520bbc17f1761053e0c98a1a828b137c3a1413d81b612bc4d640ad8e86023624e84d309c628aa039c0730246006c40882a280e70234502873907ce01ca046c0730642042444d873880e7138439e401b85e20bbc00d8073011a0ba439c84e102121cf2046c411081e04bc322407389560bbc00d82f1073618b423e873c805b24a43b5401b8036139c0164055863a0b2c1c7402d80e600b427082e9096618b45c982250fa900b60c2808d05de01cc313862102ee051434785e50bd2061401680550d2a1e2419b8125027a003c211814f07160c746ad80990bfa02b42e38669174a0d4401040ad815a1eca0a7c18502ee18840a2862705de01cc34785e5071e0a9c61787d8828b0614016805505d209840a7814484c30c74016805505d205160a28a5b09aa15420a2c02d00aa01cc16b814514b6085609786d8828b0d4408480fb85f206fc3d44055830a02341c9831d00e60ba402a87db00e30a0442440558956061404686270c4205dc3448047005a01cc09784310db100b61918185109201541998261027e00b4038810d013203ec055c49d10a501560a28185011a0ba43f280ab00e61e2402a8099042a0e3c15b883f17860ae210ac31d07161ecc15a82bf037e264a0a2c413081213c4177818500e605dc0a28047011a0e541c9831d042a02ac20486270c4218ac19587b3001602d41b282610b5e10ec2f082bd0de50ea614087da865706140bb8145008e02ac1958365830a02341c9831d072a05dc039800b016a0b52195c6270c5609845a285ae815702ac039818502ee104c204808d07260e5418e82a705aa02d4278800a81570bbc03985e5030a015404687d901560caa02ac4130812015403884f10a5e04541c580b6865717a42fc82a7000200841c740ab830a01cc0bb85a10646212417785e5015621840e68ab118a2208424e885307a63162055c5e905e20bbc313862b065607ac61b802f0f66158c08680ab014615ec62c432b8c5615942b583bf0062127408a8853063a31642cb857a864706140398177028a0a8e2188046828b189c31081450d12104c20484f10d2908963168b93044a20820bbc185011a0c8c02382e90036138410b8073003a188416b862b09ce135429381770a3e0cac072848b117a0d9404c82a7054616242188dab0f650d96023809b08621f943d98849061e06fc2b8832f819e23ca046c08d0e3d0cae26a84e5001e139c1748073030a189c315810d1982010c38f8099117a098415382b70b5e16c40238a1f05731f945d187b282ef059415c81768647006c0c282f10c42051428785130d2a040445e852b054e330404c42b9805a043200dc4ab030a085c03982e90c5a006c15c879d0fca1f6c5c989b30fa90ae6039801b030a085c15c862d10922e4c167c4b310410ae62598225050327e43d442258c5a0b5c5c986bf112e207210bc31d029f016408a41458f4e02361978c4e80e701e4046807306561754405408d80f205dc0468099075200bc0c2862d09c22e4c2758457107202da039c07902ee061409f808d01320ea4197802f00f201cc41c82250a5e02da039c4c900e613c2046c079030a04fc264808d00e6003a046c18500f204fc19981450baa))) (q (q (ReplayFast.packedGroup 6 0x5b60b6812e86f711841bd85fe86f311841bc86568d8b19bc65085d5042a315a2ffc121067508e61448285006601f20c5c7db0776039c268874503ba22dc0c542358a16064c02f85e1072e20fc1658239046a14342878ad30bfe318c357c48b0a291a5625987d48d271dac33e85c90b6e1af2344c2ed155d010634482eb05da1cac5e680410e81046e3f6811b0c96303a344c62d0d111a3e286883e8d1702c428a448389a2120a2b8c57105051a265c980848d0f0bc417787388d0b126427d848b0352162233fc5430932292c2ec84fb091615fc31883d485ab144c1cb84e105a9195e12a833885431ecc4108861054219fc34185910cad19fe2a187b3104216443d6885309521de2150c8610f6620843428853041e08440fd867f03f61de407682a08d0b21842a1820f0d0a07ec3ca80e505430c444e482e10fca0a843fd468588e229841cf468380ca0c7456a46578a86195a33fc0650cfe1f9418e8bb50d03282c4e4467f810e10843a0467197ea0bc4091833a8caf1eb410c416f82de2ed223dc2cb176a289c16742a9863a0aa4410847b0402195c358839308722ac4330c1a11091195e16c831d0c9f0d744ab447b8552208416c831d142e119c3fd82cd111e12cc32742a985b20c740328ad5022a080450b84670ff610e444741a590c20aa460582d9039a0b340d9882105f6195c424847b0ef2034442887fb18fe1964141825d0349196603a80790e3e1c443a082f1024608b223dc821043a37c418e80650b1e11ec56a465793f603743bc854b840237ca154c4af05520f6c424854b0cab02143bc454b90c20c7416c8887112a0be416681b310a21fec447854b10a61284327c193018e0e3a2a5c2cd063a11a43ef8093013232c418342a990920f6c43082d9110e225417c81b310a21fec2a587791352214c23487df0126026440282a908f9152e1ed808483a311a45c98533086e07ac31a88ff0a960742326c87b0a65191626e8c1a8c7b02c400546338da202c424284908c6302c424285168c4f02c424288a08c3f003c3688019002e0e842c44605966612bc3b446018932144a2fec7b310c224ac41045fb800229aa172c4d1001e006400b839f05c917de0008ae68beb00043d945f380be17822f1c18d073117861bb83750131176e24a848b18ad172e50188f28a671e9429984368b5f0c741008398825b00541468c2302590cb6323832d15ea19e22d5c485016222aa2c3c4fd01ca24c22c1c5b10b8e1a8c2b245718b4a0a322a8c2590846049419f454d9876011a29fc2a90bc505963d2843702ca14f626b851c892f125c299c1650a3914c62f485128a5717a4287452782461fd2290c54909f6145c2c480b107a913de031845500ea02da279c455016d0ace28b82b30a2904be09784f289eb04bc27b413f825e13d2040c12f010101f6097807c825704bc0954015827e0052272c4e50029135626a801482f305e400a407580ea005203cc079002906260c480148307060c00a407b80f60052275c4eb002913be2778014824b049400a413b82760052090c121002904e609c80148247048c00a437d8ce20df228ec6710a39147e33886008a3319c428f40478d1e011a28bc685008d145634480468a271a1c023450f8d16011a286c513008d142e34a804689f717dc02344f98a2e011a1bcc379008d0dee1bd804686ef0ddc023437586ea011a276c515008d139e28c804689c317f4023437386e6011a26dc683008d13663408046898f19fc02344a38d26011a24cc631008d125632b80468917195402344858c66011a230c659008d012e2db804a82330d2408c445f8692204a22cc5d10dfd11461668830816702cc27d444983ba1fa2035c34f00d510ee0ee87a0885f18ec33b414986d60522213c65d1115079e32d81e688470bbc42644218a861d2220ec5b1113909c62a2827082530ba409441eb8c6a27620e0c1eb0381021625c8084815b137c056441b89be19bc2ea80ac852f039c14b440184ba0cda0bdc17b00290fd6286804687df036406687ec877f109c2ec43b98a7e15ca1d5cbcb04190d9e0b2811283cf097457641d78832106c2ac40b18a1e011a039c2c706cd002618e80090ec2011c0588073188202a2058c8c9063a218465784bf15e622d441f872b02c627c2039c00901520d541a580150fee0f1c0eb81e700e500263f080b1001221841a9810906cb005427088448013232418e869700120e640cfc7f706860b32058c8c9063a055c0c2867110c21a5c00484c7016106163f08157030a296400a418582ae1f840c289430b8e1ac41b280eb018e1fda0abc31d008e067c34a8157030a289c1c6415788c2218400a815716821fda0abc19f0d2a055c1c6c4b31039055e00a819f0d2a1f8423088610956211403282d9063a289c3ef811102ae0e345da8c3105f236e412a8b930366176a1b3ccaf116a1caa1b2c31d01110cd627380148657139c00a832b0c9e19442718c568657137c422869701fa19bc65085ad0b420cd4023849906550cd634b80fd0cde32842d684d309be2114097821d057a28043f08d630fee2cb40fd86ff06571274427432789622112192c319064712dc3ba42b5814e042a156cc8b0e350a562a381df11f109f618c845e84e3174c44f41a9835216ba10cc4a110a5085626d801483b71edc4694191842a005209bc4d90029) (ReplayFast.packedGroup 6 0x9f408082d48b47142c29087b30012045c5ac85c305de0e340c988490bfa1274429887b143a02c4133438d80121ecc285838d0b462d6429581908b471f941b9855192f61fea290c1170a160024290875f071a2cf43ce4521801206bc08b440197ee1f4208bc50b0012045c3d982ef0326067c3f284010a4230a442483950d32143428785e909ba13440008b170a57126424584fb0a251486177819f0fca0dcc01a44018f66064c28581a1109210041ca86990a1a143c2f4800109f60642200c50b0bc210045538487895e2082200c0b10155045e0048117080200940cf8d210ec9067e28581930632067a200c1170012100408b80090a1616fc0d8852106e61b6418f8193090d148601a87d08803301c3ce41178012068420080250a16013c17a8521022e1b62290c0250a16013c17a83770d32178c08bc3190eca19042df811712b510060d0840109371ea4084879c88030684004818d0a1616fc2008487872a117615b86990c16143429544018b7e0dcc2008109057510063ed8bd5143104060c988670116126c382810085ab12642f082d485cb122c17243ad928e0e52012c50b06e60ba43788947072a0094189421f86e6087a1c6c31900810c6e3ee831b10f222d461c40478bd2011a1bdc37b06f202621b2c1b312910cc6442841a864f0fd428a428793020a1a192c91f05090c8e2ea8ae685cb137417242ef85fe1de215dc1170cd1061624c848b0a41055e23080be822f2eec33185b9075a18fc3208330805b17a43184009822e0024430802d0fc2055c5fd877482af00b43f081570012218408b8353030909ee2e388ce82af1ebc0048861005a1f8458c8117805a1f840048861022e055c24387748333063428583730725055e0ab811682cf0d7413d85e082af00b43f0800910c20d444fc81850f5d045e08b81670332002421c411782ce00b43f0800910c2045c07587f6822f045c0c4817901321a64100802d0e3e09541c88337024604e418f82bb0c061caa08bc00910c2059c01687e102ae045c3fb415782ce055c0048861103e0bbc38f837f026e13ac62b807504ba2d141444167805a1f8400488610646055c27585db06e61c4409b86c118ae1cac12e8079066e0ce4090862d0d32059c1414323938a1fda09dc18902f2026412a813b066d0bbe0ab8395026e13ac34c8c570242100211cc3d310f627cc278415782ae21120cfc39907260ddc34c419986ca055e0048861005a04243f040738a2a0e54012c50d0d31002601687e100121a5c0398157069e2c543ba82d90942213c44c87af063a12ac4228469004a0be20abc0090d2e12dc03980090d2e128c3ba81570f5e128442781990fee0c946198845079210ca0ccc00909461a5c3ba81570f5e1284427807309562114274819907920e320ccc2cd0bde0ebc1ae836b06d21ac4590818f176a16c412a823882af0024039802d0d2e128c3f081570fee0b6c1a28af115de285c17d8bf30332132c227817305861834339852282af0024251869709420af442784ab108a07441c640fd8b46168448240bf85de1542039c0090d2e197c255869a801300b43f085cb001203f40398b150eea05743fb84a10ea6213c422832708b901ce07e802d0fc20b64039877513f60a44422407380e6055c004802d0fc2172c0ae80bf0fed01ce01687e105b203f42e58073059a175429a85af18ae1dd426b89fb108903f600480fd0645055e0ab8775096e00220abc02d0b96055c07ec5cb02ba1fdc01687e1068a067a004c5cb005a1f84004877505b203f44fd84df108903f607e802d0fc20d3c19a46c586e6144a2e5c7af0d8a172c0168a010fc11b1601680730baa14d462b84d7108a19442e587e105b20bec06e86c48b9700b43f0845d052612c401687e108ba0d3c50182930f5e01cc2d883350b96033c06f85ab857e33f222ec0730baa14d462b84d70fde2112195c5e10a290c9e18e8103005a1f8416d847f08d2285c012c887036600940dd80cd0d3e344404986c7107e117407a419f805a1f840ae819f0b5d01ce5c28327108a01cc2748c56864f01cc62b84ef19961fdc192c02d0ea61f82039c6510cdd00b601680730f5d00b60168861064a0cac3ba84df064d0cae0168861064a0c643718c9f0fee0cac1a4833480e70c5c0394325864a12ac4224325864a22d418584b70eea244c608402d805a1dd42d586e3863223622d5c02d0eea0c6441a86e88083064c3bb8ad4805b1bac18b87af005a0d7425b80410c7610bc2f48431096229a4494884503421b8c3fb84d109ba287c62b85b103cd0106016835d06e61fdc17089b1109e12dc18780e50b560c9a016c02d096e0102189c4610a1e0ce428a831309311bc6174837880831bc4258804110891bc625b81a1064d00b638c86eb062e1ebc2e382bf17ee1fdc17486f11bca1cb419d802d08c11bc637583170f5e0afc2e3860b0bd22fdc3fb87190862118431886f08e5b182c2f48de50e5200b60a5802c8e5311842878513090a30ea38cc4b70a1612c4422843100820682371c3630dc5010632f84d109ba2d0462b804110561fda37fc5ef0d211bae37586e88df3048c00a46f3845a048404c46f18952213a375c83511b11ba664f87f68dcb062404c46e3869a0b8431d8b2d0cca1b7e0fe85b50b8a047236cc39107260b244a34657832a2e1a2ffc2d30bc1)) (q (ReplayFast.packedGroup 6 0x262088c00916b204421d6c5e102f20e4a1b2c391075a0e62088c365001604441f5c4b70c450f8e1488d2e875b06242f0438d862e32bc18282c707d50d9600481110016314425b876282b711841b986c50a2a0e4c1c8815b0e1506b660f82a282c706cc1e341118012170c088836500110446088800b0012058c2e18c510faa1f94441883516b223ac15b87d1004208040d641638012044400584a3110a170c62885930faa112c5ac89490f3a00840d9860f056e08fc12381fb00be26bc2f081630fb909fe6888cf3048d06b61b9838e8223044400485c306c90446088800918a22d643ce4111801214dc005854b0b8604440d684ab131a06cc4758849175a09fa18ac0e5062906b618e84a3110a19bc657842b058e22d420885ac82230024628854b022236e43f24163890a0c7400485370a2614542f484e70ae620fc0fd843e822300240058c510b86019429b84ab0fb60e040d9811107b2154c1d183f10fbe13a422d4111910a019418e848508d22e4c0b1843f035a1ce407c811082c7121444284a305a620fc2f0816287032634004436586ca0f1a198c201063a128c1c985ff0b5d058e273851482b3058c0ac810a862b07ec18a432385e2149a01cc07900710b9629a832285ab13a433784d706450656496866e82db32840b6866e830712ac005410189f6079a05ec4ab0df902d60ab80b50c5a0bc45c98726816b02d4653837a816b060c1bd400b817a002c28586570bc20402057c4e10c01002e05e800b110a142c26f810106ee178405a8195009e0e6416881ab0c6228d405788b518d10406285839305ca14a428740b58a16002c1b985e1032a02f41cc833509be02d40ca850b0c7a0b4400482370692142c1708501093a0f8a05ec00b02020c7417f88850a16137c05e837f054d091641f850d0a29055628582d50d1e045a05ec37306ba040418b800b110a142c0aa831d05fe08740048335017a0d2412281ab0c6109166648d7b0fb9055600581010a162214122837f06e6121418b84d302a90916442850b0835055627183ec8203002c442850b02020cc40aa850f035719bc65081aa82ab0cc4005850b110a04041bf815500120e0424c831f0b2a0f6426f8525009e09145ac84af0f450e06198800b0a162214080851309c606ac33743318016142c442810106fe106a0d5c5a10b590556080800b032605542858009071a14ac05641558016221428583950d32143428a848508350406005850b09be040417f83e1063d040600588850a160e041b9800906320cc4080815509a618c41338335046e0d241c682e109f62b9c44c8ab482ab17842858101154e0f54005859906620c6426f837306ba00241c68499035615fc2f48335075a08da080c3190016142c26f8373001202c419a810102a90e365ac8c5100410cc618c800b110a142c1c08373071a0cc4269848504ce0fb646382f2875b0b841d683e38f52146c0e38924875b0f54170830d0ea607ec3ce80010b090e3644280b1083505563d480350a35040624e87ab006a1f72016cca105e5002e00481010016142c016838d02aa0eb451f83e30fc90eb6285818d072505561c6802d0202002c28582cd0e2e045c44483970fca064c0aa438d805a040428581818cae17820aac40b0ef100b6005800902020c5c3f2802d02aa28fc004810100160c5c18e8779005a05543f2818108150dfe242868a82ab142c05b87e502aa20fc2868cc905aa229c3fd41558a16045a05bc2cd022d00b60058101063a1de418b87e500120dcc05b840b005902de6d987fa805b0dfc1c085e10016040418e8779005a115425c88208017002c080850b00120eb40aa80b7071a28ec0058101064f142c1938396871b02dc36c4155875a142c0aa88eb04f90c9e15b838c84fb0b3444441558a1605541d6831d03022cf409a418188c2142c137875706720604310832704f90eb62858117056e0b341c6c83f0a1a143c2f48690846f0bdc3e840b7843a0eb2005c50b02020dcc1bb85e1071a0fb40ca80090b7e002a016c075016e139411b828d050616942ef400b8016110c33186090c7200b21f6c657062e20fc0a7835d001216fc22e83ed0cc511763b18a630ec90fb6309864107d906c60ca81b0871b178428581010cae04041b98009043a0e341d6cd2101790e360048101062e136426d83f50bc206541bb883f06e60e342e68bf7167a1f421c6c0750a4a139405b82370ae20bca172cc4507250b5628584610a2a1884189427d8a1611841378339066e0bc409541b1863a352a080c1010362142c13e82d50a1e17a42fa852b0962120c42442d58a160b942f0427d816212a442941b1820206c413e80090a160eb42e68b3d0f3a2fdc3cf837305d20c4a13ec0090362040425885ba8363040413e800908ba16fc081850b05aa045c1c681b10f3d117600485bf0a160dcc3cf86410cca0d1c1a681a10962146a1d6c0b109521eaa1c6c50b072a251c378831f11110b56285845c84fb002413e85bf0a160aec28785e90c1629dc15b84e107590aee285850d0d3214a41ca427d820217841b9827d001216fc28582bb03620b54172c3fd01090b5605884a90fe50aee00485bf0a16068415d851a84fb002408182f5013a100c18f84b1034206643f84117831a0e52080c1170a420bbc1c6819300121ecc2858b590b4628fc3f2831905ca) (q (ReplayFast.packedGroup 6 0x1dfa0c1c3190f521eac1ee8c1082cf0b841b185a902ce2c92077c36311822424077858682cf1674126413b85b201b46e68714824b04dc29940b988d218d41e985330556239a017c6bd0e1d002e00584b7005d00ce242849509da1452017c033005e00242df80b90b7e300c0d989cd0cc619043b240b98632326202bca6b008e02a43af40479a9e0f1a017c00b096e00ba01cc36505a20eb434c402f806600bc005800900ae04943b1803916821f441b98b410fa2118460181c90b7e197c6f285b907e6198c30984ab0172126434a83db1052105c22384f50c12130c023412b89320dcc23080af08b62ed412940b9840a25c4188814d07f222fa01cc5bf0372300c0d981c90b7e37942dc8663180a0fcc32083a30fa20d5c0ab86ed0dde1a9435480b9074e1ce401c87d4824b071c6014011838e004202bc0330012015c0928c070ec50496019865f005e0024603879d059a049411b83730d622ed40be837904aa1a1c178833703c60c940954125968200ca05ac39706ba178402f823d062a044a02bc033005e002c004818300ae02d43b1875f059a0354201876481ab0dcc09d838e816b16fc0b38403040208c4092879f06e602d41c780d50f450496100812484631ea43f883730d61059e100879d0fb604963588a270bc213ac22b80750d19015e019802f0306002402b876f0ec61d7c16684030eca11841b981570b7e04ec275812505e2366439f81b300f200541998282824b0cec19c812504ba31ea09dc3730275015e019802f00120c7401082010f5213ac4048a630f3e0dcc0ab8057071604dc5d78ae70d82097439380790f15015e1b98395056e0b44305837b0bd2188422d4033801612dc017803300ae05ac3bc40a18bc20e4a04fc0a90f65015e00584b7005e002c02b8885094600bc65088c70016135c3618019001e005c23140578946221433784ab083900ce017800b001200cc050809f00ae12dc3f28779006a11841b98711038e09d42598821043211a40f58b930e81015e00584b7005e00cc05087b3059a002c3bc81670366015c0fb82ce80af00cc05087e5063a00bc166843f03f61d1c02b41f78b1e37c20b3c03301421f943d9831d013e0024017800b142e08dc1b984b30d6220845da816f06f2237c31688ba813f00cc050800b013e0d8205dc0cb1801027e01980a1005e1f94004809f001602ec167412d8932152427d858081c3297c66787d28177059c3d981c704ea08042758a1503f6086424c843707a6131c27685890a922c5a04fc009006602843f2802f02ce1ecc0e38201020611d404f88f303ee0d7452f87d303fa02ec0708231004e2f6c09641f78a562b620c7c35d06ee0dd43e98beb1489027e0e381030023027c00841678402059a050c02f0016128c44280a1096e1b0a050c02f0946231c26b888509d22ad433785b1091a002c004818f05aa071c01a88f312920dcc06c80cd09320282019c00b02da002c0198d2e835f130c15940338066002c3358009035e00bc25188850016071c0fb8499006a23cc1b980d9019a02860578bb5014107de00481c7094600d419e8948835f00bc0c7800b035712ac3d4418f863a128c0448701031e1782019c00b006605b20b3c31d02ce1ac2085c2cd0b5d00ce25180330932060c085821509de14ac06d410b805e13bc10a888509460dcc1f640a18a2614541ca85e909fa0adc34c80a1177205043504033894600cc442810a825b00bc1b983770bc21a6403a812c8217002c004800101c609d42f48b9f06e61b14394880c806700bc0058033094622140854111842a036a085c8c71942085425b8c7a80672214251802f06620652017c009022206bc0888009021600bc005803302db12ac4244033894600ca017c111001200bc085c4750b7500be0058d2f02220874017840a8067002c442816c805f0c641008305193e0c2c17581f7005e00cc0858015099225fa088c00b035609ac2058009035604443d985cd0632327c185879f03660d2c4b540ed81ca03b43d28852859733cc6888093022a20fc1838bb482df163c5138bb5059605ba0d5c40b001606ac1f5438d862e22d466a89ce8357002420585c3062e0f1c16381b3035625ac1a588368357102c1e3811118263352088c40b0222126400584a3110a19bc21581ab0b5a144c22d851706ba0ddc520838d0f3e11641708a5688170024005840b095616ea205c41b0816002422188eb0fc9110e2058111001604d43ce802109660d9c3ea441b8816002420d87e5035e102c20d84430fc9085e10082168887110c09a445d86e6118424c86c5015e17a434882b7072a11560bc86e488871e741008021042f20d43e8846106e601541c782d30de6085c343441b8816002c25182910956146a205c41b081600240058455167a0d840e681030885116e23086c488ab11542058009039a04440058b3d0b861de416c8a4f0026155413980cb0a76092400383e90dba08344e444558402102c004800b19922cf445387b30ff60c741b9847b071d102e205841b869e3324004440b883600240e685c30aaa185c6648db30526262420587648837044444284a30012073424c800b02060804198841b0887170c16c88f30b76347c06785aa8837170c6d9879f06e6094c362440b82222214251849903561b121b3c8850946126403287df0bc202bc28a8bb506ce) (ReplayFast.packedGroup 6 0x61a076c041066a002c02080890012027c0e38adf000e1fec32382db15de347c17e80cf08ee2a94484836315b60cb204fc0bd00820cd4003816b0fc9027603d81e28113002c0898041000e02243d9869703290226020818d000e027405e80ed063a1ac416c808906ba0c3c0728abd090d02760a58041066a001c04f404180160024009804101de047c3ed809d038e212401a812901a603640668a19125204c40a285590aaa06e430886a50d3e053c0eb83a7020e183a0a7c6150c22002c0048c010a7202e426085070995051634b833c8253002407780410026047c4db87da823f002c0208013009e1a5c491884881df010400980ef1092002408f8c070fb5047e0058041002603bc424863b000e1ea4004831712b60d3436787f081df001c00980410f520b3434b851b029e307c44388f3068a06cc3f887cd028901060a580bd0296001c077816b06321a5c02040ef8296047c00581290fca0af425787d5093a1a5c003800b0fba361426980ef161e332c3e84129801230a408fc14b000e03b400380dd0326002444388f3068a06cc17b80f10f661a5c26982e5199503c618e82cd0d620d7438f8ab314bd03b60c9879d0fca0c7404440a9859a07da04ac00b00121fb434f822315ba0b0c38740138342052c00940298632304c0ed830a8027001c05484df07b6002c0098009012a064c081847501da071c01482bd11e603640668131142a07f435686a50d3e1c0c07883b10b8210642aa860f0c22041e161811f0e1e0f3433c40f18012002c0e38bed0aae206c3088615098213f4282843710a503a63e8834d128502a60048007012a03a405480ed81e2137c0b540e9812a004c10e8599001600240c981c7013a137c41082bd11e6286406c80cd026228540fd81fd0d5a1a9438480e90746235c5e3858519ee0f52074c00b057a00240e38bed0aae206c30886150982141c35087bf018f11341e840c18d82079c1ae81cc8177196c21140958296025205cc2c30181025604a80f105de0834009800b000e07b426f8689057a03b448487fb0252191405c88b509a211f426e83b50d8215241c1871f06e223d428c83fc81731a2464087410606096438884230fae0cfc1c184cf07f902560a5800900260bbc04a89b68027002c00984df0f6618ec13c401381721a0c0048013015316fc50f800a8027001c05480f10026002c26f87fb06c630cc32389df01d1004e1778009001602e41ed8475000e137c01d87e505b2004c06385370bde269c53c8873091e0f2c104810706d62c842d885c102e206cc46f80bb11e505c626f803b059a0a1412c826f18fe01dc3a0805d077a14bc1f8410797ae0ebc42940c78016002405c84df00761f9400382cd0b1e03b43e9836b06d206844e481fb05b2004c06888f3036606f41208183008605c408340b9849200240d080b9018e16fc0c980070016250c1a9834d0d6229bc3e840c7818e03c2044c6970111031e0048193000e0b340d283450d62053c06382f68493052c106c08505dd078e60d8658834b002c26f81a480a3002400585bf0c76001c29b85ef187a014457041cd8bd210ba0e1ca07033b125c2484195918e065432884ef15cd0446277811082c7026412a83368297002c089cc2b0011035e1ed84af033a1ea205cc3170c921c143168298800f002c00485c3143e001a011c63b14d20d741c782b70dfd001e0048023000e070c55880d6800f008c1ed8007001600242e180b902261ecc18b82df109200ec3fd8363086603a2089c0230226052c25784df0f51052e34b8007004600242e1831705be052a05cc02307b6001c00485c30632044c0c980b90f66058c244884882c7058c4ca40b98226001c05c80070046137c2578d1c830719f4265869f0db6083465e41138966008a05cc2310015008e08980b90045044e05c80070016044c3d9882100761fec32382e106c6060c17789b114d210344294183862e064c51341138172001c34b81130297137c02741138172001c0058113046202f2089c0b9000e02f4082c3170d2e195c657819318260b1c3b68abd0e4502f625882ee817302f400380b9071a1eca05cc0b904d602e400384a1195e0c5c2558105116a0b1c39b4105862e325c1c08317001600242e18635011e052c2aa82730a76327c08287eb02ca1fc2082cb2d15de0eaa05cc0070942304c05c84ab030502e60038c130206128465782c70e461cdc13683810366078c4af4007800e02e43f284b3095e137c3ed40d795920e2205cc4b30012073455882d91992119c06b40078172001c011c2bf0012070c2e186fd0962114c113855903ae008a003c0070fca02e409a879d0d2e1f5401080650326044c653876c800f02e400485c3039a001c15f838904c2114c0eb89cb0e9a008e5f180231ac1001e05c8009039a0b6417c8467000e035e1498660800f00240e685c30aaa14ec479874d004e092416c8c5101ae033c24e80070d4e1b74365820d01e902e605c80bd817a002205cc00901721f5441084ab020902e600584a1001212ac12980b90fca1f7416281648173002c25080090b8607344a48cc906860a4c3d988530ff60aa405c4253909204143ed42318632327c118424d888a107a0f1c00b06c6078a118c69703260c6425f8399086a0a941be41e395a2002a07ec90501fa1eb4158851e82cf0d240b341c98c8e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f9400341cf9756001a0e6cb79000d071e56b80068387002435d41bd80121c4a0dcc953000d06964c88006832b174c00341878ba2001a0c1c569000d05c62ad800682df1574003416b83b2001a0b2c1f3000d05560ef8006829f15dc003414b8bae001a0a2c3c1000d04ce2b080068263157c003412b8786001a094c563000d04962b28006824715ac003411d8ada001a08ac547000d041e2a2800681ff07a400340f5876e001a02bc3bb000d00de2c88006806b00d401b80570ef1025600385430ad61a144fe4057800e03d43f240419596001a01bc041006a025401b8007063200a4608830b03e6171c5fb8bcc806f001c24c8543006e171c5fb80570ec900de003854301d21d945a08036812b010401a810715fe025207ac47501fd021e00385430b1a254c0f48087195e133204ac0f509421dc4005875f012a26cc3b44107800e2d2c00381ef0fc6041c3e08764820f10cc45140e98f82001a020c0350ec6010407481070a16171c5fb812b0fa1041e00384990a86041c3ce85c7057e220c3ea87e30b161a440d985e904ad041e6dc831d042d03a602080e901eb33ac0d040e999d6001c25087dd08d21afc31a813709d62ad45a387d10d0e24ba04fc0070c6a0c741008093021e2ec441f80f904221102020c0070082027c07481930a1603bc0d080f50c5a1afc3438b410fa103d600384990a86134445b889f007e07742e787390c5e13742458016807f001c2a1856b149627f4342803f030903be003858d0d460b3418e82470be60e5a074c09f0d29030624a848b1569027e00384991086174c45b8495028d0106003863b013e1e7406789290342030402082d70c5a1afc34387d101d20d341b186df1659030600381dd03e21ce426884dd116e005c5a080c10fa1010604f81a109a2001c3ce89290c76150c45b856b149627f42cd80ed0fa203a4170834d06c62cb42e2804081db001c2a1889f0892079c6b985cf0af218ba067c0070a8612843ee84690d7e02a462487d10d0e23d46b9847c8153001c2a188430b1603f204fc0070a8616344a986a3059a20b418e87cb048e0844107805f176a02641cd80f7021d0146003854300a10256003858b052a219202bc00705d21184184867b0c5d00de00381a703de16f43de80570c8200dc1cd87510cc5015e00387c10b7a069c465827109d6015a028c569078219fa01ac5a7000e2b2c0424029969a001a009c79d0fa200461b9815480172dc400340098a9e001e04f8029019e040c009800b0012014400384a1006a025400887a914f217bc16282cd063a07ec10483fb176610fc2d985c103660fbc4794095813e00a4067803505b2002c00984a1108200240288007020e02a40e38891125226dc56f80d9019a04cc094881707a603b42918447089e073c0fe86a1012a0dac69840ed8026002c27e84ff0a06124c0768a88815300a404f80130942210406787a9023e001c03280a907a6163c46d4035813e001c09187da8053014401480f5002600240e38bfd000e00d410e82f5019e040c2508011025231fc08a84d709d2108c077886f1456175446381e704ba17e40518bb51502043c0fc820a81df135c003846901de11f4679853f1359045600984a110a62084077c2f501dd03d6009800b0012128407a84b3058903d600984a1019e00a417a80f50f5603bc089c4b30f45041e00582d900a2001c4e840f5819e004c07a831d094205bc43740f5863a0bd423480ef0595011e12c81d5050900a606780470052002c58f80088053001c014801309421f7434a80ef8026002c028800903a2103411b4047800e033c009800b00120084023879d09420b3418d846901de0b141ed859304fd03be23483c90595033e0098d2f019e004c005800901ea03bc250877109661da40b28011058903d6005805101de29643bc40cf81ea041c07780ce820f03bc311876281eb004c0a58360811312d43f54057826e15f2028c0ef013e014402b82910edd015e07a800900a2004c0058007013e0804148812509421f6c00887a914f20c743588c33058a07ec3f883db0e3e164c03a843d0d19014608380f50226001c00982010112015c250811500a20b643d9831d0c9e1ac208ac2010f3a00843ee84691a220452044c0f50226001c004808902d600443f2408981ea00240098007023a12840718ac10796226c003801300161f743e88469038612cc30d8bc70faa0ef4044411d977a0022089c09f00161dbc15e811281eb03d4148811c825312cc0094125813e1dbc003812390be17744cd411d813e004c07a84a110821dbc08e811f8966205a08ec6350402001c04f801300160f4c0f5840d0fe2194c05f873d0222070c03c85d504ba18b400a8ccb0c860ce2089c09f0026001c00587a90872042a083c14b0ef103d607a80130016027c0a5884910a60494167407b80f621aa07ac4a10025037e36480df0d4903be25b8012811302fc39c8687024608b403a808881db07f400980090d421a9440d8df681bf07f417180f4819f004c00580090ec6128458f808f0c6a1dc204fc4ab002500b610a802c8113062400a404183fa0472009c0890026010404f800b143e212204fc089002601046cd88488083010419a4089829601040048089013e071c56f80ed064200240e38007001626dc50c892905b2033c06f835b0dda1bbc35286e10a76) (ReplayFast.packedGroup 6 0xa5c137809f07aa15fc05380f8812300fc033849906e600d4048809513f2044a04ac461093209bc16f825704a6068c1e98315028e18b409940919b7209e401c831d052e09bc100809f071e0f5412c857f045203e201fc06704de02540808091018a142c268817f064200fc08781dd0262179a0bfc14f032a2c5a0b7c19300e5040604a8067018a0b3a04ac03500ce0252061c46b084e0bdc0ef840e812309bc13c834b0121025624c80390186031404a850b032606840398b1906a61e7c32086650b62134450b81b3007d01ce285846106e601ca04ac0c5012a0d1c1a98c0909d60314137815702de0c8408085cf026e076c23e416f832a04dc25989ac812b05bc0628bc5012a0b6460582fb038a06dc5db819b058e19046044095818a09bc23083730e22025463583d5064205c66bb88f4812b030c24c826f08c20dcc3888c6b064202542e781b3175218ba04ac49904de0c8404a8427081d05be06180c5022505a609b8ae6828b09bc2c28b510afd031612b8253021e11ac18a40c3893200e4137831d04f206e41a582cd0116091c11f846b092a017c108820f0c5e178404c8bb5081e031406184f902d104ce23084fb0a9a0d02095c1f505cd03fe2f48ba4807304cc01c40ed81a20a4206ac26f04ae094c06a8307052a03fc2e781a305c60bb410640d585be032e26b81c68113128c1314051867a0c8406a834c807305140448779006a0b64076812b104200e450487b300a206cc17c8343069e00443fd403981121de428582f5019606cc1a588f3063e034401c40cb81121de428582f50342032c4d5831f0ff60dcc36c412b81120b641ed82530256002467d81a0828b019c099c0ed09bd03561b285dd0735022632f80350112029c06a408981aa06cc044803500ce0d2c099413b8a1600e2099c2f5063e0b642858735007104ae12b84d1021d035606a8089006a019c17a8051063e09ec1a8819901ef302c0df825e80a3142c129827900a1035601a808903420d4c065888701a22c643af40cb84de09e4048c4d10115022601a82d900ce126417a80cb036626ec17c89ff06960d4c18f80f7026e043c0b784eb0122022400b409183e207741a581b3039e1cfc393872301220352087c1f103ba0d2c24c826f03460e7410b812903b6122c27d81a9025903de1a5826f05be095c0a78195034604dc36840ed90da0d8451840cb84a628c2044c10101121d92054c12308fa20040ca89f6814f06cc4dd4067806a032c03380a9014e03b40d982d903420d3c17c40ed81da09e43d98a01069e0682076c4d104a6064c16c826f058a060c09581db0b4206841a788990f660c74119817f021e08fc3a080f7107d029e01a80a9032609bc0d080ed036607740f88a170e82173c3fd82f1100e137423e84d118fe23d434c801702661b0412e871f01460a24053810c81db00d405481a104de134452a87fb01da2c5c0ed823481db09bc045819504e2048c05d8741032a0bc407640a98942214c05482ce81f309e41378273030616840a285d880cf00d40338a590341019e01a82d9019603e40d9896503662ff410084a105b207740f884eb026e0be41a3806714561fcc191873680cf07c40ee85cf069618d4054819d08fa0e74099806681f300d421680f8803712cc00d40f9806a094c52c84a104de13ac09b808b01d621bc2348635033a11f42bd86d102e2079c604408b8306082c0ed40678c6a03e45098137021a14740458066819700d4065813b0ef218dc3bc84b7034104ee065842d0069032e01a82dd0ef20c040d9834b11e61ecc0658ab702750c063bc825301090bde32e82f685bb00d418481b306f20d4c5ff85c50b6a0be41808bc505ba0fba1bcc03506120d2c1bc837c861300d452c803506f20c241bec1a105ea0c7c21c80eb0966216a184c3250b622ffc1848279041604dc0ed4379968a0b7a11ac14f0245001e11a800686eb160c00342a193ae001a0c5c18b000d002600482a084e309c4003425184a2001a14ac295000d0dc62248006834f069c00343658b7a001a14bc297000d0996132800686c3373c003435b8d6e001a125c24b000d0d5e36a8006869b1f0c003406780ce001a0f8c1f1000d0d2e351800683cb0794003401f8012007a073c0e7000d0cfe36b8006867b14b400341ef83de001a199c7cf000d098e1318006865b159c00343258dce001a190c89f000d08ee11d8006863710ec00341dd83ba001a0a3c147000d0c5e3a88006862b31c4003430f8e4a001a184c82d000d0c1e2108006860722dc00342fd88a2001a17bcb9b000d0b9e45680068397072c00342e59152001a171c6b5000d0b7e421800685b700241d942d593de001a168c2e7000d0b2e4718006851f0a3c00342c780121502162ca4b000d065e0cb80068567002451c42ab8f8e001a154ca61000d0a9661f800685332974003427f8f0a001a13cc58d000d09d6458800684e7263c003426f8a86001a136c7f9000d09ae594800684c32164003425992de001a12bc58b000d094e3f1800684932194003424196b6001a11bc7b1000d08b650780068383070400342178d3a001a106cb69000d082e401800683f32e3c00341f79a06001a0f9cbe7000d07b6677800683d72a5400341e996e6001a0f1c7c5000d077e35f800683b727f400341d9929a001a0ebcc79000d0756419800683a3)) (q (ReplayFast.packedGroup 6 0x44051821d0066032c00982d90252212417782250ff504a6008815a80271f9441a801281970034008850b007e05ec166834b0eae01042f0814f032a01d414184d50e950326051827900660034137818d025204fc18e80cb02d605c43fd83630686302c0d980c912b201640eb4171885a05ae18e8279006609bc166834b02c723140f540cb8fca1f4441a80cb09aa0c0a0adc825040d055601987db028f12c43b14129801a06340518033025204fc18e8147085a21240a581770155052e1b78054828f021c094413f801a028c0948033026a10b4302884882670d7438f87d30cee026c14e83e8825300cc020814f032a135418180d502fd028e0068129007e05ec1ed80a3002202dc2e3840105b220940198206816f142c16680b709ee1782098c18d1be504be019826f0fe21dbc1b18bd7108218d41e9890e825710343ee4129801a0f6c094821d08620022094c21d00660c940a781950012135418180d58212036a047c25704de0924482803502aa13ec1df8182805b09bc12b8249120a08dc05f821317e900360068499006609bc01680d505a20224251800b009e19bc16a8ca10b6204a40978473098a0d5c2078101095a023a094c12b042a2b9c1fb89ac81ff1de4061c3191826321418581650e8100b600680d5011200cc24c80c305b204a409684a301120b4416a8ca10cde00b410a85b108b603fc573412d869e0b6425580fa825709fc12b82d5042a1b4400c8144825300cc09484ab023d04a6044803304de0aa4094834f0256307c17d412b863a0d9a094c4a305a209e4135803f09320b54016821506e6116c0ad86710da2006412c839b045608b2087c2d119420b5410a8ab481eb03d408e40d5895600cc08f803304ae128411c884081470874004403f8932138401f400d801a0354005802901460c6460980cf057e040464284a10e6e32142088405081e18d41208c9f0e46232c4ea8b2d0bd207ec30f41018632059418540f980a200d2014c33d05a219bc01981ef051e0b941c5802881ab003425580330fb60d6406a8051023d035601982d906b2035401a811e81ab0ccc139829312a1033e60981f706150036019816d168a00cc006816c80730e6c091400d8c7600e433185c70066065c0f7828f051a0a2c07485dd059209a4006840909e100e601c8033086205b201cc039006603e406a80ce81fb07240de859e819700cc13c834b059a0c7419680cb047e10a4204828681ab00cc06a801b02d903e62d88a1f02fd03de07587f0808300cc1a582cd00820cb206ac325006900e601c8033010e10b40b64039806600e4067c32906b2042410c40cb83ca032a01cc0a3082600cc01c80cf141a04fc264801b013a0052067c033018605b4075803309561fc2065c03304f20b3418e832d054a0f12061c0330cd5029e01985110fb5028e0198d2e810f1f942e38086812304241034087943e1f92033c18902f21c7c0b1405184de095c07e400d806609bc0918413080e10a41e2828d051600341648268808310a4146403984de095c4828237056209bc12b851f120900d631a826f04ae0f4c0d18260806700d426f803500ce128c24c80390066021c028804118220c6417583d5061609940a24051807200d40288067093200cc043809909460b44048409989460b4423a8a051996116c37d84d71942071c04a8ae6810f00d4251849900a20b4401c826f010e0a5c13c81b902ba0cc41ea826b0b0a02042bf845705621a3427d85e101320bcc27c8514806700d403384a309320b4401c8aff00660246048814b030e028a048c03505a219ba019c0670066014423a803501220a4c13782d111ea0b5c25184990186116c37d8ca111322b9a019c03908d2077c01a8aff0946126402882d1052e09e40ae833104d6115c040868d0bc200cc29582f2812300e401a8aff00ce126406a869480cf00d426f803500a200e423a809100ce0abc57f80950651019e3268091006a019c02882d1007211d4137846911ea0b5c57f80a105262264624879e814331243e8409180ce00d4028803908ea0a5c04882930142052c0c388710072021c16886350147135c17940a18122374413940918072021c19480cb0c6a00e413c826f04e609b40948c371426024c29e4067806a137c0338091055e00e423a8a050652014404ac2931401024601a803902ba19b4137827903720b4401c826d0252135c1cd81db0fbe0bc4156406784de18d423480c303be019a028c03500a2022419e829109be0b7c0488095068a302204ac2d918160bec4288c08812313a426b833d05a2137c131808904de0c8401c83710b9e019c04884a10e6d024640386c1002e1a6438f8383070e097414480a30569019e137863511660672028c26f00a2022406784de807f084413a403580ce024404a8035007e028405385510f6503160c282570259029e1a880f6814300e404fc1930a160c7432b80a0812b00d417a8091007e019c04a826f0932030c28583730a56076c26e812a812b118424c826f04f206e404a80f909f605ac2e7862f11fe0bc40ed84050bb204a204ac26f0afe00e414b81b9159a05c41ea4091807e019c0488035013e1fec4bd8094813f00d4230809f0f6624740fd82cf09320b7c12b812d028d027e10e809589660022048c03f00ce1264048803506a20b6404a889904bd02566dc82790072) (ReplayFast.packedGroup 6 0x18ec61e85ef0dfe2cbc304836906d60b04212404180061e740c680b7059a0d2c61e85ef06ba0da41b1836b0fa22c842d881c1034a011c03b87388063000c00c803106320c2c18280cf02ca038c5e6403f8ade1eca018c0190956000c01888490fca0a643d9856f007900c601f8031043a0ea402089f9003d0106100805706c211f44008bc7026e18b423684eb082a0784646810d00c21bca018c2010b8e0104018829703a204a2018c0030b8e010401b831d00ca052c10d82b7107e050401840418b8e1d9c3ce403f8006079401e87a90fb628cc580800101c60af414f814d0fe2055c37a809b1bee0dec2d8862b05e203ca01ec05701ce0c544008bc709d604dc316846d082a0cfc054403586ca18ac08a887f074100ce0a686f4806300f40014019803234ba015cb130c1900a61a58037029e03d200fc0030f3a038c3e8401986c221b200bcaef15e21a4a007c0270fb50036285849507ea2a9c1954003801a000c00f80330d2e002c01484d309c60b543688019001e12640a282570279003e269869709c60b540078017003208c4541401f801a000c00f8035066a0224018827701120cd41a782d9005600cc07d403189c61f441708b0309320b44018835d061a07ec0628040806b2c0c168837305aa0dfc056402b866a022424c82d1006609bc13c803f04d6251c015803106ee178441f803503f2061c020c4d305e500d6154808100c613ca018cb0309320b4428a852b07ea0bca015cb0305a20dcc1228394803f00340018005006600c402283350086010401a834908f21e743ea802b003d010634b82d1199632840204045800a03e401980430d2e0b5404640438fb602543d44031801a000c019826f04f209ac0188193063a289c0fc80330083061c269813c806b09dc3e84031801a000c17f803100662cca018c2ff000a00cc19a80d3012e00243e88cdf0255002634b8ccb09a6071a002c69704c5000e001800501fe00cc58d40058006003400480050a16064c0cf821f0027171c18c8c13190a0c2c5fb8165119500160068003001200140188db90066142c02786050bba004a018c0330a16013c30280330a16013c018808f146900c612b826f0026135418d4013832e053c12b826f03de060c1058307093205141cd86d1092a11ca004c003001a00240618012803f0d8c0b3845f074a17241264013806602f2004c0050006004c0048257086200cc00e8604801310c4004401d83de0f1a009c0330f520b2c3b7801304ae2cca009c03305961dbc1378009057e1a442f482a7120a0212004c26f03de2d1409240058016000e0068003000a002400e80310f6623bc0188033109211e424c83450a161fec00984e108b500760048005000600cc006801d1092037404b8033109200fc24c875300261fea00ec00d04f600cc01f89470a1603bc00e4009800a000c019800d001200c4424848700620b643d98cfb006200cc424803500a2007a01ac035003f127400f4031806600b64c5802796321ea2004c02700662124243821d07b60022013c0050006009c21682cd069609e4019826f003a0c740b14027800a000c67581e50066007660f8a48800b000c00687e5000a142c24c8b410fa211841b98db9015e004e4a38072800b00cc3ed87e5000a144401987db143e16c401a81d2800b000c3f28ceb00661f6c0028a1f0b620102002c1e5028d000e00e8003002600cc006850b000a009c3d981bf057e08840fd80c50321009e1f38280800b00342858033000a135427280d50321001613784fb09160654002401d8006004c3f2800d0a1600742e38bf708ba1f4200ec00d0a1609bc26a84e50606030455a84fb000b06a40624003805a004c019800d013a000c03883e70f660b640df89890f6606fc19787791042063415f891d05721efc02183cd06d6050c0a48a4502a5000e016809d000604242434003813a00340c6802d002600cc42487a9102e18ec07b80cb00da129408189290c760b64019826f108218d40538003003a0dac0138031000a037a018c7070c7606f4352861908ca028c16d870d009a031a013c6b90da6132c0ba804d089a0b0c05c80a50b8a01ba00ec10301c227943e988f3017603940d9810d0062048a001c63512520b6400e80030092071411388f3008a009c05d89e506d61c3c54b86ab03860f9439086190c0e19d425e85088177189423880bf073d029e31d83ff0b6a17b411180b9166e0dac09340a38b8a287a036c7a9031a0c7c3b78dcd00da04cc064409d814e00b60098033005a027421688490f6624740fd82370155027601987db0026127407c87dc805b004c006802d014602ec04e87fb081a24244608481003d02760c6809d03220aac37c833e817702ec07c803301ee03ac47640bb821200cc13780cb09aa139406d81e7017617a4217835d0d8203ce128873c8197053c0ca84d501b5028e08180330fb61f943ce863b01461f441b18b2d081a07f448488c104461f7459780f307be141407e40a38066028c3ed402d801a004c019831f02aa00b405ec0bd109100b6016810904ae04ba016c033005a04240c6876f10822f5c1ae80c9871e1a6409084d509ca1b3419b40a3893a00b43ee4013801a032401f817b0932028c10e850b01960c74085801305b205dc1ea825903f60c34188835d01ca08bc1c8412990fa1fc2065c00d0192))) (q (q (ReplayFast.packedGroup 6 0x1e8a008cae704e20c8c393400d801a21243ed842d0006212452c863b01ee0b340088a6908722892006c00d0036006421c810b04020c742d78393107e0b4c0ac815f00b20054275807e8037002452c82ce80330024518401186961154033813910090036004801b0fc9002600683db0032004400286970326138c00484d30632040425f810518260b541cc8c85073e08c431980b30bc10026008802d001a0cd40028009069e008401ac27700530b6407d40218032004434140098006003400880050032064c00487d105c2008410282bf1499008600880190326008200bc00900521f42008c01900220d6c25582ca802300640068011002e022400e8037025a009625182d1003e00d41b984c9101a009201bc00d002e0074251815d0cd612ac032831d006e1fc450b81b31be2090c41f81fb02fa1a02012c003082606ba00ec0030112128c1688331021e0b5465082150ade2b9a00bc01d006e005c012866b09560d3c1ac82d905f2024c0d9883f1be1005e00e8003063a019401b8201001a24e410d82d3056e00942f782d107f6182c30685b1089e19bc0e08385002e12ac16887f10222016c38d8410804b079400ec4ab0039004600c8011004900d60e38ccb003d0096001800d0112015c14884d705320b445e3809909d2007c179834f1ba207a2008c003001a006414882990bde003c1fd8025012e000c2f78361055e00440ff806b0b360fba012c0e700ae003419e81e304a2179a00cc00d00320bfc34b802d07c2003400c82ff005a0cd40698025000900b626f800c804b12c4151401d80060af43d44011800613a426b85f6801f0074001400d801e0094061802d004a003c01a80110fca00ec424800d015500ee00182d905321ecc67d80e709a2092c0bf8321008d00b60018025001e17bc02285f4804b003c3bc8b1b03e6003c3bc8b1b0006003c01287790fca00d400884d100860f6426e8049162e1ecc4d5883d0ff6092c13883730d821d02012c00f0ef22c6c001800f0ef200d4008805709a217bc2fa87e501a200dc04b817f06960472007c025001e00b401a803f033d00b6012800f00060c6415e80ce801f0094016803b000600d4285819300220114007898b1b721e7400f800102de0dcc2f4880d072a143c0b08698808b00d4341400d806a142c0c9801101621214133800d143900ee008803508ea142c0c9803b007e2c640c5403f9b72004201dc0030532015c3ce83531492066c5db8bc507de20045e3818f041214c41dc402d804a004401d8ceb03ca000c016801c807711d401a801119d629640c54025807e011401d80350a16013c00880351b722d040128b0a8077011401f8011000617bc675803b168212c42fd823b0ec900ee00185ef000200a43d4803b0fe1011601a804d007e0044022850b13162d043b187d1093e0dcc230837f0fb9013600889e706a604d2022c76f0fb6034c524403f83e600d42688057002200fc02284dd009a27e45fe81b311ae2f1c054404d956a03045a08db90fa209c41b9868704ba0ce2022c045007f000c1b083d9006a134400884dd007e0d4c02489dd0ebd01260e581ed00ba011e2e7831480871374268850b0c4e02c424283fd0da21784357403f956a1e7408381d9006e0dd46db8194806b00d401f8218806b004400c8035008e199c32089e9113500d6008803f006a01245a0805701ce010c1a983288087000c10280010cd2279c49d85b112e20c44091829f029a06cc39d86f4806b00fc00c8011008606ac008803500310126194898b06b1010e00183d902060f6c23a805701ce0acc1a982d90cd216c44a88122807f00fc1b0816c807f00641b08011007e0c6406783db008e279c23f8042808f0c641aa8c13190a217c231403f802200fc23f83db0356011402183530cd5010e5a0866712761844001820512e20c442ba829b029a0f3c1b686f70e1100fe00880359b720792018c2e908c20dcc19c833b0bca1ca200ec2bd0f3900460088031003a030c009c319193e004a018c0350fca010c018803f000500c601881310021010e0018031002207943d980470bea17a4001850b0085011e001801103ca00f615e87b2806b00c40088035007a27e40248047006a142c10e801f06e611841bf81d2809300d400182bf0dfd011e01a821d03420ea201ec0030062004401a821d000217a402280470212142c00f83730079011e00180450a1600042f4818b008728cc1ae803d8576143a01ac035031a27ac010c021144e1e7201ac1e5007a126a008c0310022068458e80030086068401a85c7057e20d430585e90bde142c02784b10eca116c2428754806b010c01a836503de011401284e509aa000c00080e30bd215f40ca848b0246094412d839a808b0af4001404380161ecc02281a107b6171c005875f0f522fdc3cf82e90086142c1b983130162127c3d540438006171c021404583de0d940058035139a1e7c32086630b620c5c12881a7073500a66198002802300c4008877903422c6a008c031002201144fc803100520042022c003043a0c7c15e813a8053000c10e831f003e0af40cc4011806200a4008404182121ea2014c9eb021206843d48003031a02dc31d85ef187a19d40a880290b622c9a014c02906960b340c680b7006e0a1408e805701ee13543664011800600c43ce804107b6171c20080110087) (ReplayFast.packedGroup 5 0x5c216879c802f00140c9831d0046000a002c0030326001400b80250012008425287a2802f000c3ce801d0fc90056004800f08fe228a007c003001a003c00b8193002a1eac61987f3005210b4429869702b900a61a580f0802b00542168029069e00ac01684790f5100b618e802b085a00a40c9800304ee0ebc424835d097500ae21684df0f66000c18e8193075e0d7402a8bb08053000c0c983350f660c7461987fb029605da00ac0030326001400a80258f660d2c61980f10ff500560128353000618ec2f7842f15c22f145db819b002900960018005032600943d986b106ba0eba012c1a103260104010c003003b18743584017801e003400b801d069e33ac58a82ee803b00240d0801b810a18143b74017802e0034002800f0012296432a4017801a001400780170f6606840204017800a00240d0865500060b341a5863b021229a41ae80f7019600ac03d828c802b054438e400f801a003c00b8086801f000c00687dd0f3a00143f2863b001e064c4b9835d0d61003e001800d000a1f9431d800907ae1d8c5348ae109620d7427e87db08d222842498c590c3622bc19d80a0801b0034004800f011200540128021003a0d3c25580290036000c044844b0106128c01682d109ae0b5453a401b869e006a00ac00d001e005401080890662128c0ae84b300060b641a780090fd60bec06c80cd049e302c0dd86a50d3e0464017860f0b92012c32583ee805f1a94223844f06be046a010c00d001e02241f184ab035a02241a784a3110e03b4187400f8006003400480150032003c2cb84b3004100b6016800280230dcc230871102121ea42758011082605a2010c003001220843d189f91632000410280e3160228cc2f887eb029a1bd41fc809b1bee08841bd85b1036618ac092400f8966002441089eb00120d2c166802116820d4c3f5866906e616c400786b0805b08140718b0114663714019402b8e220b341a5828d00ee01e415080388043000c166834b063a080435885e100be01d411e87470505006e50087a2801f0a1412a8bb4801b12ac0068019001e006c00185ef0012000c00081128037002408f831d043a002400d82930522000c08182d90942221c06c80cd05f200840dd88190d3e0ebc359870f00a6113c160806902e6029200dc003067a0a4427482cd06960b940ea828500fa1d1c17e400f80121f6c3ea8329001e006c010c0030bde0fec2258bb30c1a020c2e485b7058200bc3b9401b88d2077c14884e9059a0d2c17287df00f900560048694801b003400a8003001e296401e40158032003400482cf00060024100863b0bde30f4570843906ba00ac001844b0406)) (q (ReplayFast.packedGroup 4 0x400280e30026226a000c00300160064285800f000217a400482d105aa18c4056400980060024005800d00320bbc285800507ae129c31383e0801f002c008400d80160024007800b0966000c0048011000217ac07182050ed232f400685c7057e24fc6f28221088e06d2008c0090022003a005c003057a001e00380050016035c00240078012001c3d1401187d60012006c0090fd603a4002400780160016001800d002a064c002850b00120f5c00380110b2e005c00d8627016212142488c5904ce18a4312846f082a07e42d086308037002400d8089066a0d3c26f8034803720842528852802f000c3ea87e50f3a0b4400085e90c620072008c00d000a027c00a40078006003400a80050012005c003859713d6000c003801106ba0dcc51989c50f3d004600382d900220d4c23c802705f213440d9820b0116076c46b40118006142c08b81a10d32143428785e9000200440484007800e006c0d885e0800f000c18e80070326142c166890d072d005e28580090faa005c00f837308c20dfc00ec4a50fb9005e285831d002e060400dc31d03260c9a00bc31d0a160b341a5827d0fa20b8418e81930a1602d200ac009001a0014007c00307ae228c313801a800b000c15e800d001e001400484a5093a208426f8816800b00340078015000a) (q (ReplayFast.packedGroup 1 0x3214185816501c6232a004c003000e001400083190016002416884a3011204043378c13190a103c01880e303990026004800101860012004c003000e) (ReplayFast.packedGroup 0 0x580090002001c001850b000a064c10f83191826)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440995 : (runProg 6 (evenMask 217) (s2440995,get4 s2440995 0) p2440995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h3 h27 h28 h32 h33 h44 h52 h56 h58 h60 h64 h74 h94 h96 h110 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2440995 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4083,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u27 Z922 27),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z2856 u120 120)⟩,⟨(R Z298 u69 69),Z1115,(R u44 Z2177 44),Z3253⟩,⟨(R Z545 u91 91),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2388,Z3639⟩,⟨(R u96 Z794 96),(R u96 Z1638 96),Z2642,Z3962⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4112,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1932 101),(R u121 Z2938 121)⟩,⟨(R u7 Z342 7),(R u71 Z1158 71),(R u60 (R u44 Z2229 44) 60),Z3320⟩,⟨Z628,Z1447,Z2435,Z3757⟩,⟨(R Z833 u145 145),(R u101 (R u65 Z1704 65) 101),(R u101 Z2729 101),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4132,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1019,(R u101 (R u71 Z2000 71) 101),(R u57 Z3112 57)⟩,⟨(R u65 Z424 65),(R u56 Z1198 56),(R (R Z2299 u46 46) u173 173),Z3386⟩,⟨Z705,Z1499,(R Z2511 u33 33),Z3902⟩,⟨Z876,Z1755,(R u56 Z2765 56),Z4007⟩⟩,⟨⟨⟨Z185,Z4156,Z185,Z185⟩,Z1064,(R u57 Z2070 57),Z3167⟩,⟨Z462,(R u57 (R u27 Z1248 27) 57),(R u110 Z2368 110),Z3522⟩,⟨(R u71 Z746 71),(R u27 Z1565 27),Z2586,Z3941⟩,⟨Z901,(R u44 Z1827 44),(R Z2801 u120 120),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4090,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z932 27),(R u101 Z1892 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z1126 u94 94),Z2188,Z3260⟩,⟨Z580,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2404,Z3651⟩,⟨(R u96 Z798 96),(R u96 Z1649 96),Z2646,Z3969⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4116,(R u1 Z45 1),(R u1 Z45 1)⟩,Z997,(R u101 Z1938 101),(R u121 Z2942 121)⟩,⟨(R u71 Z363 71),(R u71 Z1167 71),(R u60 (R u44 Z2233 44) 60),Z3324⟩,⟨Z644,(R Z1471 u157 157),(R u110 Z2465 110),Z3774⟩,⟨(R u65 Z849 65),Z1726,(R u101 Z2740 101),Z3990⟩⟩,⟨⟨⟨Z157,Z4138,Z157,Z157⟩,Z1023,(R u56 Z2027 56),(R u57 Z3123 57)⟩,⟨(R Z436 u74 74),(R u96 Z1210 96),(R u110 (R u101 Z2311 101) 110),Z3425⟩,⟨(R u7 Z716 7),Z1508,(R u121 Z2525 121),Z3916⟩,⟨Z880,Z1763,(R u56 Z2769 56),Z4011⟩⟩,⟨⟨⟨Z261,Z4167,Z261,Z261⟩,(R Z1075 u69 69),(R u121 Z2093 121),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u27 Z496 27),(R u121 Z1268 121),(R u110 Z2372 110),Z3551⟩,⟨Z754,(R u27 Z1571 27),(R Z2591 u122 122),Z3948⟩,⟨Z905,Z1851,Z2806,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4102,(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,(R u101 Z1899 101),(R u57 Z2923 57)⟩,⟨(R u71 Z327 71),(R u7 Z1135 7),(R Z2217 u108 108),Z3293⟩,⟨(R (R Z596 u74 74) u108 108),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2415,Z3666⟩,⟨Z802,(R u96 (R Z1654 u94 94) 96),Z2689,Z3973⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4120,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1003,Z1958,(R u121 Z3036 121)⟩,⟨(R u71 Z367 71),(R u71 Z1174 71),(R u60 (R u44 Z2239 44) 60),Z3351⟩,⟨Z658,Z1487,(R u110 Z2477 110),Z3823⟩,⟨Z859,(R Z1734 u33 33),Z2753,Z3994⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4142,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z1046 u5 5),Z2033,(R u121 Z3137 121)⟩,⟨Z452,(R u96 Z1222 96),(R u110 Z2356 110),Z3445⟩,⟨(R u7 Z725 7),Z1518,Z2547,Z3924⟩,⟨Z887,(R (R Z1791 u3 3) u33 33),Z2784,Z4018⟩⟩,⟨⟨Z284,Z1087,(R u121 Z2106 121),Z3211⟩,⟨(R u27 Z509 27),(R u121 Z1280 121),(R u110 Z2376 110),Z3603⟩,⟨Z769,(R u96 Z1582 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3952⟩,⟨Z909,(R Z1866 u108 108),(R u56 Z2813 56),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4106,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z968 u91 91),(R u37 Z1906 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1145 7),(R Z2221 u108 108),(R (R Z3311 u120 120) u124 124)⟩,⟨Z602,(R u96 Z1432 96),Z2427,Z3696⟩,⟨(R u1 Z814 1),(R u96 (R Z1658 u94 94) 96),(R (R Z2699 u120 120) u124 124),Z3979⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4128,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1015,(R u37 (R u7 Z1974 7) 37),Z3105⟩,⟨Z387,(R u56 Z1186 56),(R u60 (R u44 Z2243 44) 60),Z3375⟩,⟨Z680,(R Z1495 u94 94),(R u57 Z2493 57),Z3868⟩,⟨Z868,Z1751,Z2758,Z4001⟩⟩,⟨⟨⟨Z181,Z4148,Z181,Z181⟩,Z1054,(R Z2060 u120 120),(R u121 Z3144 121)⟩,⟨Z457,(R u57 (R u27 Z1239 27) 57),(R u110 Z2362 110),Z3500⟩,⟨(R u71 Z739 71),(R Z1522 u32 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3936⟩,⟨Z894,Z1817,Z2797,Z4024⟩⟩,⟨⟨Z290,Z1103,(R u44 Z2132 44),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z523,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u110 Z2380 110),Z3613⟩,⟨(R u96 Z787 96),Z1594,Z2625,Z3958⟩,⟨Z914,(R u37 Z1873 37),Z2845,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4084,(R u1 Z6 1),(R u1 Z6 1)⟩,Z924,(R u101 Z1889 101),(R Z2857 u120 120)⟩,⟨(R u7 Z306 7),(R Z1123 u94 94),(R u44 Z2179 44),Z3256⟩,⟨Z546,(R (R Z1336 u94 94) u122 122),Z2392,Z3641⟩,⟨Z795,(R u96 Z1639 96),Z2643,Z3964⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4113,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u110 (R u101 Z1933 101) 110),(R u121 Z2939 121)⟩,⟨(R u7 Z344 7),(R u71 Z1161 71),(R u44 Z2230 44),Z3321⟩,⟨Z631,(R Z1468 u157 157),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3767⟩,⟨(R u65 Z840 65),Z1712,(R u101 Z2732 101),Z3987⟩⟩,⟨⟨⟨Z141,Z4133,Z141,Z141⟩,Z1020,Z2011,(R u57 Z3116 57)⟩,⟨(R u65 Z427 65),(R u56 Z1201 56),(R u110 (R u101 Z2304 101) 110),Z3390⟩,⟨(R u7 Z710 7),Z1505,(R u121 Z2516 121),Z3904⟩,⟨Z877,Z1758,(R u56 Z2766 56),Z4008⟩⟩,⟨⟨⟨Z186,Z4157,Z186,Z186⟩,Z1067,(R u57 Z2074 57),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z464,(R u57 (R u27 Z1250 27) 57),(R u110 Z2369 110),Z3524⟩,⟨(R u71 Z748 71),(R u27 Z1566 27),(R Z2588 u122 122),Z3942⟩,⟨Z902,Z1831,(R Z2802 u120 120),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z935 27),(R u101 Z1895 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨(R u71 Z320 71),(R Z1127 u94 94),Z2214,Z3261⟩,⟨(R Z593 u74 74),(R (R (R Z1340 u74 74) u94 94) u122 122),Z2409,Z3661⟩,⟨Z799,(R u96 Z1650 96),Z2676,Z3970⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4117,(R Z61 u130 130),(R Z61 u130 130)⟩,Z998,(R u110 (R u101 Z1939 101) 110),(R u121 Z2943 121)⟩,⟨(R u71 Z364 71),(R u71 Z1169 71),(R u60 (R u44 Z2235 44) 60),Z3325⟩,⟨(R Z647 u69 69),(R Z1472 u157 157),Z2469,Z3818⟩,⟨(R u65 Z851 65),Z1727,(R u101 Z2742 101),Z3991⟩⟩,⟨⟨⟨Z158,Z4139,Z158,Z158⟩,Z1025,(R u56 Z2028 56),(R u57 Z3124 57)⟩,⟨Z443,(R u96 Z1213 96),(R u101 Z2313 101),Z3427⟩,⟨(R u7 Z720 7),Z1509,(R u121 Z2529 121),Z3919⟩,⟨Z881,Z1765,Z2770,Z4012⟩⟩,⟨⟨Z264,Z1076,(R u121 Z2096 121),(R u110 Z3192 110)⟩,⟨(R u27 Z499 27),(R u121 Z1270 121),(R u110 Z2373 110),Z3599⟩,⟨Z758,(R u27 Z1572 27),(R Z2592 u122 122),Z3949⟩,⟨Z906,Z1854,(R u56 Z2807 56),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4103,(R u65 Z26 65),(R u65 Z26 65)⟩,Z956,(R u101 Z1901 101),(R u57 Z2925 57)⟩,⟨(R u71 Z330 71),(R u7 Z1137 7),(R Z2218 u108 108),(R u96 Z3294 96)⟩,⟨(R Z597 u108 108),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2418,Z3668⟩,⟨(R u96 Z803 96),(R u96 (R Z1655 u94 94) 96),(R (R Z2694 u120 120) u124 124),Z3974⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4121,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1004,(R u37 (R u7 Z1962 7) 37),(R u121 Z3037 121)⟩,⟨(R u71 Z368 71),(R u71 Z1175 71),(R u60 (R u44 Z2240 44) 60),Z3352⟩,⟨Z664,Z1490,(R Z2486 u108 108),Z3824⟩,⟨Z864,(R Z1737 u33 33),(R u56 Z2754 56),Z3997⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4145,(R Z165 u3 3),(R Z165 u3 3)⟩,(R Z1047 u5 5),Z2048,(R u121 Z3138 121)⟩,⟨Z453,(R u96 Z1225 96),(R u110 Z2358 110),Z3471⟩,⟨(R Z728 u143 143),Z1519,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3926⟩,⟨Z889,Z1799,Z2786,Z4021⟩⟩,⟨⟨Z285,Z1094,(R u121 Z2109 121),Z3231⟩,⟨(R u27 Z512 27),(R Z1282 u91 91),(R u110 Z2377 110),Z3604⟩,⟨Z773,(R u96 Z1583 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3953⟩,⟨Z910,(R Z1868 u108 108),(R u56 Z2815 56),Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4107,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z969 u91 91),(R u37 Z1908 37),(R u121 Z2935 121)⟩,⟨Z334,(R u7 Z1146 7),Z2222,Z3317⟩,⟨Z605,Z1434,Z2430,Z3703⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1692 65) 101),Z2700,Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4129,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1016,(R u101 (R u71 Z1988 71) 101),(R u57 Z3106 57)⟩,⟨(R u1 Z389 1),(R u56 Z1189 56),Z2276,Z3382⟩,⟨(R u110 Z682 110),(R Z1496 u94 94),(R u57 Z2497 57),Z3896⟩,⟨Z869,Z1752,Z2760,Z4004⟩⟩,⟨⟨⟨Z182,Z4151,Z182,Z182⟩,Z1056,(R Z2061 u120 120),(R u121 Z3149 121)⟩,⟨Z458,(R u57 Z1242 57),(R u110 Z2365 110),Z3501⟩,⟨(R u71 Z740 71),(R Z1524 u32 32),Z2579,Z3938⟩,⟨Z895,Z1818,Z2798,Z4025⟩⟩,⟨⟨Z293,Z1105,(R u110 Z2148 110),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z526,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u110 Z2381 110),Z3632⟩,⟨Z788,Z1595,Z2626,Z3959⟩,⟨Z917,(R u37 Z1879 37),Z2847,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4086,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u27 Z926 27),(R u101 Z1890 101),(R u56 Z2863 56)⟩,⟨(R u7 Z315 7),(R Z1124 u94 94),Z2183,Z3258⟩,⟨Z548,(R (R (R Z1337 u74 74) u94 94) u122 122),Z2394,Z3644⟩,⟨(R u96 Z796 96),(R u96 Z1641 96),Z2644,Z3967⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4114,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u110 (R u101 Z1936 101) 110),(R u121 Z2940 121)⟩,⟨(R Z360 u136 136),(R u71 Z1163 71),(R u60 (R u44 Z2231 44) 60),Z3322⟩,⟨Z635,(R Z1469 u157 157),(R u110 Z2463 110),Z3769⟩,⟨(R u65 Z843 65),Z1723,(R u101 Z2736 101),Z3988⟩⟩,⟨⟨⟨Z153,Z4134,Z153,Z153⟩,Z1021,(R u56 Z2023 56),(R u57 Z3117 57)⟩,⟨(R u65 Z430 65),(R Z1203 u32 32),(R u110 (R u101 Z2307 101) 110),Z3412⟩,⟨(R u7 Z713 7),Z1506,(R u121 Z2519 121),Z3908⟩,⟨Z878,Z1760,(R u56 Z2767 56),Z4009⟩⟩,⟨⟨⟨Z187,Z4160,Z187,Z187⟩,(R Z1070 u69 69),(R u57 Z2083 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z493,(R u57 (R u27 Z1251 27) 57),(R u110 Z2370 110),Z3545⟩,⟨(R u71 Z749 71),Z1568,(R Z2589 u122 122),Z3944⟩,⟨Z903,(R (R Z1841 u52 52) u164 164),(R Z2803 u120 120),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4094,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z940 u3 3),(R u101 Z1896 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R u71 Z321 71),(R Z1128 u94 94),Z2215,Z3262⟩,⟨(R (R Z594 u74 74) u108 108),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2411,Z3663⟩,⟨(R u96 Z800 96),(R u96 Z1652 96),Z2677,Z3971⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4118,(R u65 Z62 65),(R u65 Z62 65)⟩,Z999,(R u110 (R u101 Z1940 101) 110),(R u121 Z2944 121)⟩,⟨(R u71 Z365 71),(R u71 Z1171 71),(R u44 Z2236 44),Z3327⟩,⟨(R Z651 u69 69),(R Z1473 u157 157),Z2471,Z3820⟩,⟨(R u65 Z853 65),Z1729,(R u101 Z2745 101),Z3992⟩⟩,⟨⟨⟨Z160,Z4140,Z160,Z160⟩,Z1028,(R u56 Z2030 56),(R u121 Z3132 121)⟩,⟨Z446,(R u96 Z1219 96),(R u101 Z2316 101),Z3430⟩,⟨(R u7 Z722 7),Z1510,(R u121 Z2532 121),Z3920⟩,⟨Z882,Z1773,Z2771,Z4015⟩⟩,⟨⟨Z267,Z1077,(R u121 Z2100 121),(R u110 Z3198 110)⟩,⟨(R u27 Z503 27),(R u121 Z1271 121),(R u110 Z2374 110),Z3601⟩,⟨Z759,(R Z1577 u32 32),(R Z2593 u122 122),Z3950⟩,⟨Z907,Z1863,(R u56 Z2808 56),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4104,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z964 u91 91),(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57)⟩,⟨(R u71 Z331 71),(R u7 Z1139 7),(R Z2219 u108 108),(R u96 Z3300 96)⟩,⟨(R (R Z598 u74 74) u108 108),(R (R (R u27 Z1367 27) u59 59) u155 155),Z2420,Z3670⟩,⟨(R u96 Z804 96),(R u96 (R Z1656 u94 94) 96),(R (R Z2695 u120 120) u124 124),Z3975⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4122,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1008,(R u37 (R u7 Z1971 7) 37),(R u121 Z3039 121)⟩,⟨(R u71 Z370 71),Z1177,(R u44 Z2241 44),Z3353⟩,⟨(R (R Z675 u46 46) u142 142),Z1493,Z2488,Z3854⟩,⟨Z865,Z1749,(R u56 Z2755 56),Z3998⟩⟩,⟨⟨⟨Z178,Z4146,Z178,Z178⟩,Z1051,Z2055,(R u121 Z3142 121)⟩,⟨Z454,(R Z1231 u120 120),(R u110 Z2359 110),Z3491⟩,⟨(R u71 Z733 71),Z1520,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3928⟩,⟨Z891,Z1813,Z2788,Z4022⟩⟩,⟨⟨Z287,(R Z1098 u150 150),Z2117,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z515 u3 3),Z1288,(R u110 Z2378 110),Z3610⟩,⟨(R Z781 u32 32),(R u96 Z1588 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3954⟩,⟨Z911,(R Z1869 u108 108),Z2832,Z4058⟩⟩⟩,⟨⟨⟨⟨Z35,Z4108,Z35,Z35⟩,Z970,(R u37 Z1911 37),(R u121 Z2936 121)⟩,⟨(R u7 Z340 7),(R u7 Z1148 7),(R u60 (R u44 Z2226 44) 60),Z3318⟩,⟨Z609,(R u96 Z1437 96),Z2432,Z3754⟩,⟨(R u1 Z821 1),(R u101 (R u65 Z1698 65) 101),(R u37 Z2716 37),Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4130,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1017,(R u101 (R u71 Z1997 71) 101),(R u57 Z3110 57)⟩,⟨(R u1 Z396 1),Z1194,(R u37 Z2287 37),Z3384⟩,⟨(R u110 Z687 110),(R Z1497 u94 94),(R u57 Z2499 57),Z3898⟩,⟨Z873,Z1753,Z2762,Z4005⟩⟩,⟨⟨⟨Z183,Z4152,Z183,Z183⟩,Z1058,Z2064,(R u121 Z3150 121)⟩,⟨Z459,(R u57 Z1244 57),(R u110 Z2366 110),Z3505⟩,⟨(R u71 Z742 71),Z1553,Z2580,Z3939⟩,⟨Z897,Z1822,Z2799,Z4026⟩⟩,⟨⟨(R Z295 u69 69),Z1108,(R (R (R Z2167 u74 74) u108 108) u122 122),(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z540 u91 91),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2382,Z3633⟩,⟨(R u96 Z790 96),(R Z1605 u91 91),Z2630,Z3960⟩,⟨(R u27 Z919 27),(R u37 Z1880 37),Z2850,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4088,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u27 Z928 27),(R u101 Z1891 101),(R u56 Z2869 56)⟩,⟨(R u7 Z316 7),Z1125,Z2185,Z3259⟩,⟨(R (R Z567 u28 28) u140 140),(R (R Z1338 u74 74) u122 122),Z2398,Z3645⟩,⟨Z797,(R u96 Z1642 96),Z2645,Z3968⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4115,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨(R u71 Z361 71),(R u71 Z1165 71),(R u44 Z2232 44),Z3323⟩,⟨Z637,(R Z1470 u157 157),(R u110 Z2464 110),Z3773⟩,⟨(R u65 Z845 65),Z1724,(R u101 Z2738 101),Z3989⟩⟩,⟨⟨⟨Z155,Z4135,Z155,Z155⟩,Z1022,(R u56 Z2025 56),(R u57 Z3118 57)⟩,⟨(R u65 Z431 65),Z1209,(R u110 (R u101 Z2310 101) 110),Z3424⟩,⟨(R u7 Z714 7),Z1507,(R u121 Z2523 121),Z3914⟩,⟨Z879,Z1761,(R u56 Z2768 56),Z4010⟩⟩,⟨⟨⟨Z190,Z4161,Z190,Z190⟩,(R Z1072 u69 69),(R Z2086 u33 33),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z494,(R u57 Z1253 57),(R u110 Z2371 110),Z3547⟩,⟨(R u71 Z751 71),Z1569,Z2590,Z3947⟩,⟨Z904,Z1848,(R Z2805 u120 120),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4100,(R u65 Z23 65),(R u65 Z23 65)⟩,Z947,(R u101 Z1898 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨(R u71 Z322 71),(R u7 Z1132 7),Z2216,Z3263⟩,⟨(R (R Z595 u74 74) u108 108),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2414,Z3665⟩,⟨(R u96 Z801 96),(R u96 (R Z1653 u94 94) 96),Z2683,Z3972⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4119,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1002,(R u101 Z1941 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z366 71),(R u71 Z1172 71),(R u60 (R u44 Z2237 44) 60),Z3328⟩,⟨Z652,Z1485,(R u110 Z2475 110),Z3821⟩,⟨(R u65 Z856 65),Z1732,Z2748,Z3993⟩⟩,⟨⟨⟨Z161,Z4141,Z161,Z161⟩,Z1032,(R u56 Z2031 56),(R u121 Z3136 121)⟩,⟨Z450,Z1220,(R u101 Z2317 101),Z3443⟩,⟨(R u7 Z723 7),Z1517,Z2541,Z3922⟩,⟨Z884,(R (R Z1787 u3 3) u33 33),Z2773,Z4016⟩⟩,⟨⟨(R Z272 u5 5),Z1083,(R u121 Z2102 121),(R (R Z3206 u94 94) u122 122)⟩,⟨(R u27 Z505 27),(R u121 Z1279 121),(R u110 Z2375 110),Z3602⟩,⟨Z765,(R u96 Z1581 96),Z2594,Z3951⟩,⟨Z908,(R Z1865 u108 108),(R u56 Z2811 56),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4105,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z967 u91 91),Z1905,(R u57 Z2927 57)⟩,⟨(R u71 Z332 71),(R u7 Z1143 7),(R Z2220 u108 108),(R u96 Z3306 96)⟩,⟨Z599,(R u96 Z1431 96),Z2424,Z3691⟩,⟨Z811,(R u96 Z1657 96),(R (R Z2698 u120 120) u124 124),Z3978⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4123,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1010,(R u37 (R u7 Z1973 7) 37),(R (R Z3050 u91 91) u124 124)⟩,⟨Z386,Z1182,(R u60 (R u44 Z2242 44) 60),Z3359⟩,⟨(R (R Z678 u46 46) u142 142),(R Z1494 u94 94),(R u57 Z2490 57),Z3866⟩,⟨Z866,Z1750,(R u56 Z2757 56),Z3999⟩⟩,⟨⟨⟨Z179,Z4147,Z179,Z179⟩,Z1053,(R Z2058 u120 120),(R u121 Z3143 121)⟩,⟨Z456,Z1235,(R u110 Z2361 110),Z3496⟩,⟨(R u71 Z736 71),(R Z1521 u32 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3930⟩,⟨Z892,Z1814,Z2796,Z4023⟩⟩,⟨⟨Z289,(R Z1102 u150 150),Z2126,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z520,Z1294,(R u110 Z2379 110),Z3612⟩,⟨Z785,(R u96 Z1589 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3955⟩,⟨Z913,(R Z1870 u108 108),Z2843,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4109,(R u1 Z37 1),(R u1 Z37 1)⟩,Z982,(R (R Z1931 u46 46) u166 166),(R u121 Z2937 121)⟩,⟨(R u7 Z341 7),(R u7 Z1149 7),(R u44 Z2227 44),Z3319⟩,⟨(R Z621 u5 5),(R (R Z1444 u91 91) u124 124),Z2434,Z3756⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1703 65) 101),(R Z2722 u181 181),Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4131,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1018,(R u101 (R u71 Z1999 71) 101),(R u57 Z3111 57)⟩,⟨(R u1 Z398 1),(R u56 Z1195 56),(R u37 Z2291 37),Z3385⟩,⟨(R (R Z699 u74 74) u94 94),(R Z1498 u94 94),(R u57 Z2503 57),Z3900⟩,⟨Z875,Z1754,(R u56 Z2764 56),Z4006⟩⟩,⟨⟨⟨Z184,Z4153,Z184,Z184⟩,Z1060,(R u57 Z2067 57),Z3158⟩,⟨Z460,(R u57 Z1245 57),(R u110 Z2367 110),Z3519⟩,⟨(R u71 Z745 71),(R u27 Z1564 27),Z2583,Z3940⟩,⟨Z899,Z1825,(R Z2800 u120 120),Z4027⟩⟩,⟨⟨(R Z296 u69 69),Z1109,Z2170,Z3245⟩,⟨(R Z544 u91 91),(R (R Z1313 u58 58) u154 154),Z2385,Z3635⟩,⟨Z791,(R u96 Z1637 96),Z2641,Z3961⟩,⟨Z921,(R u37 Z1885 37),(R Z2855 u120 120),Z4080⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440995 ok2440995)
