import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2475566 : Store4 := (node (node (node (node (node (lf 155655) (lf 11812577450) (lf 123709622493385) (lf 3244363)) (node (lf 927837191354318982) (lf 9076653868811560468630) (lf 15369789603) (lf 92369177608216)) (node (lf 972878685320454280) (lf 117111478853765) (lf 69826438291503) (lf 13087801408)) (node (lf 319523) (lf 14027432081) (lf 140204578824415) (lf 319523))) (node (node (lf 1105927) (lf 11745452199) (lf 14698569883) (lf 3277151)) (node (lf 7674638256168252833928) (lf 8523358271) (lf 4353900032388126785574) (lf 12215091254)) (node (lf 2214846487) (lf 1646665) (lf 17248886961) (lf 15436636262)) (node (lf 56627600613411) (lf 14430134419) (lf 3227907) (lf 56627600613411))) (node (node (lf 84122371432581) (lf 11215908654132681342992) (lf 105785658223678075989245982) (lf 10201653272)) (node (lf 47832447000599) (lf 140200686117039) (lf 7047274537) (lf 109962437656616)) (node (lf 12819095703) (lf 745551) (lf 2056403) (lf 15301640271)) (node (lf 127005875298467) (lf 4353854988144777674774) (lf 3178773) (lf 127005875298467))) (node (node (lf 112711552966797) (lf 12953460881) (lf 436900846807679008) (lf 1695751)) (node (lf 7896026205551422750854) (lf 1153027620231119024) (lf 1925227) (lf 117659287601196)) (node (lf 123705863954589) (lf 1695823) (lf 7986667575) (lf 126458870415456)) (node (lf 8560118009301034123400) (lf 5973401673) (lf 3227943) (lf 8560118009301034123400)))) (node (node (node (lf 1204357) (lf 3288719403) (lf 1008925627905638600) (lf 3178833)) (node (lf 5435957257) (lf 106115288604825) (lf 1876069) (lf 13087473688)) (node (lf 87421711769747) (lf 7822338331541218279556) (lf 17114718443) (lf 116561118134336)) (node (lf 11476983971) (lf 15101206673) (lf 9445881521099734106302) (lf 11476983971))) (node (node (lf 581639) (lf 16040452263) (lf 745557) (lf 3309923)) (node (lf 679955) (lf 69823350956079) (lf 131407143297191) (lf 1278031)) (node (lf 4228112411) (lf 3837319128084159971336) (lf 130857454665904) (lf 116561655005256)) (node (lf 56628540137507) (lf 118761551708356) (lf 3293443) (lf 56628540137507))) (node (node (lf 110512261111941) (lf 106114751783081) (lf 140202833862871) (lf 11275395112)) (node (lf 84023517438318590189256710) (lf 864796144030826654) (lf 7047028777) (lf 117659019165736)) (node (lf 35736342749209) (lf 1695949) (lf 1728691) (lf 17046683727)) (node (lf 8486322024707295297670) (lf 122609976533143) (lf 3227927) (lf 8486322024707295297670))) (node (node (lf 647185) (lf 34638307581975) (lf 1153045214564843680) (lf 14228185172)) (node (lf 5972893719) (lf 1153027619828400288) (lf 7449960547) (lf 139649520484396)) (node (lf 88521223381137) (lf 909391) (lf 16577781975) (lf 139653412798566)) (node (lf 7181017131) (lf 5973385289) (lf 3178801) (lf 7181017131)))) (node (node (node (lf 1335443) (lf 4228243499) (lf 1794139) (lf 3277139)) (node (lf 2951695242168969035784) (lf 105565532782744) (lf 15571132642) (lf 116558433779736)) (node (lf 119857371906203) (lf 56630687899719) (lf 17114718383) (lf 126456722931776)) (node (lf 335907) (lf 6107619411) (lf 9408965512754617893054) (lf 335907))) (node (node (lf 1630343) (lf 35737416622125) (lf 53332690034775) (lf 3244399)) (node (lf 945853788618670227) (lf 8523341879) (lf 9076843046387410583718) (lf 15033663584)) (node (lf 6375858207) (lf 119311039013061) (lf 974947) (lf 126457259802696)) (node (lf 96218610196643) (lf 14497259716) (lf 3227913) (lf 96218610196643))) (node (node (lf 110512261243017) (lf 97318390276241) (lf 140202699612319) (lf 12214919222)) (node (lf 100615985504407) (lf 4362584112) (lf 15638257865) (lf 139649252048936)) (node (lf 53328528744465) (lf 1794255) (lf 974951) (lf 125358553464916)) (node (lf 3288670217) (lf 9076770979996205891734) (lf 3326235) (lf 3288670217))) (node (node (lf 9961593105864873607174) (lf 105015777091763) (lf 6913040483) (lf 15033491552)) (node (lf 88520954929289) (lf 1859779) (lf 16846250155) (lf 12214460470)) (node (lf 123705863938193) (lf 1958095) (lf 17114816731) (lf 123705863938193)) (node (lf 129204227498147) (lf 6510288921) (lf 3350935) (lf 129204227498147)))) (node (node (node (lf 9463472261) (lf 7449600047) (lf 6376087579) (lf 3277149)) (node (lf 10805715081) (lf 1564735) (lf 1892455) (lf 126454038577176)) (node (lf 10738704538) (lf 127008023060679) (lf 17248936169) (lf 14228676692)) (node (lf 827433) (lf 14430150867) (lf 17248821441) (lf 827433))) (node (node (lf 40134926016521) (lf 35737416605713) (lf 69825364451415) (lf 3252619)) (node (lf 151738241974290) (lf 69823216672799) (lf 7047274597) (lf 94569274638376)) (node (lf 14966595743) (lf 8560226109437932765320) (lf 2023651) (lf 14362001487)) (node (lf 127005338443943) (lf 52232641372183) (lf 3244303) (lf 127005338443943))) (node (node (lf 95118293082253) (lf 11879686289) (lf 9371950412022486253726) (lf 1597575)) (node (lf 118209782145171) (lf 141300197744817) (lf 15638241449) (lf 109962706092076)) (node (lf 10625756950164884619280) (lf 1053962173398220994) (lf 8523800663) (lf 125358687682646)) (node (lf 828759099802173576) (lf 48934106603593) (lf 3277089) (lf 828759099802173576))) (node (node (lf 1302663) (lf 9076653869361651925158) (lf 6913024035) (lf 15436144742)) (node (lf 972865490711134344) (lf 117111747322053) (lf 827437) (lf 123157516910646)) (node (lf 123708011454617) (lf 123709085556937) (lf 69826908110942) (lf 123708011454617)) (node (lf 3288703019) (lf 119311441764505) (lf 3227975) (lf 3288703019))))) (node (node (node (node (lf 286739) (lf 96768634470540) (lf 123709622493337) (lf 3260747)) (node (lf 1187857) (lf 106115288719529) (lf 15772475619) (lf 94568200896536)) (node (lf 1269787) (lf 125907571875973) (lf 13503516619794991923246) (lf 109964048269376)) (node (lf 352291) (lf 15101206729) (lf 140204578693311) (lf 352291))) (node (node (lf 73735) (lf 12819226795) (lf 16846119067) (lf 3318163)) (node (lf 1204243) (lf 35738356211759) (lf 4353927054535982366758) (lf 12886179904)) (node (lf 4228128799) (lf 3837319128084159971396) (lf 15638077617) (lf 17047249022)) (node (lf 30239724216359) (lf 1744981) (lf 3252619) (lf 30239724216359))) (node (node (lf 92918464454789) (lf 97318524526761) (lf 123710025195735) (lf 1277959)) (node (lf 47832446984211) (lf 140200686117023) (lf 57731273269289) (lf 11274936360)) (node (lf 14966841503) (lf 876623) (lf 2056371) (lf 15302516836)) (node (lf 127005875364007) (lf 122610110881991) (lf 3195157) (lf 127005875364007))) (node (node (lf 918820095555379332) (lf 12282388643) (lf 1153045214564909264) (lf 1105999)) (node (lf 1253401) (lf 1153027620231119008) (lf 909419) (lf 123156845821996)) (node (lf 106113677910169) (lf 663631) (lf 17114783975) (lf 139653010145376)) (node (lf 1044936280432255112) (lf 48934106505241) (lf 3326247) (lf 1044936280432255112)))) (node (node (node (lf 1597573) (lf 3288719399) (lf 1008925627905638552) (lf 3211601)) (node (lf 3288604689) (lf 105565532897448) (lf 827491) (lf 109961363914776)) (node (lf 120407194837147) (lf 8412634141899923931268) (lf 16040943791) (lf 117660629778496)) (node (lf 12013854883) (lf 8265082710607389065360) (lf 9445881521099733975230) (lf 12013854883))) (node (node (lf 1122439) (lf 16040583343) (lf 794709) (lf 3178861)) (node (lf 1812127763) (lf 69823350956063) (lf 9076870068535266394310) (lf 1695900)) (node (lf 6375596059) (lf 3837319128084159954952) (lf 140753461969072) (lf 117661166649416)) (node (lf 56628540203047) (lf 14497259730) (lf 3326211) (lf 56628540203047))) (node (node (lf 92919001391241) (lf 11879702697) (lf 123710025162911) (lf 11543085063)) (node (lf 84023517546408279781031942) (lf 1144019871287591070) (lf 15638257893) (lf 123156577386536)) (node (lf 53328528793625) (lf 1679555) (lf 1126035161941164210) (lf 17047347326)) (node (lf 1384489) (lf 9076798002144061571270) (lf 3277079) (lf 1384489))) (node (node (lf 385055) (lf 64875347238950) (lf 9445746397715736690848) (lf 14362001415)) (node (lf 18143619768329) (lf 1614019) (lf 7449960491) (lf 105565330604086)) (node (lf 106113677893785) (lf 1712335) (lf 16577781943) (lf 106113677893785)) (node (lf 10994736874783114616866) (lf 5973385241) (lf 3244337) (lf 10994736874783114616866)))) (node (node (node (lf 1597587) (lf 7449468971) (lf 778331) (lf 3342675)) (node (lf 9731940489) (lf 507946) (lf 127558718603460) (lf 117657945423896)) (node (lf 119857371898002) (lf 12027664488512367419398) (lf 140203773485287) (lf 139650862661696)) (node (lf 368675) (lf 5839151123) (lf 17249067233) (lf 368675))) (node (node (lf 1122313) (lf 35737416622121) (lf 69825498701911) (lf 3285391)) (node (lf 204819) (lf 8523341871) (lf 9076870068535266164902) (lf 15302099044)) (node (lf 10805829787) (lf 128107668906181) (lf 811091) (lf 139651399532616)) (node (lf 100616656707747) (lf 1761367) (lf 3244301) (lf 100616656707747))) (node (node (lf 7379382255801213173892) (lf 11879686313) (lf 140202699579551) (lf 12885426183)) (node (lf 118208171548823) (lf 4362584096) (lf 15638257833) (lf 100067101294636)) (node (lf 53330676293657) (lf 1925327) (lf 974935) (lf 126458065109076)) (node (lf 468400752277372936) (lf 9076798002144061472918) (lf 3178785) (lf 468400752277372936))) (node (node (lf 1187975) (lf 100617327796375) (lf 7181475939) (lf 15301640199)) (node (lf 119307817394327) (lf 1613893) (lf 1126030764498763946) (lf 13893025846)) (node (lf 123708011454621) (lf 1712209) (lf 139654822969562) (lf 123708011454621)) (node (lf 128654538801323) (lf 5973286937) (lf 3227973) (lf 128654538801323)))) (node (node (node (lf 13221568645) (lf 11879702699) (lf 14967070931) (lf 3342685)) (node (lf 14026940553) (lf 4362592311) (lf 61029808136231) (lf 139648178307096)) (node (lf 10537353356) (lf 7896134315035445444742) (lf 16040927441) (lf 14362894422)) (node (lf 827437) (lf 14698586323) (lf 141304291655872) (lf 827437))) (node (node (lf 40134926082057) (lf 35737416572945) (lf 69825364418591) (lf 3187075)) (node (lf 1237015) (lf 106115691372719) (lf 57731273498697) (lf 100066832859176)) (node (lf 10671579287) (lf 8560262138234951729288) (lf 2023635) (lf 14362992726)) (node (lf 127005875314855) (lf 4353854988144777773126) (lf 3260687) (lf 127005875314855))) (node (node (lf 112711552868493) (lf 106114751733905) (lf 1843297) (lf 13422362631)) (node (lf 118209782210711) (lf 141300197695649) (lf 128108474212521) (lf 11543371820)) (node (lf 10625756967207516225552) (lf 14027432133) (lf 8523800631) (lf 126458199326806)) (node (lf 1044936280432255142) (lf 5973401685) (lf 3178789) (lf 1044936280432255142))) (node (node (lf 1433735) (lf 9076653869361651925142) (lf 13060772241828668530722) (lf 17046683655)) (node (lf 972878685320454294) (lf 125907840344261) (lf 200118230614060) (lf 125356540198966)) (node (lf 123708011454609) (lf 14027432137) (lf 69826908110910) (lf 123708011454609)) (node (lf 3288703019) (lf 123709622509769) (lf 3342663) (lf 3288703019))))) (node (node (node (node (lf 141839281831942) (lf 11812577420) (lf 119311307448473) (lf 3293515)) (node (lf 2214731785) (lf 106115288719513) (lf 15504007331) (lf 100065759117336)) (node (lf 6107127827) (lf 125908377247941) (lf 13503584176538449985582) (lf 12885549120)) (node (lf 811043) (lf 123709085524113) (lf 140203773386943) (lf 811043))) (node (node (lf 188423) (lf 16040452267) (lf 1126021967331868826) (lf 3342687)) (node (lf 188435) (lf 35738356211743) (lf 4353927053985891008550) (lf 1597596)) (node (lf 6375612447) (lf 3246987285079943315464) (lf 140753462165712) (lf 13422420040)) (node (lf 56628003282983) (lf 696403) (lf 3260675) (lf 56628003282983))) (node (node (lf 92919001325701) (lf 106114751783085) (lf 140202833862875) (lf 1278087)) (node (lf 47832447049751) (lf 140200551833775) (lf 7047258185) (lf 13892911144)) (node (lf 8191210140627843104918) (lf 876635) (lf 1859795) (lf 15435874383)) (node (lf 6715398561535624495238) (lf 122610110881943) (lf 3227925) (lf 6715398561535624495238))) (node (node (lf 918828891648401540) (lf 12282388627) (lf 1013431976446263456) (lf 1695879)) (node (lf 2214797335) (lf 1153027620231053472) (lf 876643) (lf 125355869110316)) (node (lf 123705863954585) (lf 647239) (lf 17114783959) (lf 126459138850916)) (node (lf 1400875) (lf 5973401625) (lf 3162411) (lf 1400875)))) (node (node (node (lf 1204359) (lf 4228259887) (lf 977398781112287384) (lf 3162451)) (node (lf 5436088337) (lf 105565532897432) (lf 827461) (lf 10201194520)) (node (lf 120407060603027) (lf 8412670172895966150788) (lf 17114718439) (lf 123158187999296)) (node (lf 1017911383730471075) (lf 1728595) (lf 9445881521099197104318) (lf 1017911383730471075))) (node (node (lf 1237127) (lf 1450033) (lf 191321466421332) (lf 3244397)) (node (lf 5570224147) (lf 4228309039) (lf 9076870068535266394278) (lf 14228357204)) (node (lf 4228112407) (lf 119310502125765) (lf 1153052362061512880) (lf 123158724870216)) (node (lf 88858040197222780681601030) (lf 118761551708356) (lf 3350935) (lf 88858040197222780681601030))) (node (node (lf 110511187435657) (lf 12953460911) (lf 140202833862815) (lf 11543830572)) (node (lf 100615582834835) (lf 1581121) (lf 128108608659657) (lf 125355600674856)) (node (lf 53330676293663) (lf 1794253) (lf 2023543) (lf 117661971955796)) (node (lf 3288670247) (lf 8191327264458147414166) (lf 3195163) (lf 3288670247))) (node (node (lf 647199) (lf 64875347238934) (lf 1153045214162190496) (lf 14362402902)) (node (lf 2214797321) (lf 1630403) (lf 7181459499) (lf 13087719478)) (node (lf 123705863938201) (lf 1695943) (lf 16577650871) (lf 123705863938201)) (node (lf 96218878664867) (lf 6510288969) (lf 3260721) (lf 96218878664867)))) (node (node (node (lf 1597603) (lf 4228243495) (lf 745555) (lf 3178845)) (node (lf 10805715085) (lf 507930) (lf 15369781444) (lf 123155503644696)) (node (lf 88521223397517) (lf 12027736546106405347334) (lf 140203773452463) (lf 13423370312)) (node (lf 827427) (lf 6107586579) (lf 17249067201) (lf 827427))) (node (node (lf 22541666230281) (lf 35737416605737) (lf 53332690001951) (lf 3309935)) (node (lf 696339) (lf 8523341855) (lf 9076870067985174806694) (lf 15436316774)) (node (lf 10805829783) (lf 128106595131529) (lf 7919648850) (lf 14227767375)) (node (lf 127004935774371) (lf 52232641470535) (lf 3162383) (lf 127004935774371))) (node (node (lf 7379454313395251101828) (lf 106114751766673) (lf 8265145767599913156766) (lf 12886007872)) (node (lf 118209782161559) (lf 4362469408) (lf 128108608430249) (lf 105564659515436)) (node (lf 53330676293649) (lf 1794243) (lf 974903) (lf 139652204838996)) (node (lf 97318121824393) (lf 9076798001593970114710) (lf 3211553) (lf 97318121824393))) (node (node (lf 1302673) (lf 105015642742935) (lf 6778806307) (lf 15301927012)) (node (lf 119307280507017) (lf 55531042054213) (lf 876645) (lf 116560447045686)) (node (lf 106113677861009) (lf 53331750363153) (lf 2089087) (lf 106113677861009)) (node (lf 128654538793122) (lf 123709622509781) (lf 3342661) (lf 128654538793122)))) (node (node (node (lf 13221601413) (lf 12819243183) (lf 16846151899) (lf 3211615)) (node (lf 11879587985) (lf 4362592303) (lf 4353927054535982596166) (lf 11275567144)) (node (lf 10738704524) (lf 8486430125394151096454) (lf 16040927409) (lf 15033983072)) (node (lf 1315106069726691362) (lf 14295916691) (lf 3162371) (lf 1315106069726691362))) (node (node (lf 9740061028098951421958) (lf 11215908654132681343016) (lf 105784551419033653416149022) (lf 3219847)) (node (lf 30238247673875) (lf 106115691372703) (lf 57731273498665) (lf 105564391079976)) (node (lf 12819095707) (lf 8560262142083443769480) (lf 2023603) (lf 15033172047)) (node (lf 100617059360931) (lf 4353854988144777773078) (lf 3293455) (lf 100617059360931))) (node (node (lf 95118293049477) (lf 12953460905) (lf 6510338129) (lf 13422878792)) (node (lf 7895918115861830975622) (lf 141300197630113) (lf 15638012073) (lf 13892943916)) (node (lf 88521357631641) (lf 14027432077) (lf 7986798679) (lf 139652339056726)) (node (lf 1044931881915957384) (lf 53332287348809) (lf 3227941) (lf 1044931881915957384))) (node (node (lf 1433759) (lf 9076626847213796245654) (lf 15504023779) (lf 17046757502)) (node (lf 972878684850667656) (lf 112713432342661) (lf 1957999) (lf 126456051843126)) (node (lf 8265006124671624741008) (lf 15101206733) (lf 69826907979838) (lf 8265006124671624741008)) (node (lf 368683) (lf 123709622509721) (lf 3162443) (lf 368683))))) (node (node (node (node (lf 1106053) (lf 1433647) (lf 123709622395033) (lf 3342667)) (node (lf 3288473609) (lf 101717107875993) (lf 15772442787) (lf 105563317338136)) (node (lf 1270064574955216914) (lf 125908377182341) (lf 16040943847) (lf 13893107776)) (node (lf 2886000675) (lf 14027399313) (lf 9445881521099734106334) (lf 2886000675))) (node (node (lf 319495) (lf 12819226791) (lf 794715) (lf 3228003)) (node (lf 221203) (lf 69823350956087) (lf 131407277777063) (lf 13423050824)) (node (lf 2080595991) (lf 3837319124235667931144) (lf 140753462165680) (lf 13893173320)) (node (lf 56628540153895) (lf 696389) (lf 3285391) (lf 56628540153895))) (node (node (lf 110511187370117) (lf 11879702701) (lf 123710025195679) (lf 11274616839)) (node (lf 84022336846697872777953286) (lf 140200551833759) (lf 7047258153) (lf 116559507521576)) (node (lf 1318945) (lf 181426532859982) (lf 1859763) (lf 15436734566)) (node (lf 8486285992611741450374) (lf 119311441649815) (lf 3211543) (lf 8486285992611741450374))) (node (node (lf 253969) (lf 1499191) (lf 1153045214564909216) (lf 14227767303)) (node (lf 1677910025) (lf 9445602264933327044768) (lf 876587) (lf 126455380754476)) (node (lf 123708011454623) (lf 778319) (lf 17114783927) (lf 139653278580836)) (node (lf 3020251171) (lf 6510288981) (lf 3309867) (lf 3020251171)))) (node (node (node (lf 1335431) (lf 7449485359) (lf 1008925627905540248) (lf 3227987)) (node (lf 5436219409) (lf 101717040758936) (lf 127558718603460) (lf 13892780056)) (node (lf 120407194820755) (lf 1630279) (lf 16040911023) (lf 125357211287616)) (node (lf 3020234787) (lf 5839167571) (lf 9445881518900173848766) (lf 3020234787))) (node (node (lf 1368199) (lf 26941189365801) (lf 1826911) (lf 3211631)) (node (lf 10403111059) (lf 4228309023) (lf 8781695141208057757862) (lf 14362574934)) (node (lf 6375596055) (lf 128107668906183) (lf 140753059315888) (lf 125357748158536)) (node (lf 88859811084653856798556166) (lf 14295908548) (lf 3211529) (lf 88859811084653856798556166))) (node (node (lf 110512261177481) (lf 106114751766697) (lf 140202699612375) (lf 12214255623)) (node (lf 118207768879251) (lf 35738356162593) (lf 128108608659625) (lf 126455112319016)) (node (lf 35736342700049) (lf 1925325) (lf 1040503) (lf 123159530176596)) (node (lf 2751782921) (lf 9076798002144061571222) (lf 3244315) (lf 2751782921))) (node (node (lf 647215) (lf 64874877337622) (lf 1859683) (lf 15033171975)) (node (lf 396334361072549896) (lf 1728707) (lf 16846282987) (lf 109963377180726)) (node (lf 106113677893777) (lf 1827023) (lf 17114816747) (lf 106113677893777)) (node (lf 129204361732267) (lf 53332287234073) (lf 3309873) (lf 129204361732267)))) (node (node (node (lf 873787397950718084) (lf 7449468967) (lf 745499) (lf 3244381)) (node (lf 14026940557) (lf 344090) (lf 15571132612) (lf 125354526933016)) (node (lf 87971467575436) (lf 12027736550504854511622) (lf 9372022478413690945710) (lf 1597519)) (node (lf 368681) (lf 12470404365078758055954) (lf 141304358772929) (lf 368681))) (node (node (lf 40133852274697) (lf 26941055115281) (lf 69825498701855) (lf 3342703)) (node (lf 696345) (lf 69823216672815) (lf 1908841) (lf 17046929534)) (node (lf 12819112095) (lf 8560262142083443769540) (lf 2056439) (lf 14228774996)) (node (lf 100617059377319) (lf 52232641470487) (lf 3211535) (lf 100617059377319))) (node (node (lf 17985536013) (lf 12953460909) (lf 9371954918371161129118) (lf 1597447)) (node (lf 100615985488019) (lf 106115691389089) (lf 15638241481) (lf 13087637548)) (node (lf 10625612834976808763408) (lf 1925339) (lf 8523800679) (lf 123159664394326)) (node (lf 101716168335497) (lf 1777753) (lf 3244321) (lf 101716168335497))) (node (node (lf 1433745) (lf 7010591510958326464662) (lf 7181492323) (lf 15435874311)) (node (lf 828750302635278472) (lf 178127595274309) (lf 876589) (lf 117659958689846)) (node (lf 123705863905425) (lf 1513262256791076880) (lf 69826438225983) (lf 123705863905425)) (node (lf 1417261) (lf 119311441764553) (lf 3211591) (lf 1417261)))) (node (node (node (lf 107761535877253) (lf 16040468655) (lf 14967070875) (lf 3244383)) (node (lf 14027202705) (lf 4362592287) (lf 4353927054535982596134) (lf 11544002604)) (node (lf 2214846491) (lf 8486466157489704943750) (lf 16040730801) (lf 15302418532)) (node (lf 1368103) (lf 14698602707) (lf 3195139) (lf 1368103))) (node (node (lf 9740205152083120300038) (lf 11215841098488869093392) (lf 105785658228184424664121374) (lf 10200743943)) (node (lf 30238650343447) (lf 140200686117047) (lf 7047274569) (lf 13087604776)) (node (lf 14966579355) (lf 8560262142083443753096) (lf 2056419) (lf 15034081376)) (node (lf 127005338427555) (lf 4353827965996922093590) (lf 3326223) (lf 127005338427555))) (node (node (lf 112710479093893) (lf 11879653521) (lf 6510338081) (lf 647175)) (node (lf 7896026205551489900678) (lf 869299194036617376) (lf 1049465172316979368) (lf 116559775957036)) (node (lf 106113677910173) (lf 13758931085) (lf 7986798647) (lf 125359358771296)) (node (lf 1044936279962468488) (lf 6510288983) (lf 3211559) (lf 1044936279962468488))) (node (node (lf 1695903) (lf 9076653869361651826838) (lf 15772459235) (lf 10470227992)) (node (lf 7969822190145161576584) (lf 125908377215173) (lf 69826438324327) (lf 139650191573046)) (node (lf 1335331) (lf 123709085556881) (lf 141304358756543) (lf 1335331)) (node (lf 401453) (lf 119311441666201) (lf 3195211) (lf 401453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cb23b5c2ff0751 0x1caa3b6c75707c2 0x1db63b683df07da 0x1dbe06282a504d9) (w 0x7823b8c1a704d5 0x1b023b9c4d30376 0x12e426387310376 0x5c40b080808eeb)) (q (w 0x16d431d85e88eef 0x22c3bcc071047e 0x1df614482e88ef7 0x1dfe00285ad0b55) (w 0x1e061c4825f0a59 0xd1c2d086390c01 0x168c2d04783800a 0x16da3c2c0050b47))) (q (q (w 0x14038859f0c7a 0x78c04d852e8f0f 0x8123c4c4d904be 0x1e3612f878b80b2) (w 0xb4a3c7c38908d1 0x157c3b8479182a6 0x20402581e28ee3 0xb423c9c2c304ba)) (q (w 0x1e4a3cac29303f6 0x5ec04047938512 0x95c172479782ce 0x1e6e0c481c88f33) (w 0x16fa3cec0590141 0x17ec2d6c0710b5a 0x1e7e04d81dc8b7f 0x9ba3d0c4d90e5d)))) (q (q (q (w 0x58c17347a38abe 0x130439847a584ba 0x1ea60bb80808f4f 0xf2a3d5c39d0755) (w 0xf9439547ad8732 0x81404b852e8f5f 0x69c24f47b184b2 0x1ed608182948f67)) (q (w 0xb423dbc39907a1 0x18f42ff47b9854e 0x1eee03883470b6e 0x3f23dec2b10af9) (w 0x1e8436047bf880a 0x1f0612e85268f43 0x2023e1c39d0161 0xea23e2c6690e6e))) (q (q (w 0x1c6400b47c78a8a 0x94c12e86d48e33 0x173631e85cc8f93 0x14ba3e5c565079d) (w 0xeaa3e6c3830b32 0x92404047cf8736 0x1f4e15d82768fa3 0x8743eac1370101)) (q (w 0x1f6629e827e8faf 0x1f4e0db87d30576 0x1f6e15f85670b11 0x1f760d9826304f9) (w 0x124a0d8c1b103b9 0x12a42c847df85fe 0xc642b483d08953 0x1f8e0dd81de8fc3))))) (q (q (q (q (w 0x1f962b382c704f5 0x78a3f3c47d091d 0x6dc04047e984a6 0xb0416180808fd7) (w 0xe0c203846c8fdb 0xde61bc846c8fdf 0x15f23f8c5450755 0x5b407c47f38866)) (q (w 0x1fde1cc83aa8feb 0x162a3fcc2b10e25 0xb7a3fdc4490aca 0x97417447fd84ba) (w 0x20062ff83468fff 0x9b2401c2ff092d 0x1c32402c55b0562 0x14b2403c16b02da))) (q (q (w 0x14a404c5110496 0x77414380190126 0x224191401983b6 0xe3c1de4093864e) (w 0x4fc20f84569017 0xc7c26a831a901b 0x204631e859e901f 0x204e06a831907a1)) (q (w 0x87e04e821f0101 0x2056130824d0101 0x12ac40bc53f0b11 0x14340dd84ac9033) (w 0x11c180833a9037 0x207e23f848e903b 0xb4a410c24b0101 0x5e42364823828e)))) (q (q (q (w 0x34404048258b32 0x20a61cf83ca904f 0x120c25544438886 0x34c1e7482b8a0e) (w 0x20be1838492905b 0xbfc418c4cd0925 0xc141d4483388fa 0x167431d85c0906b)) (q (w 0x2022e0c0050172 0xb9a41bc139013a 0x20e60ba825b0512 0x20ee012802704dd) (w 0x12c241ec4cf03b5 0x11f42b48319099a 0x210606a827c907f 0x124a3d4c1650f51))) (q (q (w 0x4ec08948438606 0x8840c481f4908b 0x68c156826a8313 0x211e03082048347) (w 0x169e1a385a70c05 0xc1424a46038c32 0x212e0d982789093 0x1242426c0f103b1)) (q (w 0x15443b4484f899e 0x214e06a827a90a3 0xf42422c0af1089 0x18041a3485581aa) (w 0x21662aa86fe90af 0x1e4242dc0d904f9 0xa6c3b8485d8536 0x2186265849090bf)))))) (q (q (q (q (q (w 0x218e17d84d7091d 0x44a432c0d501f9 0x11c424e4867827e 0x16de2db807090d3) (w 0x91612a82450101 0x9b2435c3110941 0x74a436c0c10ac2 0x2f43c3486f833e)) (q (w 0xcc4374871817e 0x11dc23c878290df 0x21d6028833a90e7 0x1f5243bc5450969) (w 0x1f5613e827b044e 0xa0243cc3750651 0xd1a43dc27b03ae 0xe64207487d8c0e))) (q (q (w 0x115a43fc3af0762 0x22061e883d3073e 0x12aa3e9c2830fa5 0x16c2441c5630a1a) (w 0x2ec1df45b18c72 0x221e02881e0910b 0xeea2f9c6390be5 0x167400248898a66)) (q (w 0x5a408e488b8c76 0x10c41dd488d80b2 0x11fc28b488f8722 0x124437d489188fa) (w 0xb9a449c5390ace 0x225e141889584ba 0xba244cc47d1105 0xe3c1df489b84b6)))) (q (q (q (w 0x1ffe14487fe913b 0x136444fc47f0921 0x163c29b858c9143 0x163e02580a08b1b) (w 0x228e16282c70101 0x1a023e8c25b0fa1 0x11342c648a5832e 0x1e9c36048a78fda)) (q (w 0x132425f86ce8f4f 0x15042c347a78f4e 0x22ae0cb86cc9153 0xa643b848ad8336) (w 0x1b143a3858d115f 0x22c61b8836f0de6 0x22ce15e82bb0101 0x9fe14c80bb04fd))) (q (q (w 0x214245ac0bb0779 0x13f42bd48518a9e 0x9e406887ea916f 0x33c1e747eb84f6) (w 0x22ee31684fa9173 0xb9245ec1f109e5 0xa6417248bf828e 0xc36175830c9183)) (q (w 0x1e72461c59905d1 0x155437b479d870e 0x66437248c58aa6 0xf9c1f58694918f) (w 0x21662a788589193 0x128240cc50d1031 0x18cc2dd48cb8772 0x15a418c83d28b77))))) (q (q (q (q (w 0xf3429d83d2919b 0xdbc1b5846a879b 0x16d431d85d287a7 0x55e03881570ba7) (w 0x149a2e9c5d300e1 0x1eea467c5950a1a 0x3e2468c43b0872 0xa3c17448d3908a)) (q (w 0x9841c4852a91ab 0x1a040cc869691af 0x236e028810091b3 0xa0246ec0d50799) (w 0xb4017867d0ace 0x15b406d827a91bf 0x17b431985d891c3 0x17fc31e862e8bb3))) (q (q (w 0x15f22f6c3470a06 0x168c2e745ff885e 0x49c2d1c107000a 0xa4c14a81830156) (w 0x1554214862f84da 0x1e76026879c91c7 0x13b4472c107052d 0x10a43178347055e)) (q (w 0x173c2d585f10c0e 0x61400285a10c72 0x91c04045a1816a 0x168429a45ab84b2) (w 0x194c2d0c555074a 0x147c2c646078e0a 0x1baa28fc44d08d2 0xfec23146078c0e)))) (q (q (q (w 0x239e22483830c5f 0x14aa474c0b70d0d 0xb2c2c9878f0b0a 0x161603b80750712) (w 0x13b410988730bd9 0xe9414985350af6 0x228c389854f016a 0x1c1c38286530b0a)) (q (w 0x10ac38686070caa 0x1e0a276c4290532 0x161629a818509ca 0x15242a084a90501) (w 0xff422487cb079a 0x1c4c385871101aa 0x15342a785530aa2 0x2d41d285848953))) (q (q (w 0x18ac27d45858852 0x17f61a385fd0c76 0x12a438286530b09 0x1c3430384ed0953) (w 0x18ec2ed44ed8856 0x1676002819d0b3a 0x13b421588070d45 0x176e06c827a89db)) (q (w 0x23a2475c53f0959 0x153c2c244ed89da 0x23be16385aa91db 0x1c1432988ed0e25) (w 0x181c32a870711de 0x12040c644ed89da 0x23c62c987ee91df 0x10ac38684a911d1))))))) (q (q (q (q (q (q (w 0x1f5a254c4ed0c0e 0x168437c409d813a 0x13b6215866f0e7a 0x462303c2f50645) (w 0x23a614c87d78f6a 0x189a479c1f10401 0xd1c23d86010c72 0xb942cc84ec8c03)) (q (w 0x22ca47ac4a911d2 0x23d414282df111a 0xd842d0488d8952 0x23b43a548f58cc2) (w 0x1bcc14282df057e 0x22341b0866111ea 0x10c0ec488d8952 0x23de2cc82e491eb))) (q (q (w 0xa642aa883b11c5 0x167e2cf800491c7 0x13b425488e311ed 0x13b405b868489db) (w 0x2dc34a44ed911a 0x472471c88d0856 0x166417288b300b2 0x13b627684a911c6)) (q (w 0x223427680b70d1d 0x22362cc87ee89db 0x204600288110b8d 0x21d22ddc5bb00e1) (w 0xc6425548758632 0xa1433f48e38ad2 0xafc2cb82e7016e 0x10ac35086b70d62)))) (q (q (q (w 0x190c35485a111da 0x23ee224846691f3 0xb9a47ec471093d 0x20247fc2bf0b2a) (w 0x13b447c4901870a 0xdbc40644a98952 0xc76176831c89db 0xc6a28bc3710a2d)) (q (w 0xbb418f431b85da 0x11561b78454863f 0xc2a22cc36f08b1 0xdbc22b430b85d6) (w 0x72601781c888af 0x71a0e2c02f0389 0x8843cd41c7805e 0x37e01680de8f37))) (q (q (w 0x372070c02d01c1 0xdac1c540dd805a 0x14e01580528717 0xc2202ac02b00a9) (w 0xdbc41b430985d6 0x87e1b8821e901b 0x32241bc3711121 0x9406540c9804a)) (q (w 0xdde1b183768197 0xc52189c0290625 0xa418b43158052 0xf6011803c862f) (w 0x10fa01fc023007d 0xd9c21e443f86ce 0x11061b38440887b 0x1412281c3690a05))))) (q (q (q (q (w 0x9c0d7450586d2 0x31e01280c6835f 0x1dd20d6c0270359 0x13643f44775898a) (w 0x203e176880e8fd3 0x223240ec4051039 0xa243d2488d82f2 0x17b61b485ec8f4b)) (q (w 0x21c22b0c5610edd 0xa1c3f5476f804a 0x16962d280048fd7 0x1c2002c5a90009) (w 0x16d403845a98b72 0x1c62de80708b6b 0xe5a1a3c605068d 0x18341cb45b98c22))) (q (q (w 0x181630983968b7b 0x11ea1cbc60f072d 0x18a423d460d8c4e 0x179631d85e488f7) (w 0x16f22dac63b0b69 0x18f42e145bd8c76 0x167e31e859e8b87 0x17e2307c63d1001)) (q (w 0x18e42e245f98c72 0x172631c85c88b8b 0x17822eec6390bb9 0x18e41cb45e18c72) (w 0x183631c860c872f 0x122d2c6330b49 0x188c03840058c46 0xd1e311834680e3)))) (q (q (q (w 0x178a2e8c5f10ba1 0xbc400b45e38be2 0xbae175801685e3 0x5a1a5c34b002d) (w 0xbb400b42ef85de 0xd561aa801685db 0x5a2f8c657002d 0x1c5400b46118e2e)) (q (w 0x188e36b80168c27 0x5a313c6bf002d 0x1c7c00b46298e46 0x18e635280168c67) (w 0x5a31dc721002d 0x1c0400b463d8e36 0x1a9637680168caf 0x5a344c689002d))) (q (q (w 0x4c1ac40178e3a 0x2e00583588027 0xd6200ac01506b1 0xd9418943598cb2) (w 0xc561b283148627 0xc7218bc365062d 0xdb418d431d86da 0xc7e1b6831e8637)) (q (w 0xbb232cc02f0f35 0x842f842ed8062 0x184633186108be3 0x203a1acc66506b1) (w 0x1974309466586da 0x188e32686228c27 0x18a2313c6490c4d 0x19d431946298cfa)))))) (q (q (q (q (q (w 0x18e632286388c67 0x18f231dc6790c75 0x19a438c463d8cda 0x193632a86568c8b) (w 0x1a2232bc6510d49 0x19c400b46698c82 0x1a261608792802f 0xeba352c01d00c5)) (q (w 0x4c32246bf85d6 0x12bc29c84b28daf 0x1bb60cc86b2895f 0xfe407047018d3a) (w 0xeba38ac10101ee 0xe1c050471786be 0x11fc2a540a1809a 0xf3c2b4831c8e33))) (q (q (w 0xfb4345471b879a 0xfcc396471d87e2 0x1a4a38fc71d0d2a 0x1a2a390c3e107e6) (w 0x1cca390c7210f5e 0x1d72391c69b07e6 0x19a23c9c76307be 0x1d8a3cdc01707e2)) (q (w 0x18f23d7c69b07e2 0x1cfa400c66907ca 0x23da407c72707da 0xa2416f487184ae) (w 0x18443c34891849e 0x22c2d6862491ef 0xb440928413087a 0x3ea312c57d05a6)))) (q (q (q (w 0x9bc05d80f903ae 0x164c29741d7833e 0x164c23648f98712 0x19bc3c349038712) (w 0x15041d549058e7a 0x4ec05780e0920f 0x158c28984aa815f 0x24262ad826a8277)) (q (w 0x16fe1b285bf062d 0x10f2485c5cf020d 0x5436b443d8c42 0x5400986388daf) (w 0x243e11a82d0921b 0x244600285e703d5 0x2c326491389d6 0xf5248ac0150026))) (q (q (w 0x11c4250487790ee 0x16a42fc8314922f 0x1fce2ac87f2862b 0x5400580130cad) (w 0xa843f949198de6 0xaa415585a89237 0x231e0cb88c6923b 0x2452486c00b1219)) (q (w 0xaf412249158e0e 0x1b5a48fc2e905c6 0xbec41846d78016 0x248615a857c9063) (w 0x2c00a80130c4d 0x248e150857c8c4f 0x2482313c6c50c4d 0xd9c2bc4921886e))))) (q (q (q (q (w 0x174c0ad492586d2 0x48c092857c924f 0x204640880ca9253 0x24ae119829d05a1) (w 0x524496c29f05a5 0x171c2e68106925f 0x11822e3c0ab0196 0x152a498c36306ce)) (q (w 0x3ba499c2ef05e2 0xb52011c0250046 0x154c405493582a6 0x24e61be8468926f) (w 0x9b236bc7370dad 0x6040e9493b855e 0x1e3c451858c927b 0x120424a493f8892))) (q (q (w 0x250e0a785a89283 0x147e172851f1029 0x152a4a2c18f0f09 0xfec233439f873e) (w 0x1b6c32587ba928f 0x252e41d864e9293 0xa524a6c03b0651 0x180c216494f824e)) (q (w 0x25461f987288c07 0x15ea4a9c03b064d 0x1d9a4aac54f0542 0xb524abc75f0b26) (w 0x1eea4acc23b029e 0xac42bd495b8cde 0x17bc120893c92bb 0x24f62db80710b3e)))) (q (q (q (w 0x16dc4afc1910b3d 0x8ec119892f12c3 0x258e0a982d50166 0x164c3aa84e312a9) (w 0x1cd433389630e9e 0x1dfc219860492c7 0x2cc0c885790a6a 0x1d542a784e309ca)) (q (w 0x1c242cc85950e9e 0x258e333834512c6 0x25642db80b312bd 0x7aa4b2c92b125e) (w 0x105c14b82950422 0x143c285e710ae 0x160cb80b30322 0x2dc333873512c6))) (q (q (w 0x24a411d87ba8423 0x255416982d109c6 0x164c34d854f0542 0x24ac21584290d2a) (w 0x179e343868d0c7e 0x1a5447685970d35 0x18fc34685e70856 0x12b2108c2110d22)) (q (w 0x179e2b584850382 0x255611982a905a1 0x74a4b1c2351269 0x95c254496784d2) (w 0x251e224894692d3 0x1e1249fc50d127d 0x161a23ac85708ea 0x12824b5c5090ade)))))))) (q (q (q (q (q (q (q (w 0x2fc49d496d8a66 0x25be10785ec9277 0x15f208fc11f0529 0xa643cc49718826) (w 0x139c27b82930dbe 0xa7c08f82d292e7 0x25d62a787bc823f 0x199c39a89650e11)) (q (w 0x25cc0024977816e 0x25dc05b86670e6a 0x24fc34c40058422 0x154434d86850d26) (w 0x1a5447685a10aa6 0x1a34347842b0b0a 0x1432086910c7e 0x9543c540058422))) (q (q (w 0xe0c1fd846c8423 0x9563b187330eba 0x15e22c2c73d12b5 0x65c36f45a189fa) (w 0x24fe15887f291db 0x1f82274c4e90a69 0x21f24adc0d90742 0xa5427381070ba2)) (q (w 0xa5405589738526 0x1564219857892ef 0xa9c2ad857c92f3 0x25f622487ac92f7) (w 0x25fe12c83810a55 0x2606131826505d5 0x1e0a4c1c3730a51 0x209a4c2c3910726)))) (q (q (q (w 0x22cc13c827b0386 0x11344804827850a 0x712480c46708da 0x15241d5418b8316) (w 0x9b24c4c403130f 0x97c410498b854e 0x167c2fb83129043 0x4b42e580c8931b)) (q (w 0x326137826b0b4a 0xa944c7c14d05a5 0x2ec217871a9323 0x265623e84b09327) (w 0x127244dc16f1135 0x6c07e49978622 0x14cc24e401b875a 0x266e1cc83a89333))) (q (q (w 0x23824cec38f0775 0xf4444085490286 0x10bc2304881879a 0x164c40b84b491c3) (w 0x31a40bc5630a1a 0x67c25140c7814a 0xb4c13f80ee933f 0x268617f83b084ff)) (q (w 0x268e2db80b30b3d 0x10c621a84310f75 0xb524d2c14701ed 0x1eea4d3c23b02aa) (w 0xb544c882a302aa 0x109c42b49a985a2 0x26b615389089357 0x9ba4b3c96701dd))))) (q (q (q (q (w 0x183a4d7c55f0182 0xc441e049b1884e 0x21f427b823e9367 0x16b42da85e9084e) (w 0x149a2f4c2a3054a 0x147445349b584a6 0xeea453c261102a 0x113404049b78622)) (q (w 0x26e6295858d0712 0x11824ddc96d0775 0x1622044c089010a 0x14342b185870286) (w 0x11242c98586937b 0x22662658898937f 0x1df24e0c46f0929 0x11f4248477d82d6))) (q (q (w 0x27160af80809387 0x12b24e3c253108d 0x27124e4c5070906 0x6543c249c582de) (w 0x83c105849e9397 0x3f409a8820939b 0xa1c0dd81e10202 0x40409a80fc939f)) (q (w 0x1f8e14387e293a3 0x274e28a82c10b11 0x209a4eac5090fb5 0x158c4e948278ad6) (w 0x15b41fc87b693a7 0x3343df49d781aa 0x11ce23984748f7f 0xf5223ac1970d75)))) (q (q (q (w 0xdbc1b885651152 0x15941cf48a986da 0xc64259439f8ae2 0x9da259c56909aa) (w 0x1aac48642778fb2 0x1f66132885a8d57 0x9f242dc26305d9 0x162a486c2630382)) (q (w 0xec24ecc4450ae2 0xcbc25a49db880a 0x17c08b432f895a 0x60c104878680bf) (w 0x27760aa82cf0526 0x78a4efc04f03c5 0x35c13d49e180a2 0xdc41b7858693c7))) (q (q (w 0x22cc4f1808093cb 0x11bc29a49e384ca 0xb04288858893cf 0x27ae18c833a93d3) (w 0x15ea4f6c04903c5 0x27be2ab82a90a02 0x27c602483030671 0xeba4b6c96d077d)) (q (w 0x27d641789f38a8a 0x9e2425c2631095 0x9f24fbc1b7058a 0x27d24fcc02d005e) (w 0xb044e249f5860e 0xf524fdc2e905c2 0x50413c49fd8286 0xdd4195414184fa)))))) (q (q (q (q (q (w 0x280627a89aa93ff 0x21ae25d847110d5 0xf52501c37508c1 0x245a502c3a101b2) (w 0x6d425644bb8976 0x9244e24917890a 0xc6a503c2e105c6 0x9240ed431b8062)) (q (w 0xbcc1914a09836e 0x265626789949417 0x226e503889b1165 0x265212dc25b13bd) (w 0x1242503c1bb0ad6 0x26641df4a0d8a72 0x283e29d83aa9333 0x1d2c00a80130c51))) (q (q (w 0x26be0d389ae9423 0x382509c09900a9 0x2c5084a1593a2 0x5542d44a118e96) (w 0x285e16882d5053a 0xc7a18ec0310639 0xc4332431f8062 0x1a961af86a48ccb)) (q (w 0x281209dc4830275 0x15b43ec4a058ada 0x283e2018a0e8fb3 0x24da2dfc0290b7d) (w 0x11f4418493787b6 0x218623e88609063 0x26fa42ac56d10a9 0x159c4fb49bf8aca)))) (q (q (q (w 0x27a62ca89e893ef 0x27c24f6c4db13d9 0x94447a49f189b6 0x20662b1881891eb) (w 0x204a504c2831411 0x27e43ea481387fe 0x229e29088a68fab 0x278a44dc2831135)) (q (w 0x15744cc49e3801a 0x23de2f888f69333 0x240250cc5590af1 0xd9c46843d387a6) (w 0x10c61b3843091a3 0x26e228fc5990a3d 0x134c4e749018b26 0xbc01884ae9373))) (q (q (w 0x204e2b68812939f 0x286e144804b01ed 0x1f7c17f84050f8d 0x287e2a2848e943b) (w 0x262a510c5110a4d 0x69c137498b8ab6 0x174c0ac4a238abe 0x2896142827a8ba7)) (q (w 0x12143ed89d30389 0x158c25784ab0a7e 0x274e0c88784838b 0x9e40c682230595) (w 0xe8445c42238282 0x13741c548b98892 0x1fb2513c52b0a4e 0x28a617482e304c2))))) (q (q (q (q (w 0x3ba515c0710c69 0x15e2516c151006a 0x812517c57d0432 0x57c40a4a3180ba) (w 0x27ee2ca89fb1452 0xa5a519c50d0b19 0x40c3698a3583fa 0x7941004a378232)) (q (w 0x40c51b8257052e 0x135c50f4a378232 0x1bea51cc3af10fe 0x13e41478a3b89b2) (w 0x65451d81da947b 0x173c4e987850d76 0x7941108297020e 0x1e144d541e58c9e))) (q (q (w 0x1b4c27b8a3b8326 0x109c49081e50402 0x1a14378864f0166 0x1be44fd86ff10b2) (w 0x27140af881502e6 0x28dc0b586510de6 0x8041128a2683cb 0x5bc4e2828f138e)) (q (w 0x1bcc328815f102a 0x79416d817302d6 0xe5c42b49c7946e 0x21cc4bc84f70a6a) (w 0x1bf421584270166 0x144428786ff10b2 0x193c51e852709fa 0x1b4c37c86850de2)))) (q (q (q (w 0x57c40a89c5138e 0x5cc0b586f30ca2 0x79651b81e505b6 0x24224e3c35b0761) (w 0x25403249098562 0x21e204ac1190236 0x14c413548798072 0x27ee2eb81588a63)) (q (w 0x1aaa513c1990ec9 0xd441a9834902d6 0x21de2b48876946f 0xb4205ec0bd04dd) (w 0x159c4f24a3d8532 0x8c411c85b6947f 0x8e43dd4a418c1e 0x1d2c44c87469487))) (q (q (w 0x29161b6854f0aa2 0x1eb2523c0a504dd 0x292639d87370ada 0x2422525c2bf0b19) (w 0xdc45254a4d834e 0x24243a54a4f86de 0x29463a381a71162 0x9ac29f819f0969)) (q (w 0x14fc13a84b494a7 0x1cec2c68a3f1152 0x154c3a587470de6 0x15342a785510aaa) (w 0x22a61b6836f06e2 0x275c51fc42b0e6d 0xb7a52ac73f06da 0x1cec3f98299146e))))))) (q (q (q (q (q (q (w 0x14842ca874b14aa 0xb8a290c73f050a 0xa143f98299146e 0x28de527874b0e7e) (w 0x148451b8a550e75 0x16640bc84688a43 0x14861b5836f0a42 0x95c51bc1970db9)) (q (w 0xdc42cc852b149f 0xfac5244a5586d6 0xdb41b783d707ca 0x24f422f8a2e9493) (w 0x16543a5854f032e 0x52c0598a4f0a56 0x1c9c01d8a2d01de 0x1eb41ea83f70176))) (q (q (w 0xdac1b783710732 0x1c1c330836d06c2 0x1cfc51f856d1492 0x1c1c290868f14aa) (w 0x1654525414b896e 0x26aa49ec36f06e2 0x2cc2718a3f93a6 0x24f43a584330af2)) (q (w 0x1cfc0a5873b0aa6 0xd84290868f14aa 0x1d1a0a5c7070cc2 0x67c05d873b10ee) (w 0x242440287f30ee2 0xdb41b783710562 0x279414c8a528a43 0x16542c688b10ac6)))) (q (q (q (w 0xdbc1b885210e96 0x1bcc2aa81cb06da 0x2942290c14b0e0e 0x166437981cb0996) (w 0x21dc27c874290ef 0x166429582570dba 0xdc40a585210e7e 0x1e0a0a5c70706d6)) (q (w 0x13d429a81950152 0x11c42a8866106c2 0x166439f8521884e 0x9743a187470a56) (w 0x52c36284d909a6 0x52e1b583710e0e 0x28f243bc1550b59 0x14ac2c688b1845a))) (q (q (w 0xdac1b783710b26 0x1c9c4cb8746927b 0x13d43a184d70996 0x279625b84e509c6) (w 0x153c45485930e95 0x24a404587ba9153 0xb4c271820f0826 0xa9c3dc857d0af6)) (q (w 0x19841b0893d0e96 0x134c0cc86c48f73 0x154452287470e86 0x29160cc8742947b) (w 0xec13f4a498996 0x15b4347829102a6 0x67c0d386f313ae 0x138c4f2849f0e76))))) (q (q (q (q (w 0x137c24485fd09ca 0xdb41b08727101e 0x1cfc51e82cd096e 0x291213fc7470396) (w 0x109c524827f09ae 0x52c39f842b0e6e 0x1d0c290874684ff 0x9fc36284d909a6)) (q (w 0xa643c8427f8e7e 0x9fe0fb827e8a43 0x13944f285bd0a69 0x2cc21686030c2a) (w 0x279430145bd86c2 0x16f434789d70e76 0xdb61d1836d06c2 0x116c1b684131245))) (q (q (w 0x24f43a587b90de6 0x215c4e585fc86db 0xff439d89e50b7b 0x1aac347816d08ca) (w 0x1cdc05a80b70852 0xdac1b7834906da 0x19841b0835106a6 0x52c13f88a903ee)) (q (w 0x13640cb86c48297 0x52c36e84f90e86 0x9fe2b688528297 0x1aaa1b6c2a105a1) (w 0x28d40a381030232 0x94c38386dd05aa 0xd441a9834904ba 0x28dc362436f845a)))) (q (q (q (w 0x44c05189d28c2b 0x51c0a68119142e 0x185412b870705aa 0x1fc1a983490d56) (w 0x8b4330836106a2 0x1fe1b786c50e7e 0x14a21a4c0cd04f9 0x52c1b5837100fe)) (q (w 0x1d2c116836c80ff 0x166438385290b26 0x1fc1b8836b0a4a 0x2ec1e0407f8296) (w 0xd461ce82ee8297 0xd4e142816b05bd 0x12a21b0c1810f0d 0x2cc3bf436b849e))) (q (q (w 0xdc60b5889086df 0xb42189c5f90625 0xa8416945f98536 0x8c40880ee8c2b) (w 0x123c179832a8cc3 0x1a3e1fb876a891f 0x78220ec41d0a95 0x270a362c09b013e)) (q (w 0xbf44f546dd899e 0x1fc3bb42fd8092 0x20603f80808de7 0x1e5a344c07f0d11) (w 0x1fc3d4470780fe 0x1cde03f88148e4f 0x16aa39dc07f0fa9 0x1fc3f545ab80fe)))))) (q (q (q (q (q (w 0x1d0e03f87ec8e7f 0x2723a3c07f1145 0x1fc459409d80fe 0x5603f80148e97) (w 0x4a122c07f0489 0x1fc005401380fe 0x1dde03f891e8017 0x208228fc07f0a3d)) (q (w 0x1fc413478780fe 0x1ea603f89c48f2f 0x26e23dcc07f1201 0x1fc45347d580fe) (w 0x1fb603f88808fd7 0x278a407c07f1135 0x1fc514481580fe 0x1fe03f87d09043))) (q (q (w 0x1242347c3990d1d 0x104c22047d18a7e 0x22b446386b8904f 0x1abc2ae86b490a7) (w 0x224628684ac9103 0x226e0cf829904ed 0x3ba451c29905a5 0x6643a848a7825a)) (q (w 0x1d3a459c6c71153 0xbc13b48c7816e 0x2dc3844901805a 0xf4e37983d2923f) (w 0x202379c42b1165 0x1624229893d8a22 0xf424dcc7470b16 0x1d724e1c02d0062)))) (q (q (q (w 0x153c4e2c5530fee 0x279605b875493c7 0x1d524f1c54f13c6 0x1d741fb89eb8856) (w 0x268a514c54f0aa6 0x8cc51bc191025a 0x3bc16a895905a6 0x278c51487330076)) (q (w 0x38c3b187af02a6 0x153c38987490cf6 0xe641fa83aa8f5f 0x1ebc2a9875d13c7) (w 0x153c36889e50a9e 0x28a618d88988f5f 0x1544419868f0eb5 0xc1c1d74a3d8aa6))) (q (q (w 0x98c1328613148b 0x16fc1934a498dde 0xb4c07782f3025a 0xb5411d8233075e) (w 0x154c2a884c90076 0x292e00a86128b7f 0xebc18383050026 0x29242a5839f0ade)) (q (w 0xfc42aa854d0b7e 0x11f4514839902a6 0xe642df4a29947a 0x28f451487310eb6) (w 0xfc42a9855102a6 0x16fc43087108b7f 0x24122dfc5510f5e 0x47c4ac892b0322))))) (q (q (q (q (w 0x16fe2df870d0166 0xeaa482c1990eb1 0x2414514c39907ee 0x13444414a3d8aa6) (w 0x293e0cc872e9493 0x8c0778931146d 0xb5411d823305a6 0x54c51e8a4f0076)) (q (w 0x6643af4a3787e2 0x28de2df8a37147b 0x28dc527c1990e1d 0x218436745bf8b7e) (w 0x272c5004a378aa2 0x1b34529c0b314a3 0x1b0c32386cb146e 0xc6444c45bf8b7e))) (q (q (w 0x260c1944a378e9a 0x132401d82d5045a 0x132c51b830f0e52 0x2dc3a988990a1a) (w 0x154c2a885bf0f5e 0x16fc379815307e2 0x260e05b86c68de7 0x16fc48f85bf0de6)) (q (w 0x14922dfc5bf118e 0xc7a379c50d09a2 0x135c19b88331336 0x247e20082ff0706) (w 0x22643ad4a378e9a 0x28dc4824a558636 0x11243174a378aa6 0x18be2c98383146e)))) (q (q (q (w 0x154451bca551209 0x25fc36b4a578aa6 0x15bc2b887470dbe 0xc44df858d032e) (w 0x1d4c37a88990a1a 0x164c2aa855113c6 0x278c4544a598892 0x1ebc3178a5714b2)) (q (w 0x118a317c0b70b7e 0x15c43a3862706fe 0x14344df858d0ade 0xe641fa89c30b26) (w 0x1aec2a886cf0a9a 0x18bc36484490aaa 0x16fe2df87af0aa6 0x260a3d7c50d137d))) (q (q (w 0x7122dfc62f0b7e 0x165418c850d09a2 0x18be1828496838b 0x152c25687db0315) (w 0x165423e850d0996 0x12042a5418b93d2 0x29660cc876694af 0x153c52c886110a1)) (q (w 0x62e1cc818a94b7 0x18ea52ec5130fb5 0x297e00980150016 0x29862ca850d0fb5) (w 0x1534419818b14a9 0x62e2a985510b7e 0xbaa531c7990dcd 0xd64532c013002a))))))))) (q (q (q (q (q (q (q (q (w 0x21fc533c307060a 0x162c284844f0d1e 0x1d6c15f85950fb6 0x38c2a6818b0dfa) (w 0x15542a985510b7e 0x2984462418b94b6 0x7160e285be8fb7 0x794534ca610b7d)) (q (w 0x289c52d85550b7e 0x1a820c5c18b0aa2 0x62c52d855514d2 0x62e2a8818b0d6a) (w 0x62c3a98a610de9 0x296c2aa85510b7e 0x29a62a083ae8317 0x29ae2b7857114ce))) (q (q (w 0x2412536ca5b0316 0x7160e28a6f8aa6 0x29c626484c70e5d 0x95c539c3730a55) (w 0xec17986e50656 0x29a40cb85950a1a 0x7140cc8a710e5e 0x62c51e85bf07e2)) (q (w 0x29b45138a6d14b6 0x91442341c58aa2 0x65c00286df02be 0x1b5c15f86ad11be) (w 0x15bc2b881c50dea 0x38c52d818b0a86 0x2dc2aa85bf0a9e 0x4c00a863c8317)))) (q (q (q (w 0x129c14041c58016 0xd6c04087e701b6 0x1f6c3ad44a786fe 0x211e18383ac8fcf) (w 0xe1452dc1c30101 0x132c2474a6d907e 0x29b439984c90076 0x11b423383730896)) (q (w 0x214423e88590cfa 0x1c8c2a785530eba 0x166407181730d1e 0x153c2a9875d07ea) (w 0x153c4f2854f0d6e 0xde2247c18b0b7e 0x296c25a4a6d8802 0x11342c0837f0636))) (q (q (w 0x14fc233846d06f2 0x165c3fd87e686f3 0x62c24785530aa2 0x1e3c04047e78b7e) (w 0x231432884490e0e 0x1f9c15f82c30582 0x16fc0c5848f0b2e 0x100452a47e78aaa)) (q (w 0x103252dca670752 0x1abc0b9837910c6 0x165c071854d14b6 0x150429f85bf0316) (w 0x7142a8875b118a 0x123c3f385710ade 0x153c46288df0aa6 0x266a1bcc7e70a86))))) (q (q (q (q (w 0x11a252dc3f514ce 0x145446f84a70e0e 0x16343a986f50dae 0x2dc52d85970892) (w 0x15542a8854f0a9a 0x1f9c2b8856f0a86 0x16fc0c5848f06f2 0x1c1c1bf846886f3)) (q (w 0xb0432889190102 0xde42c182bf0586 0x15543f3856f0ae2 0x62c2df848f0b2e) (w 0xdfe2a78a5906f3 0x1ee2247c56f14b9 0x205c46f87eb0386 0x1f6c2a1850d1032))) (q (q (w 0x1abc0b98a6d0636 0x23143ad848f038a 0x165c2a689d90a9e 0x241a253c5530aa2) (w 0x165c25387fb07ea 0x1ee62248a32894f 0xdfc2cb837914de 0x2dc3a9818b0b7e)) (q (w 0x62c1bf8551094e 0x1e3c3a143798b7e 0x231432884490e0e 0xde415f82c10aaa) (w 0x16fc0c5837f0b2e 0x29a41ad852a8317 0x114c46f86270e6e 0x123c2c685430ae2)))) (q (q (q (w 0x1b1c2ca850d14c2 0x1b242a886cf016e 0x155435d82bf0aa6 0x153c0c586d10b7e) (w 0xde6132885a8317 0x20bc1bc87d10a95 0x62c0dd8995099e 0x1534428847d10b2)) (q (w 0x153c2a9875d0732 0x123e451828086ff 0xdfe2a7837f13d5 0x129e3a4867b14a5) (w 0x1d8c2a7837f0ece 0x113c502437f8a9e 0x189e53384928b7f 0x6dc04047078ae2))) (q (q (w 0x1fae27382968fcf 0x15141d5832d075d 0x143425784ad0636 0x153446281bb09a6) (w 0x2a3fdc37f0316 0x151c242893305fa 0x12c409d844f0b02 0x135425989c30796)) (q (w 0xe641fb895b0632 0xf1c24742fd8376 0xe642a681530756 0x7740198326878f) (w 0x13e43718253091a 0xf1c396875f098a 0x1c7c2a3847d061e 0x6ec17e84ad095e)))))) (q (q (q (q (q (w 0x134c3fd80e30a9a 0xbf61bf850d0316 0x2cc52886dd0df5 0xbf437c864f0de2) (w 0x1d6a17ec5550316 0xf1e2a985511452 0x299c246c56f0e31 0x994502844f075e)) (q (w 0x299a247c3990a9a 0x124c2a5839f09e2 0x6cc1318481031a 0x13644fa848f0c76) (w 0xc740598a510eca 0x1d143ad8399078e 0xbf437e86770ec2 0x15441bf818b0a9a))) (q (q (w 0x22420c6c5550aa6 0x6ec17ec4cf08fa 0xe7c529870e873f 0x194c38687110dd6) (w 0x15442aa818d0e0a 0x6361bf818b0a9a 0x29821cfc1bb03b5 0xa0c13c83c78a86)) (q (w 0x15340dd848f857e 0x79435044f18316 0x6341bf84f103cb 0x154c3ad44f18aaa) (w 0x97417047fb8aa2 0x1bf415f82830b2a 0x63427885510aaa 0x171a0c6c37f0316)))) (q (q (q (w 0x2dc37a4127824e 0x171e2aa818d09e3 0x2cc52882fd0ea1 0x6ec05b87350cce) (w 0x6341bf818b0a9a 0x2dc3a9437f8b8e 0x15440c6837f0b8f 0x12d20c6c18d118e)) (q (w 0x27121bfc5130906 0x154c3ae818d07ea 0x144e2a789e50a9e 0x26f43c088090101) (w 0x23ac4df48178706 0x14fc2c9881690b7 0x13542a689cf095a 0x143425748178a1a))) (q (q (w 0x23ae18d88c789a6 0x1fc42564817902e 0x6ec2a684d307ea 0x205c286818d0316) (w 0x144c0c581bb031a 0x12d433284ac902f 0x154c05b874c8ccb 0x216e269885a92b7)) (q (w 0x256a4a8c3eb12a1 0x15340c5818d10b6 0x205c0c581bb0a1a 0x278c462418b8a26) (w 0x205e286885a8a27 0x144e0c585130319 0x62c289855509e1 0x164c1c184628317))))) (q (q (q (q (w 0x15341fa87ad063a 0x63442887fb0892 0x62c2a885c70316 0x636271896e8317) (w 0x3da278c04501f9 0x6ec13b839f013a 0x20204ec045050e 0x5344ee404d809a)) (q (w 0x70c06880808a27 0x27e43a3827904f6 0x10602081008387 0x16322e3c0b512bd) (w 0xa6427e885b885e 0x257e0d981de92b7 0x25be4fc87470e7d 0x299a4e2c1c10961))) (q (q (w 0x27c29349dd8ae2 0x5a43ce4a338a4a 0x8ec50b479d84b2 0x2946495811f0b6e) (w 0x26e41c1817708d5 0xf3418e83cf0a82 0x26e606a83fd0892 0x1dca52ec5150cc9)) (q (w 0x160c1e747738f0e 0x160e2a1854104f6 0x2c00980150c65 0x29be05385c094db) (w 0x202538c1690101 0x271c1c54a758372 0x113c2c3478d8f1a 0x134c4da49c78ae2)))) (q (q (q (w 0x29de1b9832a936b 0x29e60ba81630101 0x1cdc2a180d10fc9 0x6ec13b4a7b94c2) (w 0xde413e4a7d850e 0x98c3144a7f8fda 0x2962540c7d904fa 0x27453f4a838a9e)) (q (w 0x21845414a7f89a6 0x134c04e8a809507 0x35433e82870376 0x2a0454186d09503) (w 0x62c34d88590a9a 0x21662a785530eba 0xde2540c42b0ec5 0x160c3db854b108e))) (q (q (w 0x155434288590a9a 0x154c349839908fa 0xc1c5344a838316 0xf2433482750b22) (w 0x132c44c85e7095a 0x153454180d90a1a 0x1a142a9869310b2 0x29a60c5847d0aaa)) (q (w 0x47c49585c70b6d 0xc3c34584c910f2 0x1434265889911c6 0x1a5453486911192) (w 0x1a4c31f868d10b2 0x29a623e818b0aa6 0x12b42c682750b05 0x14342658593137e))))))) (q (q (q (q (q (q (w 0x153423e8a690892 0x72c148868710b2 0x155434285530d26 0x72c0c588d90316) (w 0x154c21587568b07 0x29a604d8528937f 0x17042fe80a70fd5 0x64421387410ce6)) (q (w 0x28f40c581970332 0x2a160cc86fa9507 0x2942541c8611505 0x1d0433987850b3e) (w 0x28f405a81990322 0x21845278a8310c2 0x29540b688f0949f 0x154c35788590aa2))) (q (q (w 0x1eba478c553120a 0x354528c7cb0a82 0x2a0e42c88f10892 0x4ec50f82fb1231) (w 0xc6426684430796 0x15c400a4a1f8892 0x21243d78a878ade 0x22e41cc88470cae)) (q (w 0x155423e854d10b2 0xe9c18b83269173 0x4043bf80330bf6 0xfa4350816d016a) (w 0x1bbc26488b90dea 0x193c1458191143e 0x72c2a985511506 0x21642c18a4f11e2)))) (q (q (q (w 0x2a122fdc54d0aaa 0x160c2aa85fb1506 0x101452a4583949e 0x1a4c2a889bf0e9a) (w 0x21642c185530316 0x28da2fdc553120a 0x62c34985fb080e 0x160c42c85530aa2)) (q (w 0xc8c04983768bf7 0x17dc30583a7062e 0x10ac38443178b8e 0x1a2c2648316874f) (w 0xfd41fd863f0d22 0x17ec527845b07fa 0x15440c5858307ae 0x298434243178aa6))) (q (q (w 0x171e21586908b07 0x216418b85550b05 0x29ac42c45838316 0x23640c586950b8e) (w 0x160e0e5818b0b06 0x3ea2fbc3f90fed 0x21622fdc0d507f2 0x1aba305c3170fb6)) (q (w 0x7041a5855300be 0x714066884502ea 0x15c4512879704f2 0x153430585430ade) (w 0x160c14289010aa6 0x17e42c8317057e 0x17c06a83c71449 0xc5c42c854d057e))))) (q (q (q (q (w 0x15540f2405f8b06 0x17e02f81c1862e 0x24040bc8a7b05cd 0x1ee4349434b850a) (w 0x165c0e082bf0696 0x154c0c5831700be 0x29c289405f90b2 0xb4428982d28383)) (q (w 0x13543f14317816a 0x151c427434b80a2 0x275c00d82ec878f 0x1b8a00dc0d507f2) (w 0x1c3a388f50336 0x6ec42c80170ebe 0x1c02287728b07 0x1e5e14386450c17))) (q (q (w 0x182c2f88611062d 0xb1c14c85830f2e 0x193218bc28710b2 0xf1c00d83170c16) (w 0x27200dc54904c6 0xc5e326800709a6 0xd6c48c844f1051 0x135443a813b067a)) (q (w 0x4ee1ff831900a2 0x1a4c42c834b11d5 0x17c36481bb0316 0x10ac36345838aa6) (w 0x17c0c586810bee 0xc9c049803c8c17 0x29c0c185c08f2f 0x1b2a3dcc2950526)))) (q (q (q (w 0x182e2c1805f0c16 0xbf642c854d05f9 0xf262c883c90501 0x97c0fa80190405) (w 0xf243a38683058a 0x12b429f854709f2 0x12cc25789cf0bce 0x1a5c28684d31392)) (q (w 0x21640c5854d05fa 0x6630581bb0b06 0x1f6413e82c70035 0x6406a828714fa) (w 0x6ec2c188590a9a 0x182c0dd848f0c16 0x1aea00cc8590a9a 0x155400c805f0dba))) (q (q (w 0x1a843c685288037 0xfe428684d304a6 0x10ac27c86f50da6 0x1a1402f86bb0276) (w 0x153442c88c50316 0x4ee2aa80190df2 0x6409d801b0df5 0xff452840198aaa)) (q (w 0x1a0436480d50892 0x17c42c85530316 0x6ec40b401b8032 0x216400c801b0b06) (w 0x20b4040401b8a9a 0x1e042c68541044e 0x134c2c987af102e 0x4ee1fe84490a1a)))))) (q (q (q (q (q (w 0x231434286bb0ca2 0x216402f80190036 0x662aa818b0a9a 0xe644eb876b0639) (w 0x62c34c87fb07f2 0x15442aa80190dfa 0x17e21587528037 0x289c00c85510036)) (q (w 0x6e2a880190d9e 0xc7417ec05101f9 0xa1c06a83f913ae 0x1a6400d805f0793) (w 0x15442aa86fd0316 0x26e200dc0190ff6 0x11241e680310b26 0xff42aa86fd01aa))) (q (q (w 0x15340c586990ff6 0x154400d876110a2 0x12144e240198032 0x62e4a789768037) (w 0x36405884ed1409 0x5a439d448f8742 0x12ce1508294895b 0x12b2289c0b50a25)) (q (w 0x17b42bc44ad81e6 0x3d43b94583945e 0x12c42a3827d0282 0xa1c0dd856b09a6) (w 0x182e265801a8bcf 0xb423c6c56b1219 0x144e15086150a26 0x185414a81c105a1)))) (q (q (q (w 0x1cd433381c18542 0x1fee27185828fb7 0xa8430a845f0af9 0x66443087669053) (w 0x19aa416c8290da2 0x21160128029113a 0x263a18ac3650629 0x22c2e9484f8556)) (q (w 0x185408f885185a2 0x19bc39e80e30542 0x1d8c42cc6cb12aa 0x12d2416c82d10eb) (w 0x6640cf870f08fa 0xe6045803903a6 0x12d6416842b0e19 0xe245cc12d0fe5))) (q (q (w 0x28bc0ab40398b42 0x194c38280391252 0x170201cc4c90866 0x16ea2d0c3930322) (w 0x22e406385cb145e 0x11841ba85a1077a 0x1c2c38184330072 0x1c241fc84050636)) (q (w 0x15ac13380e3096a 0x1af41eb86530e0a 0xe6416870d0e26 0x8b41cfc4d3073d) (w 0x35453e829905a2 0x65453744b5850e 0x19ac3ac82a1052a 0x9e42a38664905b))))) (q (q (q (q (w 0x1fcc2bc829909fa 0x22e621981bb0ad6 0xe8c4ca891b1059 0x38c25a84090636) (w 0x20b61a581bb0ad6 0x12d42f3c31b0bcd 0xe41a5882d0cfa 0x27e40a08786896b)) (q (w 0xb4c02289a4905b 0x29f43c68299002e 0xa1c0dd80d50fb2 0x19c401c834b0bce) (w 0x1e3418b434b896a 0xa1c0dd80d50fb2 0x12d645c870a862f 0x1c4c01c8287062e))) (q (q (w 0x199201cc34b0e1a 0xac02643178456 0xd2e11c82d4809b 0x1ad42f3c3110d4d) (w 0xa8404582d09173 0x1854495811f0ba6 0x10ac3ed875491b3 0x16844db48eb87f2)) (q (w 0x86425148f18866 0x16ec11981a505a2 0x21e421a80c70b96 0x1ccc18883bb077e) (w 0x1d5426085a1080a 0x19ec3a487690eba 0x38c475842b1052 0x23ae1eb803904ce)))) (q (q (q (w 0xf044d585c9018d 0x10cc4bc831109fe 0xfe420286c90d82 0x1b0c427842b0d8e) (w 0x38c47586d10d9e 0x23ae01c83d704ce 0xb44169823b0ba5 0x21d64758874920b)) (q (w 0x101438588f10e05 0x1c44215870907f2 0x194c38986bd0e1a 0xe41eb80e310ea) (w 0x23ae1fc86ac90eb 0x20222fc45f05a5 0x11402582ef13fa 0x123c0d9822701ee))) (q (q (w 0x27e413d827d095a 0x12b606a856d050e 0xf54478c42f1245 0x15b418e84ad0a92) (w 0x24361d1840901aa 0x11407b81370595 0xc74247890d0c72 0x9f411381b30072)) (q (w 0x102406a856d04f6 0x4de43a82870746 0xa84113c9a505a5 0x18e448cc0450597) (w 0xa1c09b826504c6 0x24341d1840901aa 0x9da09bc03910ea 0x144a3f3c9010fce)))))))) (q (q (q (q (q (q (q (w 0xffc422892306ce 0x123a09bc3d7026e 0x574538448f84ca 0x12c0b480f68a27) (w 0x1afe17786be921b 0x18524a7c311064d 0x15242564977828e 0x7024c7c56d07aa)) (q (w 0x21d44c789a58cd6 0xd9c2178039063a 0x1aba4c7c9230866 0x248c4c7843311d6) (w 0x246c3a648eb826e 0x4dc47583ff080a 0xd9c21989a4826f 0x22e41e0474d9246))) (q (q (w 0x3543a648b98d5e 0x5740404137826e 0x114475c90d01ee 0x99432686a31237) (w 0x240413b827b036e 0x15b43ee857d0532 0x23aa4c7c875050e 0xa6413b81b70caa)) (q (w 0x1c2c20480510fe6 0x21d414383a3131e 0x67c4dd48eb826e 0xc443f9829904ee) (w 0x10143858703097e 0xf5c475870907f2 0xe43888875050e 0x226c25048eb826e)))) (q (q (q (w 0x226e1dd85330afa 0x23ae09b88eb0d45 0x1c0a4c7c9370e15 0x263c38484051366) (w 0x23ac05d80d50e16 0x4dc01c871107ae 0x152425686a291d7 0x3541ff831d07aa)) (q (w 0x10bc219870b0ada 0x21d401c813711d6 0x123c48c8016826f 0xc74143856d0fba) (w 0xa843dc44ad87fe 0x1ee61d1866f01c6 0x6b62cf85df0359 0xa642bb899f04ed))) (q (q (w 0x24663dc840891d7 0xa1c48c80510595 0x1e1c0ec42cb895a 0x14cc250819f095b) (w 0x1cb425f8311077e 0x24663ab83d70ce2 0xb4404582310ba5 0x27bc428498f85a6)) (q (w 0x1cf407182a10c2a 0x24dc21d870d0cde 0x1d5c48c84050e9e 0x2ec06a80d101ea) (w 0x1d8443a82870596 0x3d609b870d0072 0x1f9a09bc1b703b1 0x1f40a382cb9146))))) (q (q (q (q (w 0x18a4022891b01ee 0x1f7433e848f121a 0x1adc143856d01aa 0xb2a247c3ff063a) (w 0x243407b814702ba 0x1e1c0f142cb850e 0x344028828710a3 0x144165867d09ba)) (q (w 0x94404042cb8e26 0x1ada451c1d90486 0x123c1d184090596 0x3d4389803910ea) (w 0x17040c084a08597 0x2941df491990e6 0x38c48c89378726 0x12fc18887490cf6))) (q (q (w 0x1ccc48cc311111e 0xf5c1658755080a 0x21d4247875d0ed2 0x3d438987630072) (w 0x15241bc88548073 0xb2e47883ce81eb 0xb54247c08f08c1 0x213c27f87bb02aa)) (q (w 0xf7c21389ef0af2 0x135c50e48558866 0x1c2c21983bc90eb 0x29405487f70eda) (w 0xec438785c105fe 0xe407181910332 0x1af421587090ca6 0x26439d48299052)))) (q (q (q (w 0x15b406a80fd01f6 0x11e02383788133 0xcde17f84d7066d 0x26407e80470639) (w 0x11e2b680d50fda 0xde641488590e19 0x10ac3ed83990595 0x1d3401c856d01aa)) (q (w 0x1d360a5889a8597 0x1d323edc00b0611 0x7023a6c4bf0622 0x136c19d47ed8e8a) (w 0x214219dc05105fe 0x11a414c05109ba 0x35453f4047850e 0x21460dd856b050e))) (q (q (w 0x1f8a18bc485062d 0xa643f94859899e 0x3fc0b4815d0fce 0xf7c3a6870300a2) (w 0x12d244dc2870866 0x26041d644b590a2 0x2434022873b0a92 0x23c614380fd01f6)) (q (w 0x1444bbc9770201 0x3444148702933f 0x10cc1ef889b0e9a 0xa1c01c80470e16) (w 0x1a8c388865506f2 0xe41658655096a 0xbf2165c379050e 0x1d34405872d0176)))))) (q (q (q (q (q (w 0xa1c07e42fd850e 0x2342e489fa896b 0xcc19482d3018e 0xefc05d88eb096a) (w 0x38c39684bf0622 0x10ec1c7828704ce 0xb2c386874f05fa 0x25da17ec03906f2)) (q (w 0xbf43868051050e 0x11c16587570ec2 0x1c343dc803906f2 0x267c3b642fd8596) (w 0xa1c01c804705fa 0xbf6165870d06f2 0x12d602889d11051 0x1e3413e8265002d))) (q (q (w 0xc5c425478d8ad6 0x33406880170102 0xa1c022804b0f1a 0xc5e0dd856b0ce2) (w 0x214418b86710fa9 0xe416582fd0ce2 0x53449642cb86f2 0xc5e2b5860a85fb)) (q (w 0x2a021bcc92b12c1 0x182e16587550596 0x5a42dd82070101 0x31c07c85cb02ba) (w 0xeec1df84350176 0x19f401c80e30b42 0x19ec3a4860b0746 0x1adc16582670ec6)))) (q (q (q (w 0x275c3ae831110f2 0x182c399831d07da 0xb2c3b187690982 0x182c43a8a58818f) (w 0x31e06385a18596 0xbcc30580390761 0x172e2608311064e 0xcc2e585a10e65)) (q (w 0x1fdc3c9875d018e 0x1b4430580390ed2 0xc1c1a840c78596 0x19f418b83b10756) (w 0xb2c305831b14b2 0x268452c43178072 0x182c01c87f7062e 0xb2c36880c70596))) (q (q (w 0xc5e4d885b6818f 0x6042e0435189ee 0x246425a87328b43 0x1da4023875d0f26) (w 0x1d8c14383a30cfa 0xa1c33e8772808f 0x98c2428222896b 0x34425a80450c52)) (q (w 0x15ac0dd88f1019a 0x31c143867d008e 0x1adc16580390c16 0x22c24740398596) (w 0x31e49f870a808f 0xc2a111c41308e5 0x53443b42cb803a 0x12d60d388fc891f))))) (q (q (q (q (w 0x125a2e5c0d30799 0x117c4bd460b8606 0x264c2be445f854e 0x1384533477384da) (w 0xc444dd478d8736 0x21a21eec3dd0986 0x117c38447938972 0x117e01c842b0dea)) (q (w 0x26b44c580a50b41 0x1fec4bc45a19076 0x1bdc2198855084e 0x38c2d0864f0de2) (w 0x1fdc1fc85a18746 0xe42d0845f0072 0xfe406345a188be 0x31c3fb870a818f))) (q (q (w 0x1684375845f127e 0x4842e940c78072 0xb44169820b0116 0x1cf4071826d135a) (w 0x1be438682a70cde 0xd82063c039018e 0xb4c135808b0416 0x82e13680a505a2)) (q (w 0x264427b8a431351 0x264414d820a86c3 0x1d8c3a4867b08bf 0x31c38980390dfe) (w 0x264452089a88073 0xfc44648690818f 0x167c2d7803e8b43 0x67c01981dc807f)))) (q (q (q (w 0x138c21485848f73 0x6640cb85fc8b0b 0x1fee1cb85348fab 0x290a044c08901dd) (w 0x89428b480b89ee 0x12b60a084ac9053 0x14d200ec01d0611 0x25642c2483b830a)) (q (w 0xa842bd892f12aa 0x15d401c842b0d2a 0x24ec4b94585859a 0x22c107877890a3) (w 0x15ec49782d105a6 0x1a54150866f0e7a 0x15d416685850072 0x52440545858856))) (q (q (w 0x10a416882d30462 0xe434a866f0e7a 0x16142158575059a 0xf644db45858542) (w 0xff446e43d9871e 0x21a6025810090ab 0x13743c389df0101 0x35c08480b090ef)) (q (w 0x21dc0db81da81af 0x241244dc4dd0f0e 0x23264aa82d3024a 0x6ba475c03b03a5) (w 0x250a0c3c293030e 0x4942e948f18292 0xda41b38a1891fb 0x2c52549058e72))))))) (q (q (q (q (q (q (w 0x15b442049198026 0x2326464857c925b 0x10ec107880b0ef5 0x15f42bd82d105a6) (w 0x83c312443b8852 0x161422d843b05a2 0x36c040443b8af6 0x12c0ec40db805a)) (q (w 0xb2e1af82ca8c4b 0xdfa00dc56b0035 0x15944e3437f8ac6 0x168622d85a08ef7) (w 0x9b24a1c01904d5 0x166446b49558032 0x2126240884891af 0x21aa4b0c1751435))) (q (q (w 0xa418a486b8aba 0xf662ae83d8862b 0x208206bc26501ad 0x6413748218b2a) (w 0x205e2b2881692ef 0x25ba0e1c56b0385 0x3c451496f850e 0x12d625e84b49147)) (q (w 0x27225ec0071235 0x159409d409d800e 0xf762ae83dc8277 0x25ba256c9f90959) (w 0x157c25a491b8ace 0x88e1b38222896b 0x23f2405c2311015 0x23f616982d10116)))) (q (q (q (w 0x14fc2a188410cc9 0x19960dd856b050e 0x24ca0c3c1871211 0x18da420c00b002a) (w 0x13ac0c385030bc6 0x2424149857b042e 0xa401384a0830f 0x12fc25c872e8bc7)) (q (w 0xe6c53383b08c6f 0x25ee0c9878292df 0xeea4c5c3070761 0x264620983918722) (w 0x296a4c9c0b313a5 0x110e1cc84430e32 0x1c6627184770939 0xdda4cfc99311e1))) (q (q (w 0x16d62da83778c12 0x180a304c4f710f9 0x109c30449a589ee 0x636209818c9353) (w 0x1dba4d6c4e30bf9 0x9ac13681ab0352 0xe42c286909363 0x16162a78575059a)) (q (w 0x26ce00680070cd1 0x10ee2a788c90875 0x24a411f85d902b1 0xb44169820f0116) (w 0x153c27c85d98af6 0xa842c2845b0332 0x19cc3a0843a9373 0xa842c2845b1372))))) (q (q (q (q (w 0xa8422d88c88877 0x153c2c286670e6a 0x13e43a848c98876 0x153c2ec443b8876) (w 0xa842c2845b0876 0xbec24b443b9192 0x17660c9878485f7 0x24a40ac860f0ba9)) (q (w 0xb4416984f70472 0x161422d854f0852 0x566150854f124a 0x15ea2c2c54f1249) (w 0x153c21d8489135a 0x56415085850852 0x761af801c82b3 0x1eea0f3c1e70525))) (q (q (w 0x154c4ce45d58cd6 0x26b60a989309193 0x24f24dcc50d0b21 0x164c2c58589089a) (w 0xd944ce8738927b 0x175639c85d4933b 0x26724ddc4290f05 0x964297499d86ce)) (q (w 0x4c42043818702 0xa6c37c484186b2 0x271643686fc937f 0x10a423884770bf9) (w 0x16a44c98778938f 0x251e2c989469393 0x239a4efc3330a5d 0x13c19c48e78b26)))) (q (q (q (w 0x159c3a3893c8673 0x1d1c28a8588927b 0x14b228ac5670102 0x143426987870d8a) (w 0x240e481893c8d8b 0xf4a00fc043003d 0xfd44be40439012 0x25f60c0859c87a7)) (q (w 0x299a4fdc0b30bb1 0x14fc38349fd889e 0x28660ff89348e0f 0x1252463c1bb118d) (w 0xc1c0294a1b94ce 0x13643f48789092e 0x287e26e88028f13 0x13741c184010085))) (q (q (w 0x23ee1fa88fa8087 0x60c51bc4170b45 0x104c30f84409483 0x3a406580470b92) (w 0x3a613285da8197 0x180a1a8c92f06a1 0x116c27b8a35082e 0x172605b86df0e6a)) (q (w 0x1b7c2e48a190e9d 0x2cc51d45c9816e 0x29d440b45db89ee 0x118c09a831d0712) (w 0x270c1e988fb11ce 0x11241cc87cb0aca 0x8c416847cb87ea 0x1e5247dc2a3102f)))))) (q (q (q (q (q (w 0xc4437e47958536 0x1bec30188991322 0xc6c37784f709f2 0x1bdc35083e50086) (w 0x2dc3ca86510de2 0x21b2462c8c508b6 0x1b4c37089c38536 0x23162e487cb118a)) (q (w 0x1b8a50cc0a90a69 0x23143ca885d90ba 0xd2e0a7834a9477 0x8e4378864f06a1) (w 0xd4637c89350462 0x23164628a3b0da6 0x28ae1b48a2b0a09 0x23143ca859310b9))) (q (q (w 0x1b4c2c983508f2b 0x229a1a8c8c50f2a 0x12fc25041238246 0xe23cac5530622) (w 0x78a42ec17714f2 0x7ec3bc48a789b2 0xa4c08f82d10412 0xe741cd811283f7)) (q (w 0x23162b884248227 0x28ee03c80d705d5 0x18ca06ec13501b9 0x1b92521c63b0972) (w 0x152a525c4f509ee 0x12361d7848d13ba 0x29724eec29b121d 0x285407e4a4f8372)))) (q (q (q (w 0x29462698882942b 0x206e2b384d31035 0x16242a1814b0501 0x13642974a558ace) (w 0x228e0d988a294b7 0x134c448c5631121 0xa4c109857a94bb 0x122c50c42138566)) (q (w 0x10ac0ca85c10567 0x27cc24a4a6b8032 0xa54095857c94e3 0x1c642fe412b856a) (w 0x1c6621983c0856b 0x15f42bd818d05a1 0x29d6150818d8a9e 0x21b44cc895b0781))) (q (q (w 0x130c475495b8182 0x66c3e481e291d7 0xf0e1e1831a94f7 0x29fe01b815101dd) (w 0x9f23b9c2b10ee5 0x22162a4838d110a 0x4c17582ef0751 0x2a061ac80150016)) (q (w 0x299618082f914c9 0x15ec05281811225 0xac440289090526 0x29c48849138426) (w 0xa542bd84eb0306 0x14d2488c2130526 0x21e43dd4a83930a 0xe8406783d090f3))))) (q (q (q (q (w 0x219e20f886687a3 0x215a305c4db0c15 0x1764542c4f70852 0xa1c4324a89816a) (w 0x14d2432c05107f2 0x180c2458a8b882a 0x2dc546c01909ea 0x14426a81de951f)) (q (w 0x23261ed88c89523 0x14d2549c8610e1d 0x2a5e4e38a95874a 0x17f41f083111321) (w 0x14d422184e50e16 0x100c4c480a9120e 0x2a5c38485c1141e 0x1c3c00c86530e0a))) (q (q (w 0x1c44381831d0d0e 0xbfc54b87088887 0x1c4422184d7092e 0x1c3c00c87051526) (w 0x262605a89ba8887 0x6640cb81910885 0xc444f1870a8887 0x1e9c1f9803b064e)) (q (w 0xbcc17f87110e06 0x110c0e58a7110c2 0x2dc38481990e1e 0xe643b544438886) (w 0xf7c1f6870b0e06 0x139429a49bb87ae 0x1dfc3c18605141f 0xeac1fc86870166)))) (q (q (q (w 0x194c38283b30732 0xeaa549c3a30032 0x2cc20787830f1a 0x18023c6c2ff01c6) (w 0x24dc29a831109ca 0x1c2c3c685c10152 0x29c417f87031526 0x194c3828191084e)) (q (w 0x1c3c1d1870d0032 0x110c3868199074e 0xf9c4dd8708874f 0x1c3c221870d074e) (w 0x86443c43a78332 0x128c21a84770a62 0xc441ee8795111e 0x10d62648553034e))) (q (q (w 0x277a221c4d70fbd 0xcc61d583af0662 0x154425f831112b5 0x1d4c43a87308a63) (w 0x283a300c3e707da 0x1e3600c8989074a 0x138c04983b50af1 0x1dfc2fe85a90c0a)) (q (w 0x64054841513a6 0x22ea302c191032e 0x181429a84e50c1a 0xf5c3b4812b0426) (w 0xbfc1d5848d0e62 0x1d1433b878d0ea6 0x122429b85410a86 0x12541798191032e)))))))))) (q (w 0x181629f8a270032 0xe8c306c0b702b1 0x22340b9800490f3 0x15c43b488790e22) (w 0x95b8746 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,116558971207721),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(12,119),(13,1044962120432017571),(14,116561655931021),(15,882798445429096581),(17,48380659310599),(28,1144037463540572278),(30,1188972293469110281),(31,21762140645721505917902854),(32,7969822190145161535621),(33,633902377437109343760428540038),(35,436900846807425041),(38,905319193217540233),(41,900803498022609028),(42,900812294115631236),(47,126458065109089),(56,14942214005766452543494),(63,869292046204256390),(64,95668115996806),(68,29319919509874975954878481),(73,3837319124235667931153),(74,918828892520923268),(76,7969961814929763090585),(78,70126220757662196756037765),(80,7416383839136856023180),(87,117659959255191),(94,531454995149824019),(99,262472608100391522812574408710),(100,292179843205784462990648688646),(101,20937308540285988273832329817094242321),(107,945856537733341331),(109,968374536876777616),(110,963858841145106578),(111,963870386419859607),(112,963870386419851410),(116,9076766462650938220691),(122,7969961814379738636420),(137,117112149622939),(143,532511),(145,396351403905458184),(147,405371249087438871),(149,8523792415),(155,6789226074625692475528),(157,77077544409622788701364358),(160,9076626847213796245663),(165,5571448186699267104838),(171,193137990638882247014325813254),(172,954832945695694872),(195,4686004475557510045736),(196,15704875175),(197,49483258249239),(198,69825834000446),(209,64874877411369),(214,16322195845417702990692358),(215,10847144907794660253730),(216,8560081979954259320968),(224,572010484225024006),(225,77077544224957612397109392),(226,1053962173935091798),(227,1035923583082487970),(228,1035927981531652258),(235,65288230010875998232297527),(242,12953501750),(243,4161118243),(253,2877984843562014081030),(261,35666189663475123674660870),(264,106114483200145),(265,8523792431),(271,1076457628526428294),(273,454917994565484550),(275,6789090952340602101822),(290,869292046472691846),(298,77380624121970927688400968),(301,8560194579841554915473),(315,855785096552431766),(319,7932955736791659724953),(345,7919673363),(346,292185285143139413864898674732),(357,125357748953229),(373,887298196832829572),(374,109412279795844),(375,950348591616016516),(376,1022406185653944452),(381,127558718431433),(382,6510092319),(388,954875284611965060),(389,1026932878649892996),(390,1026937276964839556),(393,218258830065735),(394,3763460089245669244944),(395,32040113239444034498461702),(397,14362935495),(398,15436677319),(399,15436792007),(407,74357719596934553291792550),(408,1153038616689713328),(411,8449581680390435315910),(412,70125372288515545213771921),(413,69218973125754597615673497),(419,222658218901582),(420,74355727132375418844422291),(421,35737148006417),(424,9408659227293394673689),(425,7121298996998213705881),(426,986377388634980484),(428,128657491853447),(432,240187571330289942200987262982),(437,58337054131051668133552192),(438,8523358256),(439,224852409786374),(440,7121298991500185804953),(443,213311698903056),(444,23576451743878929753178118),(447,1148547113099509926),(448,1153049061714403473),(453,1008921229187940496),(456,4353854989794112364614),(459,14647120165776485146642),(463,1040432681274704041),(467,12885426217),(481,122610110759111),(483,127008962404521),(484,8486470664936549064857),(486,999917878962077846),(488,9076770979995400216723),(489,9408947486809692741830),(492,463922444504834121),(494,31133418946813199529615398),(526,9076816020391130185906),(536,32040113316027769225871366),(538,2089328376143321533751471418712070),(541,1026937271796375576),(542,14757827656764711682078),(543,12913288357932669026334),(544,12913288357382577635358),(545,125909249728713),(554,1008928926708973726),(555,1144037465621479582),(556,1144036915530088606),(559,4353868493444625129478),(569,3726688208735696994310),(570,100066832859181),(573,14905446649199623692322),(582,77078097829965448764604594),(583,123616244075262640916799494),(595,1143983581363445785),(596,6494033124651220770880),(598,74355727132375419045855368),(599,1071984270166769830),(601,8523358234),(602,495452590638030889),(605,4353895527687310065702),(606,55617007930405251917725829),(628,64878635999314),(630,139653010940059),(632,7969822195092963901573),(641,1648378493627318318),(642,1648386740300103726),(649,783714856385847430),(650,633902378359527602342855835782),(651,1144045712696983726),(655,9408852893623653761158),(656,105009870544921),(664,633902372935540777143270563865),(688,47833118335007),(705,4686004477759217975386),(706,1040463),(710,1153061708313116862),(711,62870636635070971071570060),(718,3689546995118029029382),(719,216056316706822),(720,116558433886297),(721,3320567072149536391174),(722,220454363217926),(723,220459195646030),(724,14610172612439680614406),(725,97318390186118),(726,15089787958356128956422),(728,3252489),(730,29017208394597102856044550),(731,14462598659850004201478),(732,14757800630218742456338),(733,14794640053176776130566),(734,3911115110476794707974),(735,9408825884121054503059),(736,378321062007554054),(737,3219733),(738,3252501),(739,116558433886232),(740,116559775801369),(741,8191327264457341788313),(742,3219739),(744,3350811),(745,237708063293524588112805756934),(746,64681442464497535822315536),(748,218256078159878),(749,436892047828525062),(750,3252517),(752,3252519),(753,531481937547378695),(754,3186987),(755,900805694293991495),(756,1967586869847709656661699355344902),(758,499957839600238638),(760,89070240825351),(761,3252549),(763,14430150809),(764,4362526768),(765,7933059319583089098905),(766,477436542123098156),(767,122604070289470),(768,8486533682340547010649),(769,477434343099891790),(770,1130529957287346217),(771,31435797948646749693878342),(772,224306412503085),(773,125907571646597),(774,116556756066369),(775,216061149134926),(776,89070240825423),(777,900808995714924616),(778,8523358240),(785,774708206148550700),(786,6789194545579406074001),(787,8634121187518869881045),(788,1144003375592931454),(791,127558718496973),(793,1026909785281298532),(795,125357748199527),(796,89070912028804),(797,1035916984536039526),(798,963859390498111574),(802,954852191243370580),(806,864780198695960640),(811,819744202422255670),(812,126456052408487),(816,1785064987129857170240829298720776),(818,9261337508719384404121),(820,729666712316706840),(836,77077581158982553905078406),(839,125908511531209),(850,108312365498509),(853,128657491853468),(863,959355790870757508),(866,5192928277777118418234261931958406),(875,1053962173800874068),(878,15504023721),(886,15302098985),(889,1153061707843240137),(896,15302197404),(899,9408970009756772901077),(906,527418074038609775691406917768),(907,117112082899085),(908,38387748641263419956707350),(909,67103352950441143751065734),(910,109961364119641),(911,123158725328985),(912,117661167190105),(913,1144024266716463193),(915,1013405584475758726),(923,106114751643782),(925,74355727132375418508853392),(927,609123930057148854766536884358),(929,1148524020670529670),(931,1148522920622030982),(933,869299743725060230),(934,3732416491514034475475223639154761),(949,1031443076219551945),(950,123159665246297),(951,23576082831517653192073232),(952,56629010030633),(953,534855084482621869633850753079),(954,900820541996081253),(955,77378373727311667429376134),(956,193133457167108237248782532614),(957,1153061708313092311),(958,9445602257235738861721),(959,224852409729030),(960,9445804950009054306449),(961,3911115110476123619334),(962,218255339962374),(963,97318121750662),(964,633894518976501434761027592344),(965,96768634364049),(966,46734478950406),(967,1153045214564450449),(968,53330676531225),(969,531485236082286662),(970,463924643527991334),(971,653663776060946523738429784088),(972,1153027620231028896),(973,8264871011734195830873),(974,905318643394617489),(975,8560230599291718385809),(976,1049448671051579432),(977,56628540129302),(978,9445602264932320272537),(979,126457260343401),(980,869290396399935622),(981,14497259667),(982,9076798002144061595846),(983,1148555359436939479),(984,140753059029137),(985,35667370430758769427669033),(986,1269822),(987,9076770979996407218326),(988,1044931881914916873),(989,32039854985027002564739078),(990,69826907979831),(991,64382716314359581811826824),(992,1153052362061389993),(993,959364587500781715),(994,954858789118541908),(995,124809067012292),(996,97318120980524),(997,9445881507353758179497),(998,1044958822098542768),(999,14698610901),(1000,16846225637),(1001,869295345141883030),(1002,58280156708905),(1003,10738704446),(1004,968375087236694163),(1005,8634058127776761315525),(1006,9076626847213192241302),(1007,1044961022799683785),(1008,8523368657784919367830),(1009,8560329682331811127432),(1010,9408668240540568117398),(1011,57430765657765662059315344),(1012,1031425481348817032),(1013,876570),(1014,8486074287140672905222),(1015,1153045213155164313),(1016,15235481813),(1017,69825498636350),(1018,8302007697010741919880),(1019,14497276117),(1020,1144019862763855927),(1021,119990241469755588321378322),(1022,869299194036560032),(1023,1153027618821636249),(1024,7895936130260004798553),(1025,127558718496969),(1026,8523276310),(1027,725165861937872960),(1028,9445881511201578803369),(1029,27203708926165571955048454),(1030,1004400035360940166),(1031,9445602261084029558918),(1032,25993897523213369436422150),(1033,8523364151435908800665),(1034,74356059178275094559613072),(1035,35738289037357),(1036,9445881511203122495678),(1037,1148544913740587177),(1038,8560248627436069265541),(1039,129208187396292),(1040,1148524020200898694),(1041,10805059646),(1042,1013428677374386329),(1043,1576329145188270110),(1044,1144045712696983723),(1045,1108014716520554694),(1046,74355727132375419582750886),(1047,1044961022799683717),(1048,127008962617545),(1049,127008962683081),(1050,1031443076219551949),(1051,1144045712361414830),(1052,9445602264932320223377),(1053,7919517731),(1054,8523427187535362990246),(1055,1040457422434017446),(1056,9224480051020600803506),(1057,1044961022799585413),(1058,963835197349601287),(1059,1031443076219551877),(1060,125908377247907),(1061,9076653869361651851427),(1062,55617081717386495095152791),(1063,69825498456095),(1064,35666632443879687859675154),(1065,15302230184),(1066,8302034750497363517593),(1067,217710416576590),(1068,8523427186985137283208),(1069,1153061708312854623),(1070,76773209737630265895862390),(1071,56629211357225),(1072,1892581),(1073,125909249663177),(1074,7933059328928938008729),(1075,14966546578),(1076,7969822195093433688209),(1077,463926292795432998),(1078,47832917008409),(1079,752176461297090601),(1080,1013416031782543520),(1081,3800475185030535200774),(1082,125908377215129),(1083,7416419875631530229894),(1084,8523522113),(1085,74355948493304303560343689),(1086,224307486343246),(1087,1008923427942727832),(1088,126458199769207),(1089,1148545463832297670),(1090,4989995228812229313033366214991942),(1091,70125113957525223174881433),(1092,4353877509441516658758),(1093,213857293451270),(1094,123708548587673),(1095,4353868500592994476102),(1096,1148545463832297638),(1097,1148553710235582518),(1098,9445602264933326987424),(1099,9445602264933259878560),(1100,140203236565190),(1101,7416419880579332554886),(1102,4353827965997123420182),(1103,15772483813),(1104,15772459177),(1105,55617339989819574940057736),(1106,92369177649176),(1107,1031425481550143624),(1108,125358553333801),(1109,125355600674861),(1110,15302197293),(1111,105010273116201),(1112,12819243073),(1113,125358554021972),(1114,5571448186699267104850),(1115,131400163311678),(1116,569517102982024565017629360150),(1117,217710416658476),(1118,9224444022773874270371),(1119,1153027620231053345),(1120,1153027619291398207),(1121,1013416031379914912),(1122,1148539965468721306),(1123,1148544911861538985),(1124,51682885673030),(1125,292185285143130409415026720791),(1126,8523395679932774949014),(1127,1148545463832027312),(1128,38387305910397899165007878),(1129,8043753281628209881224),(1130,77378373718300619548393624),(1131,130856984780945),(1132,38386936898943136345292806),(1133,7969898764534040232089),(1134,8191327264457341984921),(1135,855784546460819582),(1136,1004356049123803168),(1137,8781695141208057897161),(1138,1270064575760547858),(1139,140202833797321),(1140,12819103901),(1141,3800358068347996520473),(1142,116559775957033),(1143,1031422182612582563),(1144,119686534126683053747281926),(1145,129204428841123),(1146,6789181034780523896965),(1147,401136703391026762768084779024),(1148,1148545463429234833),(1149,35737819275309),(1150,237713202408993703785947922438),(1151,9408708773487305949344),(1152,104465954168967),(1153,77078245385898140359721094),(1154,14362337359),(1155,16846094549),(1156,8523276326),(1157,1783474932475453458),(1158,6789163013784072274065),(1159,35738289020969),(1160,572022028023201798),(1161,572022027553439750),(1162,1053962173263904832),(1163,9076870068535265927331),(1164,1053962173263970376),(1165,9408663734191557648528),(1166,119688341966159519812812806),(1167,125909182619849),(1168,69826908004383),(1169,69826907979841),(1170,8523792463),(1171,237708063957665923211175526406),(1172,69826907480095),(1173,4362461225),(1174,7932928714643804045465),(1175,4362330137),(1176,53332220174368),(1177,75566940325728392431321220),(1178,53330676416537),(1179,531473140380385299),(1180,1153045214564819104),(1181,64874877280281),(1182,9408965501206054174854),(1183,69825498636343),(1184,15369535651),(1185,4161200166),(1186,1787953793829322758),(1187,1148541614467653792),(1188,51987721358521939121127440),(1189,12214779911),(1190,31435318297265438485454873),(1191,31435871735624143573909512),(1192,116561655046169),(1193,31435318265738591692202009),(1194,4161200150),(1195,1157550457016320096),(1196,35736879570961),(1197,5091454330944798483874233140813865),(1198,69826908110903),(1199,8560118013149324796040),(1200,869287647083937937),(1201,436884901003075609),(1202,351316507814469638),(1203,2109588495269298967992738181750792),(1204,7121222423157345525824),(1205,1153061708850094302),(1206,292185285143085369019565654038),(1207,1053968221383336147),(1208,69826907955262),(1209,405366851577823250),(1210,8523595831),(1211,3691298838),(1212,69826371133527),(1213,3911115110476861816838),(1214,3689546995118364573702),(1215,1153052360249286801),(1216,887309743919513732),(1217,116559507161113),(1218,3911101602428973498374),(1219,14497259699),(1221,125908578640005),(1222,3173164278886158188550),(1223,237708063994631475549702389766),(1224,531474789715075142),(1225,218255809781766),(1226,9076838541686392299686),(1227,35667370430758769427931209),(1228,33249297426088779860983830),(1229,118761685950660),(1230,963835197349601359),(1231,23576451766402976210690054),(1232,125908578640073),(1233,23575750736078931868385286),(1234,432395047888601133),(1235,53330676359185),(1236,224306882265133),(1237,217710416633934),(1238,436897547668693017),(1239,463918594066292761),(1240,35667112059225604308017168),(1241,89070643503128),(1242,1153052361994117289),(1243,35667112131297494145056841),(1244,9408965512754148131006),(1246,1153061709118496927),(1247,1008906378532102207),(1248,15369535587),(1249,47833118335001),(1250,8486321985119507169305),(1251,463925193149628460),(1252,193133457167108231750888849414),(1253,218259836256262),(1254,4353900032388126613551),(1255,130857454854279),(1256,972878685253345416),(1257,218255809724422),(1258,9445881521098995540151),(1259,968391031162069145),(1260,9445881518899301408958),(1261,117111478845593),(1262,35737819258921),(1264,8560194574893215719577),(1265,15101255893),(1266,139652204838937),(1267,15234678866),(1268,1148555360443310255),(1269,139652204839009),(1270,8449514110450958409861),(1271,69825901109295),(1272,8449545644995675234437),(1273,15235457220),(1274,127558718496901),(1275,9408668240540568248489),(1276,1107986675685277831),(1277,218256078217222),(1278,77077655108106030602166469),(1279,31435650374687562141933576),(1280,217710081089614),(1281,3579091737048036671505),(1282,999917328065290387),(1283,1040457421293019305),(1284,1044941228704391337),(1285,7268485587786690797638),(1286,16577790181),(1287,7919722578),(1288,1144042962843959422),(1289,900812295256481924),(1290,65289890294415920385376392),(1291,119687235161515096233197574),(1292,7919648787),(1293,1053968222054465749),(1294,1044961021927170201),(1295,125908377215145),(1296,1153061707910086831),(1297,56628540153878),(1298,74356059205296692592320662),(1299,126459138850857),(1300,14430150857),(1301,38085258972452033805811718),(1302,3579064689608527888401),(1303,69826907979823),(1304,96768634364037),(1305,140753462165649),(1306,368666),(1307,153138881817100294),(1308,1031447474265948312),(1309,63475874371180876157657220),(1310,125359358738473),(1311,3911146635673984974854),(1312,193671278463434758),(1313,8486529183691675041897),(1314,125908377288837),(1315,64874877337619),(1316,1148544913740734662),(1317,15302230123),(1318,69825901027369),(1319,77078097838972648086167721),(1320,1148544913740710057),(1321,454916893913063430),(1322,348491517697090588978451510142279854252102),(1323,9224480048271284650147),(1324,139653278580777),(1325,1153047412648313001),(1326,1148544913740472486),(1327,1053968771273293926),(1328,1148555359436677303),(1329,77379738826909366000336940),(1330,8634058128326315778182),(1331,1053968221517553861),(1332,1071984266475348105),(1333,55531846959110),(1334,1053967671761666148),(1335,378321062208929798),(1336,15369674948),(1337,140753461706833),(1338,8523661377),(1339,7711207445555250233352),(1340,869290396399902854),(1341,8560118005450528301120),(1342,8523251546599669833878),(1343,3579064707200713932817),(1344,1053962174069383372),(1345,35667222829775784551661574),(1346,217709007192109),(1347,140204578537635),(1348,46734479040518),(1349,7919648859),(1350,55531780341838),(1351,55531780292633),(1352,8523301086745326829721),(1354,7919648853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475566,get4 s2475566 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475566 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149443c85990e21 0x297c2b784ef0ed2 0x1ad43b0838312b6 0x289c43184b70856) (w 0x72c30287a70a7e 0x21e43ef875290f3 0x289c30284b70f4e 0x1f42302c53f0396)) (q (w 0x1f4630286cf09b2 0x25ca3efc11f0415 0xa5408f80ab082e 0x21e614d855504da) (w 0x6422f495b8e8a 0x994486891a88bf 0x246a4c4c287019a 0xa1c13181b30c4a))) (q (q (w 0x26ee25e863a8c4b 0xba417182bd00fd 0x297e2cc876093bf 0x230a549c1730d69) (w 0x100419b48c382e6 0x22fc2304a978706 0x163421783730a46 0x1ea428885270a56)) (q (w 0x19dc22f452385ca 0x66c3b248bf8e8a 0x29ac30087649533 0x18061f886990cee) (w 0x41c05c85c50b9d 0x139c29a82970152 0x109c0ff85fd09ca 0x1d1433b83a314d6)))) (q (q (q (w 0x7fe02f80e30032 0x7fa54dc2d3053e 0x11ea0ffca9b029a 0x2a4535853509ca) (w 0x171421580b90006 0x55414e8a1700e2 0x7fc16a82d1029a 0x38c00c87450cee)) (q (w 0x139411185fc829b 0x3bc06583b70a6a 0x109c4e48047010e 0xb54106892f0bb6) (w 0x1a640a980b305a6 0x1d1433b8601029a 0x1fb2065c8bf0032 0xde2065c0cb0cee))) (q (q (w 0x95c291414d934e 0x65c36741ff8b2a 0x1b9c1bcc25d0447 0x1c4433c81ff0a46) (w 0x214437e41ff8196 0x1d140ff8299057e 0x1ad406587110032 0x27ec42b41ff8166)) (q (w 0x19dc2bd84e30bfa 0x11ee21380190e8a 0xa3a291c0190ff5 0x8f41ea81cb0ada) (w 0xdc53f80910176 0x16cc2f585a900ae 0xe6418e87310a46 0x10dc22e875b0d1e))))) (q (q (q (q (w 0x15e44bc8207085e 0x139417081470f52 0x17f412b879909c6 0x11ec14c85db0dce) (w 0x19e433b81ff0ed2 0x2cc1d180190e8a 0x1ad434c83f1084e 0xde06587110eca)) (q (w 0x10dc29185cf11c9 0x1394273857912f2 0x1da42ed85fd09c6 0x1d1433b80370b2a) (w 0x109c05983a30032 0xde06587110d32 0x61c3ad83c90df9 0xa6434487690fe6))) (q (q (w 0x5ac00c867905ce 0x1c44144825d0396 0x138c2f640578196 0x1fcc4bc8219084e) (w 0x2442fb875a8123 0x15c2ca80918ed2 0x15e065871109b2 0x1b9c10887430f31)) (q (w 0x24433c8595032e 0xdc0b580570d9e 0x1ad43b280cb0e22 0x6cc0ed403780be) (w 0x17e02281e280af 0x19e4025874b06a5 0x246065871104ba 0x32c388825d06a5)))) (q (q (q (w 0x1d2c13a896083ff 0x19e404881e103fe 0x32c388828304ba 0x28143ee89ba8123) (w 0x1d6c217856d01aa 0xa6415d87f30afa 0xc741a982830032 0x23fc3b4809109ba)) (q (w 0x1c44141825d02d6 0x1a62048c6b50196 0x19dc04881ff94a6 0x61a048c0370e8a) (w 0x642ca87690562 0x1bf40e580cb0e22 0x9743be40918122 0x1ad404880cb0e22))) (q (q (w 0xdc3a2867703fe 0x2440cc86ce8123 0xa240f14037806e 0x1d1c425409180a2) (w 0x19e4022804b0c76 0xcea065c567050e 0x3cc3e941ff880a 0xa7418b40f394f2)) (q (w 0x99448d423d853e 0x9da065c04b0196 0x91406880f710de 0xc5e14282df045a) (w 0x5c649e81711205 0x1a6219dc03714bd 0x11ee3a98437816e 0x30413782ad035d)))))) (q (q (q (q (q (w 0x203c37e42ad90da 0x177c4f1875b055a 0x2cc35a81930b3e 0x6433c86770dce) (w 0x72c34c80370ec2 0xba2156c33b08f6 0x93c35a85b382e6 0xdc3b0833b055a)) (q (w 0xcee1508910855b 0x10c54687890ec9 0x1d1433c85930d6a 0x29d43b486e70746) (w 0x1c4423d80370ec2 0x97c47c4043855a 0x136453a8769127a 0xdc3b086790fa2))) (q (q (w 0x1bf40218a9908f7 0x10e156871112b6 0x65c37382570b65 0x1d842cc80430d9e) (w 0x1c42156c6b5006e 0x1d1433b82ad12ca 0x10e02186cf0d32 0xdc3b086790a3d)) (q (w 0xab601b87611526 0xa3c3e5886d0eb5 0xab414c82bf0dfa 0x10dc3a980430d32) (w 0xab601b87610b32 0x2712115c22b0a2d 0x147e14c86990576 0xd5c11588d70101)))) (q (q (q (w 0x1d8433c814308b2 0x1d6c28f82ad006e 0x1e3c3a589c48457 0x166433c875b0456) (w 0xa6434c80370ec2 0xa3c0e581868457 0x11b41c4874b0dfa 0x19e414c822b07ea)) (q (w 0xab43b480430032 0x1d8421b87530b32 0x1cdc172422b806e 0x19e41fa84670896) (w 0x1d8421b87530b32 0x298a1abc22b006e 0x138c281863113f6 0x6433b8a2f0af2))) (q (q (w 0xdc3b085990d32 0x298a281c2ad0ed2 0x1d142818439134a 0x10dc2cc82ad0ed2) (w 0x1d6c11580370ec2 0x974172422b86ae 0x1d84549822a855b 0x1d14546422b806e)) (q (w 0x1d921abc437006e 0xa34148835708f6 0x10e11587110086 0x240a115c2471441) (w 0x5b433c84030fa2 0x1bf401b87610086 0x2a243a9424792b6 0x1da43a28677048e))))) (q (q (q (q (w 0x91e54c86b514ea 0x1b3a1abc1950f19 0xd5c3a94437944e 0x2a0a23dc7450cee) (w 0x13d43ad81950916 0x19dc4ad86fd0792 0x11ec02180190e8a 0x1b9a1e4c489086e)) (q (w 0x1bf414382470fd2 0x10c1e4876512b6 0x32c53a8768848f 0x10c4ad86fd048e) (w 0x23640b887688197 0x1d1433c86770d6a 0x10c07180370ec2 0x1bf406586cf0c0a))) (q (q (w 0x6443c6417192b6 0x5c42018753048f 0x1d1433b80cb0d9e 0x32e02180370ec2) (w 0x1b9c1b582470d9d 0x1d1433c86771512 0x1d4c065871102f2 0x10c01b87610806)) (q (w 0x32c12b871082e3 0x32c1bc87108793 0x1da21bcc3c90dce 0x1d2c3a186fd030e) (w 0x72c14482e70532 0x1c440bc80190cf2 0xdc3b080430196 0x16641c48223030f)))) (q (q (q (w 0xde425486e7104a 0x10c38881790cf2 0x32c0b880370ec2 0xe2412e81868447) (w 0x1c442cc8171104a 0x10c01b87610196 0x3e41f088b4830f 0xeac02a875b071a)) (q (w 0x6643b2898b0bee 0x20941c482230ea6 0x5c4233842f0e62 0x1c440bc85990fde) (w 0x10c01b87610196 0xde00c81870d9e 0x18e2021c5ff0cf9 0x32e0078007001a))) (q (q (w 0x24d414e80471391 0x842ed811f0f22 0x7d410041718cc6 0x19542fe825709c2) (w 0x294c311842702e2 0xf5400b842f0bb6 0xe641eb83f51366 0xb400687b713ae)) (q (w 0x198c010800f000e 0x5c6328807b0062 0x5c40c3c0b70c89 0x7d6007800d000e) (w 0xa6415f804307a9 0xa1413e82770a92 0xbc01681f50c82 0x10e00c86510062))))))) (q (q (q (q (q (q (w 0x10ac338844910a9 0x2dc32081590c52 0x5c432280430c9a 0xc40078007001a) (w 0xa1c32440438ca2 0x18e40b6824701ee 0x3c003802d001a 0x194401586630042)) (q (w 0x3e40b6863882b3 0x3c003802d001a 0x1f1420181718056 0x1cc03d807902b2) (w 0x1eec0548a0e82b3 0x844d3814d1256 0x7d608f80190cc6 0xa1c0ec88b104ed))) (q (q (w 0x5c21381f50c92 0x3c003800d02b2 0xbc328802d0056 0x198c010896482b3) (w 0x21cc271849c83eb 0xc4425f89910c06 0x281c48f80370cba 0x8422d8a8f0cea)) (q (w 0x1f1432880310cc6 0x154c039807b00f2 0x137420783aa8447 0x8b446f81dd0a92) (w 0x7043c889350532 0x2cc3248223002e 0xac331802103ea 0x2dc3e28651005e)))) (q (q (q (w 0x2004039807b00f2 0x3c4d9800d000e 0x56602181590cda 0xa6416b87d70c71) (w 0xb4006828113f2 0x1944017800f000e 0x21c20fac1590caa 0xebc17f840f02e6)) (q (w 0xeac0cc86230cea 0x2dc31c87c5032e 0xa1413886491366 0x3c003800d0506) (w 0x194403d807900e6 0x4ac52042238a92 0x26cc0598293052a 0x9c600c8021001e))) (q (q (w 0xf7c07f81790ce1 0x9f6015802d07ae 0x1c006816b0c71 0xb413880f7001e) (w 0xa6415f867d0056 0xb40fa822304ee 0x19540218651005e 0x2dc4d9404382b2)) (q (w 0xb440fc891082b3 0x153c15080210526 0x3c142815883eb 0x3413e880082b3) (w 0x15b4336800f000e 0x28fa0fcc6510086 0xa1432489b30166 0xa6427f89010506))))) (q (q (q (q (w 0x5c219857d0af2 0x840078007001a 0x15ac01b854d0cc6 0x159c33e856d0cda) (w 0x88e2cc86510086 0x34400828503f1 0x10c2b6800f000e 0xc4404941f98ca2)) (q (w 0x19d417982ff0cba 0x6640c883af11ee 0x4ac10980b30f8a 0x19244d984c102b2) (w 0x1c0068283050a 0x1ec03c8073001e 0x15ac01b854d0a76 0x159c33e856d0cda))) (q (q (w 0x5660fc86510086 0x230c12b80650239 0x5cc49c8073000e 0x15b433687f30ce2) (w 0x88c2a6857d085e 0x56413b82990196 0x159c33e802d005e 0x1932065c6510086)) (q (w 0x3400380cb03ea 0x10c2b3867d001e 0x1ef433e40438ca2 0xa9c44686548197) (w 0x10bc224867d0afa 0x19c432e8641079a 0xf9c1f483eb0cda 0xb4006864507b6)))) (q (q (q (w 0x1554018800f000e 0x5c20acc3d70086 0x10bc065417187ae 0x20043db83cd0aca) (w 0x1c016800d02e2 0x10c2aa8031001e 0x19b20b8c15907ae 0x5c3cd83df0bee)) (q (w 0x1c006815902e2 0x117c3264159801e 0x5c331802102d6 0x3e40078007001a) (w 0x18e4021802b005a 0x5c60078007001a 0x7d6322842b002d 0x10c3db85650195))) (q (q (w 0xc401683cd085e 0x7e621586448197 0x1c00680170196 0x16542c540cb801e) (w 0xef421982238c52 0x10ac3e283ab071a 0x1cc0078007001a 0x88a138c07b00f2)) (q (w 0x304039817d100a 0xa64003800d0cda 0x26cc065807908aa 0x10c2aa800f02e2) (w 0x4741af835882fb 0xa9c31485910a12 0x18e43e2864d0762 0x1ec039842b04e2)))))) (q (q (q (q (q (w 0x1e422a817d0532 0x564065866d0182 0x10c0b889b30aaa 0x3c003800d002e) (w 0x1cc3e781f880e7 0x3c003800d002e 0x3448381f880e7 0x10a03dc00f000e)) (q (w 0x7e20bec66d10da 0x5f4039853b0756 0x3400b80cb00f6 0x3c0b889b3000e) (w 0xda039c0430aaa 0x24fc33e407b8622 0xeba065c0430ade 0x15042b8835905f2))) (q (q (w 0xdc24d826e82e3 0x25e438c84fd065e 0x14dc06581710cfa 0x10c060802f0a7e) (w 0x28b426a86488197 0x13f433c8315139e 0xae413789790936 0x3044368719056e)) (q (w 0xeba0b8c3210086 0x5f628689cf0666 0x2220fcc0730cf2 0xfc091408982a2) (w 0x6a404488f70042 0x18a419081f9034e 0x1c006801702e2 0x8541c9838d001e)))) (q (q (q (w 0x56443680c104de 0x1ca01fc0430aaa 0x138c4c2408982fa 0x5f633180211332) (w 0x5f452182ff075d 0xed404480370352 0x3041c6826f007e 0x3400b81710c52)) (q (w 0x15540ac800f000e 0xbfc51c403f8086 0xecc207840b0113 0x11c429a417d80e6) (w 0xfc0be867503f3 0x1cc1d9840f0816 0x3c02185551366 0x19e42b189b882fb))) (q (q (w 0x5c4314829902fa 0xfc1de842f0196 0x1cc1d9840f0816 0x15540ac89b30182) (w 0x1c00680170086 0x10c4d9886d001e 0x6a42d2403f801e 0x14d425f85b9093e)) (q (w 0x218427284e3006e 0x109c52986750bfa 0x2cc1d186630042 0x842ed80430aaa) (w 0x1c00680170cc6 0x19b403983f70cba 0x61c00789b3007e 0x3c4d98007001a))))) (q (q (q (q (w 0x32e3318878807f 0x12dc19484d300f5 0x17a40ee8375010e 0xac3318021045a) (w 0x1ee0e58043005e 0x24dc1378311035d 0x178405c8003014a 0x5542db85a90b86)) (q (w 0x82c151807b05aa 0x38c33180210396 0x1584202865d0746 0xfc1fc866d0c9a) (w 0x564021855500e6 0x3c003800d002e 0x66444c867480f7 0x192421a86790062))) (q (q (w 0x5c331802100f6 0xfe433684050cba 0x34003815900e6 0x10c2aa8039001e) (w 0x2264314407b807e 0x2a405283bd0866 0x64433c86750b82 0xa2432484350332)) (q (w 0x8431c816b0e2a 0x1e4018802b0cc6 0x1c006801704ce 0x19741d180e3001e) (w 0xfc1fc866d080a 0x10c2aa815900e6 0x3400381f500f6 0x32c021403f801e)))) (q (q (q (w 0xac01687f480e7 0x119c433811880f3 0x195431481730b2e 0x26cc06089c3100a) (w 0x10c3fb866d00f2 0x1c006800f0c72 0x11f450d4079807e 0xdfc2b1867513b2)) (q (w 0x165c2988679151a 0x201432a82990c52 0x19b406089c310da 0x10041fa89b30cba) (w 0xc401786630806 0x10c0ac803f08b6 0x1c006800f0746 0x91c324402f80f2))) (q (q (w 0x2dc32080f70512 0xac3318021005a 0x34003802f0c8a 0x18e401f8173001e) (w 0x1c00680730caa 0x97452d4007801e 0x3e2658036801b 0x145a010c4990639)) (q (w 0x126418f402b8932 0xbe23e8036805b 0xda018c483006d 0x12ac01b403f8a1a) (w 0x1ce25880368087 0x72203cc4af006d 0x12640e3407b8932 0x55624c86588197)))))))) (q (q (q (q (q (q (q (w 0xda0acc4d1006d 0x15ac01b4171899a 0x61e24c84de82fb 0xda0d7c4cf006d) (w 0x15a401b41c789a6 0x7d62b180368393 0xda0ddc1bb006d 0x141c01b420b890a)) (q (w 0x88e2878036842b 0xda138c319006d 0x6e401b41b5836a 0x6fe0df80368373) (w 0xda13ec7e1006d 0x20cc01b42d7907e 0xc56441803685f3 0xda18cc4990f4d))) (q (q (w 0x20c401b431d919e 0xcbe44c8036863f 0xda199c9bd006d 0x218401b43598fc6) (w 0xde640c803686bf 0xda1bfc8e3006d 0x204c01b43b5932a 0xf2636e8036877b)) (q (w 0xda1e6c83d006d 0x27401b440b919a 0x6e00d8036813b 0xda21bca61006d) (w 0x4ec01b44558f5e 0x117e52480368277 0xda23dc6f3006d 0x1264440447d94fa)))) (q (q (q (w 0x12164da80368907 0xda1e3c3c7006d 0x216401b41c38386 0x12a650380368937) (w 0xda255c665006d 0x20ac01b44af922e 0x132e24c88b88963 0xda266c8c7006d)) (q (w 0x1b1401b44cf8a2a 0x134e448803689a3 0xda26aca5d006d 0xe7c01b44df9036) (w 0x140e5488036873f 0xda283ca4f006d 0x1264414403794a2 0x1444160858c8933))) (q (q (w 0x143e42d8a548a1b 0x71c0be81bb00e5 0x13741c383388a2b 0x2dc35f86448673) (w 0x7943754517800e 0x147e012881083cb 0x24bc4d1829d102d 0x105c30445378326)) (q (w 0xd2c29b454d946a 0x20600380808697 0x1c9a29bc0070d11 0x1c4064561800e) (w 0x15a600387368ac7 0x16aa10fc007043d 0x1c39f456b800e 0x169600387428b23))))) (q (q (q (q (w 0x1d2a2d5c0070e8d 0x1c38d45b3800e 0xbbe00382ee8b87 0xbc21aac00706a9) (w 0x1c17542f1800e 0x916003824485d7 0x24ca2e7c0070eed 0x1c3c345df800e)) (q (w 0x17a600389808bc3 0x20822f6c0070f51 0x1c03f45ff800e 0x4ee003813a80ff) (w 0x1afa300c00714f1 0x1c44d4605800e 0x18ee00388768c13 0x1342267c007099d))) (q (q (w 0x1c1b544d1800e 0x1906003877286d7 0x2992289c0070a25 0x1c42e4649800e) (w 0x3ce00380f28ca3 0x277a18bc007062d 0x1c4b44655800e 0x19660688080800f)) (q (w 0x6ec281465d897a 0x34413b4503850e 0xa2416c807f0cc7 0xba413085b280ff) (w 0x23fa16cc28505c6 0xaec30042e3850a 0xb2215dc2d905c2 0x28cc0a1821d0b56)))) (q (q (q (w 0xb262c485870a4e 0x174a332c03f038e 0x19b6337873d1346 0x19c6432802113ad) (w 0x20233ac04b01fd 0x6ec1e6450b8a16 0x19de0e38078879b 0xf4233cc03f0b0d)) (q (w 0x58c2b4467d84e2 0xfc2c441638576 0xbc26942bb83ea 0xa244434689801e) (w 0x1ad624082f08d33 0x7fc35fc99b0059 0x86428246c585fe 0x1b3e49b85c08433))) (q (q (w 0x1b76141825d073d 0x13dc053841712f5 0x1b8c39e866f146a 0x1b9e21c89a48dc7) (w 0x1692379c51301ed 0x9742ff82e102ea 0x5d60ba88688bff 0x200a37ec4db1085)) (q (w 0x8401f471189ae 0x135238ac3cb0b1a 0x16a226ac20b036a 0x1c6e4a281d3006a) (w 0x103c3e183c50849 0x120417583ab021a 0x299c29f85450a8e 0x287c24b849113ea)))))) (q (q (q (q (q (w 0x38c1e2c4d9113e 0x1c9e35880b70e9e 0x1d7c398c73d151d 0x9941a447278e4e) (w 0x1cde0c482028693 0x2a3239fc4dd13c1 0x8a403d435786ae 0x151c24085291236)) (q (w 0x18bc1e484910716 0x1cda03dc4d904a6 0xc223a1c34f00c2 0x76c3a1803900f6) (w 0x1364022804b092e 0x1cfc1ab875f0fd2 0x19bc12986b10032 0x1a5416686e30e7a))) (q (q (w 0x26fc135407b8e4e 0x26fc3ef43098df2 0x6403d82870df2 0x1c9c34a873d0cde) (w 0x1c9e00c87de80f7 0x12fc3ab876d129d 0x23a41b847438e5a 0x1b8c03d870d100e)) (q (w 0xdc62ca876280f7 0x1cc603d87310d29 0x1d3c39883c50ebd 0x1ee03d8695016e) (w 0x136410082250a4d 0x80c0c481dc878b 0xe2a0c4c0970136 0x1ec358435d86ba)))) (q (q (q (w 0x6dc42687d280f7 0x90c04047318c02 0x25c1ae474584a2 0x1cf4337824686bb) (w 0x1d1e3a7807b0d96 0x1d2e03d8a4d0d95 0x1d7c03d81990d95 0x1d4e38887468e9f)) (q (w 0xc9c17987c70929 0x1d1c34a840f0076 0x1d4c39683110eda 0xecc03d86cb0982) (w 0x16ac184475b8e9e 0x96438680390b1a 0xc8c1b9852b04ae 0x12544db82f3085e))) (q (q (w 0x128c237853309fa 0xc443b686e30f2a 0x1b2c26087530e5a 0x15743a783b300f6) (w 0xb1c28742598eb6 0x95c2b5851d0072 0x4bc2da40398dc6 0x12744cc8533136e)) (q (w 0x14aa287c55d0622 0x143c27e85250072 0x1db439e866f06e6 0x13043a9872d0622) (w 0x1d6c3a783b30aba 0x69c37c81a5033e 0x812287c07b0d96 0xd7627e852b06ba))))) (q (q (q (q (w 0x125401c846f093a 0xc443b686e3092e 0xecc26087530e5a 0x67c3ad855d0e9e) (w 0x1b2c12c81a70df2 0x24c287403980f6 0x96401c82f30646 0x1d4c39683110eda)) (q (w 0xecc03d86cb0982 0x13b42e140398e9e 0x33c29e85650f86 0x33e1fc839907a2) (w 0x299a12cc9090ec5 0x25043bd8a87117a 0x14244fe44ed9092 0x25042b284ed0f5a))) (q (q (w 0x33c00b82590902 0x275c1fc86f9108e 0x1d5c1cc874f0dc6 0x33e01087470072) (w 0xca427e822d14e5 0xec38f84a311d6 0x1b2c19080cf0d2a 0x11bc25040cf80f6)) (q (w 0x1d1c067872d0886 0x1d8a067c74f0aa2 0x1fdc3ab42598af2 0x13b601c84a18e8e) (w 0x1264015822911dd 0x152c00b852b09de 0x17a406c8373091a 0xbcc18386f90656)))) (q (q (q (w 0xe64237849504de 0xf5c05d88eb045a 0xec3a784c10aa2 0x1ec36583f90d2a) (w 0x1d1c27683f70e5a 0x127a00bc0390eae 0x8b4371801706ba 0x1a54260855111d6)) (q (w 0x13b41fb872d07f2 0x1b2c01c87570e8e 0xbcc43f401780f6 0x1d1c29583730656) (w 0x1ec36586950076 0x123412c435d8e5a 0x1be424a83070bd2 0x13f424f87a308de))) (q (q (w 0xf5c475822d06ba 0x1cb41fc86950aa2 0xf5421784ed07ee 0x1304067830f002e) (w 0xe6403d86cb0e9e 0x5e3a380390eae 0x294067c88b06ed 0x1254179832b011e)) (q (w 0x23ac337846f08f2 0xec3a784c107ae 0xfdc39683f90d2a 0xe43ab874709da) (w 0xd7212cc07b0d96 0x5c12c849f09fa 0x15441eb88eb045a 0x1cb41fc86950982))))))) (q (q (q (q (q (q (w 0x1d5c3a384ed07ee 0x5e03d86cb0072 0x15b43b189090df1 0xe43ab80170aca) (w 0x2cc33780ce802f 0x19c0468660819f 0xfe434a80b3019e 0xfdc39682f30656)) (q (w 0x1d1a067c7570e8e 0xfe4067825990fe 0x12843ab874707ee 0x130400b81a1034e) (w 0x33e01c807b0d96 0xfe4396803b0d29 0x1d1c03d86cb07ee 0xdde4d0874686bb))) (q (q (w 0x8401d89d70d29 0x33c1ae83770e5a 0x1d3c01c87570e8e 0x1b2c00b81a70df2) (w 0x275c38f40cf80f6 0xf5c4d0835d8042 0x5c0d386f9019e 0x1b2c3a780390eae)) (q (w 0x28f200bc74700f6 0xfdc03d86cb06ee 0xdc438640398e8e 0x5c2a883090e96) (w 0x1ec36586f9034e 0x48c1698240819f 0x3bc28f806b00ce 0x17ac47882408613)))) (q (q (q (w 0x8cc0ad43718116 0xc24045837100d6 0x2cc4e985d70bd6 0x7dc39e866f0322) (w 0xd7413383b30dc6 0x275c34a803b11d6 0x1cb43a38021019e 0x1ae03d86cb0072)) (q (w 0x23419582f304b1 0x16543b18929124e 0x6942608551059a 0x1a5401d835d00d6) (w 0x1d1c01080cf13ae 0x1b2c00b80390e5a 0x236337873d00f6 0x19bc046899f0e19))) (q (q (w 0x33c4eb86950e7a 0x6943a380390042 0x23603d86cb00d6 0x16542bf829104ed) (w 0x10bc091857d0ec6 0x2ec05283d50a3e 0x67c0d0808d01de 0xd7434a803b00d6)) (q (w 0x33c133856d13ae 0xe6401c872d0042 0x1b2c2a887470766 0x48a01cc01700f6) (w 0x8ec1f289c903a2 0xbcc4e0406b8466 0x21d439687430f2a 0x7440e681990ebe))))) (q (q (q (q (w 0xb54169806b0d2a 0x7dc39e866f0e1a 0x1ec36587470dc6 0x1d0a035c0390eae) (w 0x1d1c221849505e6 0xd43a1408d8072 0x28e44d182f305fe 0xa6435883530d2a)) (q (w 0x4ac10989110df2 0x6640c8875f149a 0x19bc12b85950ec6 0x1d1c37181f70e7a) (w 0x5c03d86cb0aa2 0xe4c4f340178072 0x53c04285c1011a 0x24ac0c8875f0cda))) (q (q (w 0xe8c3378199023e 0x1ec36585510e8e 0x1c3403580390eae 0x11ea00bc35f002e) (w 0x5c3a7403986f6 0x109c427880a802f 0x3bc1dc844080d7 0x19c0438047094a)) (q (w 0x18d40c0823f0a0a 0x21cc4fd86210bde 0x26ac2d383470f06 0xb543c8820d084e) (w 0x6401189310166 0x26aa033c15307e2 0xda424e407b9262 0x10ac39a408d86ca)))) (q (q (q (w 0x1584226846a819f 0x135c297822b0ad6 0x56e2c98383080e 0x25320e6c3e1136d) (w 0x1304046421387e6 0x100435f423f8032 0x251a12cc2ff152e 0xe0c2c988090ac2)) (q (w 0xd4e30687348523 0xd4c382825d0f99 0xcf401682910e92 0x101c36280510706) (w 0x97434c429189b2 0xd7602881dc86a7 0x8b414385f90de1 0xd4c382835d03be))) (q (q (w 0x26b21a9c4d900a2 0x22439a435d87e2 0x2261a980170856 0x1cd41f588e71339) (w 0x224148868d04b2 0x1c9449280190e92 0x23425284bf033e 0x1b0c1b483650032)) (q (w 0x12e40464089847e 0x22600c80890e82 0xf211fc0190af1 0xca42cf81cf0b5e) (w 0xfa425180b7016a 0x1ce42b283d30e6a 0x8439284bf039a 0xda41b283630032)))))) (q (q (q (q (q (w 0x14cc034865f06ce 0x2242c2874908f2 0xd4e05b8734807b 0x56c22183778d1a) (w 0xa440cb86c282b7 0x56c36d80b70d1a 0x1d042c28749007a 0x56e044846f08e2)) (q (w 0xf40ad82590e69 0xf604484710e82 0x11c43a0846f0885 0xf400b80cf0112) (w 0x1cd41cc83ae82b7 0x1ce419182f30856 0x1c9425f81cd07da 0x14cc01e801702b6))) (q (q (w 0xd941b180190112 0x14cc046403d86ce 0x84a0adc3bb0113 0x164c38a42138992) (w 0x1bc44aa82990892 0x11242e180bb01aa 0xf439c83990392 0xa46492874884b3)) (q (w 0xfa400b873504b2 0xc841eb83ed07c2 0xd8c1b282130d1a 0xfe41d842598032) (w 0xeec1c683ae86f7 0x641bdc37b0e72 0xee6179836506ce 0x1bc21e9c54108a9)))) (q (q (q (w 0x170c05d80d504de 0xf400c81cf07a6 0x24943a4844907fa 0x10ac00b41cf8032) (w 0xee439a899d039e 0x1a3412c83290646 0xd8c00c84c90426 0x181a0e7c32106ca)) (q (w 0x97418e4259898a 0x1a321dcc03d038e 0xee4382835d06f6 0x10ac39a83650032) (w 0xd9c0e786c30e92 0xd8c191435d87da 0xd7417983ed06ca 0x13141af874086bb))) (q (q (w 0x64492803d06ba 0x4ec3e5837686bb 0xccc040413b8b26 0xc5403c853f0372) (w 0x164c3c0813b0636 0x71c2c28749007e 0x73c3618321007a 0x1ca03cc35d002e)) (q (w 0x184209dc1c904e2 0x6e600a80130016 0x5a0e7c401002d 0x165c00b417382e6) (w 0xd7620180168643 0x5a1bbc599002d 0x164c00b416d82da 0xdf61be801686f7))))) (q (q (q (q (w 0x5a1dcc449002d 0x111c00b43d3888a 0x1006226801687d7 0x5a201c44b002d) (w 0xe1400b43838706 0xe261c48016870b 0x5a203c407002d 0xff400b43fb87f6)) (q (w 0xfd61fa801687fb 0x5a0bcc179002d 0x59400b416782ce 0x5860b0801682cb) (w 0x5a0bdc17b002d 0x11b400b417782ee 0x110e23180168883 0x5a222c467002d))) (q (q (w 0x119400b444788d2 0x5e23580168893 0xe2a225c45b08ad 0x116c207438b88b6) (w 0x102622d8408881f 0x125a226c45b0b35 0x1dc328445589b2 0x116e2ca850c88af)) (q (w 0x2572231c2830ca9 0xffc33e44658ab6 0x5d6144817488cf 0x1c621f7c3ef14fd) (w 0x15744db44698ab2 0x58e142816288d7 0x1cc2236c4050d89 0xd3431344958512)))) (q (q (q (w 0x128603a84d0869b 0x7320d6c0270359 0x120c26541cd8aba 0xdae166836a8907) (w 0x1a252c3e30a61 0x155c3a64007859a 0x13462af89b08997 0x1102276c55b1225)) (q (w 0x962277c40702f2 0x14361f4836506c6 0x11aa287c3b90ba9 0x2262ae83670112) (w 0x147625f873907c2 0x56a28fc3830a5d 0x56e2ae836706ca 0xeb2044c4bf0111))) (q (q (w 0xcbc148453185e6 0x56a044c0890aa6 0x1334361415b898a 0x3043a4803b0de2) (w 0x56c1e089250652 0x154c0448741098a 0x1ce434687250636 0xf5c1fa835d039e)) (q (w 0x2261b3836506c6 0xeec191838d0a61 0xf841b3836506c6 0x14c61be84428653) (w 0x156604483830885 0x25ac0fa85650a39 0x16143a487cf0372 0x156439280890a62))))))))) (q (q (q (q (q (q (q (q (w 0x154c28787488113 0x1bc03680690a9e 0x84a287c3430682 0xea2109c36506c6) (w 0x1f1c43143a98836 0x135c40f83a90372 0x1c920dcc1cf05fe 0x2240dc83a980f2)) (q (w 0x11ec238808c8373 0x1d041c189250e92 0x236044850f0372 0x143c04683290e49) (w 0x1bc2046c7390112 0x24940608749099a 0x56c10986c30782 0x73c1e1868d0e4a))) (q (q (w 0x1ce404683d706ba 0x6e43a0836706ca 0xa42046c0890a1e 0x224287808d0772) (w 0x20409c8440811b 0x13e0e78089009e 0x13c19f87cf0c91 0x4e61c181cf0446)) (q (w 0xfac0278649067d 0x4e429685e10496 0x13e1c181cf0112 0x14b42f084010521) (w 0x1c941c1804f042a 0x131c26284b90d86 0x6e43a0808d096e 0x1d22027c0890a1e)))) (q (q (q (w 0x13e027858506f6 0xe341cc83bb0e71 0x2261b38365075e 0xf5c1ef899b0ba9) (w 0xd04037806d00d2 0x236044804f0686 0x1e4392803d05f1 0x13c1f880888273)) (q (w 0x56c4ed868c82b7 0x3040eb868c82b7 0x67c378826f0e72 0x134c26f837f065a) (w 0x1d240a3803f062a 0xd9c1b485791262 0x1e43928159009e 0x66436141b9807a))) (q (q (w 0x23409c87410372 0xe641eb83aa811b 0x2341ef85d50373 0x1bc0368341009e) (w 0x1fc2046c34300d2 0x1f0a0ebc08d07ee 0x1924354810d0296 0xf410580310c22)) (q (w 0x2342a3836706ca 0x13c0eb873907be 0x222018c15b0602 0x1c941f684c51416) (w 0xd8c09c87410062 0xc600c804f06ca 0xdec148404f819e 0x1a342a283bc8113))))) (q (q (q (q (w 0xc439a80b708be 0x1554378854f0e92 0xd042a985d504e2 0xd0c034806f00da) (w 0x1e603c87250aa2 0x1e603c804f0111 0x13419e842b0709 0x1cd420580d30102)) (q (w 0x2261ff82710062 0x20402683850679 0x22402783ff0806 0xb5c017837f0452) (w 0x1ce2044c17104e2 0xd9c1b280891192 0xd4a044c0310e6a 0xea4044868d0062))) (q (q (w 0xc428687348113 0x11042b18442811b 0x2414286872507f6 0x14bc01f82230e92) (w 0x1e401887350a4a 0x1c92067c0890e82 0x13c0678159011a 0xe0a027c0890e82)) (q (w 0x13c01887350856 0x13c12c8724809f 0xc439a836506c6 0x87a027c0890e82) (w 0x1104292852f0806 0x1c940ac83830886 0xf6c1f383e90baa 0x1b4034804f07ae)))) (q (q (q (w 0x1cd41a1834100de 0x5a018c0790062 0xf4018404f8706 0xe140bd80168063) (w 0x1a62888080807b 0x1a0a036c1670101 0x108c2a5406f816e 0x106c20e40798842)) (q (w 0x2360b182d88113 0x33e35680b70cfd 0x1dba09cc37d0881 0xc4439414b8062) (w 0x58e018878282b7 0x215a0b8c0310b51 0xc403841d78062 0x84e01885b680e3))) (q (q (w 0x16b210fc0310b75 0xc443e42598062 0xb5e018860e8523 0xd1a16cc0310b4d) (w 0xc430143018062 0xca601885fc862b 0x2472196c0310f75 0xc44b9433f8062)) (q (w 0x62e018818a8683 0x26aa1a1c0311345 0xc450043478062 0xd8e0188a1686a7) (w 0x7021b2c0310ba5 0xc40ab41c18062 0xd9e018848e82af 0x263a1b4c03108e5)))))) (q (q (q (q (q (w 0xc41b0437f8062 0xea601887d486c3 0x1de2063c031018d 0xc447e43bb8062) (w 0xfae01888f0877b 0x271a1fbc03109a1 0xc40fd440b8062 0x106e0188a8e83f7)) (q (w 0x2a1215ac0310569 0xc421a441d8062 0x536018814c8843 0xd2a11ec0310479) (w 0xc42ed434b8062 0x117e018854c886b 0x2722239c03110f1 0xc44d4447b8062))) (q (q (w 0x13460188a88891f 0x1c6a269c0310dcd 0xc41ab450d8062 0x143e018872686af) (w 0xdc2123c031048d 0xc42de43718062 0xc6018806a8a3b 0x75a035c1a50861)) (q (w 0x1c5c08d44318be6 0x7d433c4095812a 0x85610a85248237 0x189a292c39b0ed5) (w 0x81c040452d913e 0x152e27183288a63 0xace00c82b31395 0x178436f890f0d8d)))) (q (q (q (w 0x29c2d1454d8ad6 0x139c14b82930252 0x29aa1d4c1910752 0x71c3a884f500ce) (w 0x1566363866709b2 0x19142d582650b21 0xa1c0f180450096 0x49a2adc5670c4a)) (q (w 0xa5c29a8127876e 0x21c07784e709ca 0x2cc1dd851d008e 0xb5414e829f084e) (w 0x1a442d081530f22 0x6433385590ab6 0x15d4363825303ee 0xee42c543b78dea))) (q (q (w 0x137428f44e78aca 0x25fc2b886d68a3f 0x159c2d5858712d6 0x22c0fd45598b1a) (w 0x111a2afc5f905a6 0x5cc172456182e6 0xac03b838a8ac7 0x8bc11b814a8aff)) (q (w 0x8be0d388eb031e 0xcf22c2c389002d 0x83c19645938706 0x22c2bd892909c6) (w 0x153c33382d305a2 0x199c1a5420f8e12 0x3bc46583088b2f 0xa6c0438047035a))))) (q (q (q (q (w 0x24bc16983bb0bd6 0x6640ca89cd1396 0x16840a982d50166 0x199c25c84710836) (w 0xf4a184c01901c6 0x15c408d82bb0a42 0x53414d83b68237 0x54c059892f05a6)) (q (w 0x162a0a6c6df0cce 0xa6414d84d91126 0x2cc1d483410d8e 0xf4c3a88667125e) (w 0x15c408d8309029a 0x83a08dc4110eaa 0x1044166811b0542 0x59c0bd80808237))) (q (q (w 0x83e2b5852a82cf 0x14aa184c54f0af9 0x16943b88389007e 0xfc24243418532) (w 0x14861dc83ca876f 0x1b5a2ccc37311c1 0xe416485710ade 0x10a01cc03f02b2)) (q (w 0x20429f84530636 0xfc11582c91466 0x16cc0bd84628457 0xf8421984ca8593) (w 0xfde04183f688a7 0xb822cdc4dd1011 0x1b400b45a78b66 0xe0c1dc803d08b6)))) (q (q (q (w 0x149c1148836802f 0xfec00b403d8922 0x1b61a58690802f 0x16441fdc5470921) (w 0xa843aa856700da 0x17e416886f50532 0x8b4129825f0dbe 0x1d52036c4d90cce)) (q (w 0x1b5c07685090c2a 0xbcc1b9835b0656 0x46c22a8a5b0a4e 0x136433389510696) (w 0xdfc488411b8e52 0x64150812b0382 0x16a614d850e8257 0x4ac3aa855b0dea))) (q (q (w 0x1ca425f811b0d22 0x46e03684d90cce 0x156c0cf89430de9 0x1a4402884d903ba) (w 0xa6c2ad86f48b5b 0x156e34884d90b5a 0x19140db80cd0de5 0xa1c4af805f03c2)) (q (w 0x78428786f483c3 0x1442ad87550542 0x1b426c86670d22 0x1d520f0c11b0d5a) (w 0x147c0a6855b8382 0x1b408d81e10b2e 0x28642e0406d8cce 0x19a08dc0190cce))))))) (q (q (q (q (q (q (w 0x199c2ba835709ea 0x536363806d0ea2 0x46c0a6833b0ea9 0x1d44238819b032a) (w 0x6433386c700da 0x18ac2f281ea80db 0xd1420b84fb052e 0x65c0cc81910752)) (q (w 0x1b6333806d1256 0x265a08dc401041d 0x12840e1414d897e 0x137c0dd82870a8e) (w 0x137c29f86648387 0x7860fa82cd0d8e 0xa641c4854d0a55 0xfc19982bb099e))) (q (q (w 0x46e08d855883d7 0x46c2b7837d0dad 0x1b7c2ac83d303d6 0x16a437a81e1032e) (w 0x199c53a8755007e 0x8ac00788a88237 0xb342ac81f50072 0x1b1c4768039807e)) (q (w 0x199c2d441c38386 0xe41db86c683c3 0x70c348834b0dbe 0x156c33381e10dea) (w 0xfaa01cc6670236 0x2cc10481830f0a 0x46e14982d105a6 0x147201cc06d0071)))) (q (q (q (w 0x1b600c867b141e 0xe9403685d90839 0x1b633d8429016a 0x33448680d70101) (w 0x70e10b8a2a81af 0x4bc10b84e31455 0x2274435849d0126 0xc4423882f507b2)) (q (w 0x7ae18886ce825f 0x53627284e30299 0x6ec1e683c71059 0x101c220420982fa) (w 0x1f02115c38302da 0xb6421e42f586ee 0xb261bb82c88667 0xb241e3c37705c1))) (q (q (w 0x143a164c28304ba 0x5e417343cd854e 0x1014080441d86ee 0x63c2cf443d80a2) (w 0x10143b5418f8482 0x92612486008483 0x62a202c2890ff9 0xac440289750872)) (q (w 0x128620388da8317 0x1102156c3770559 0x15360e784cf8706 0x111c22283830819) (w 0x8e41188170881b 0xe161c280808ab3 0x64c3c2855906c5 0x102c29a436385fa))))) (q (q (q (q (w 0xbbe1ce82ee8ab7 0x21940ff802d0935 0xc4444241ff80a2 0x14ec14382090366) (w 0x5dc0b280808413 0x165e1838a7082cb 0xfd41cc85650a41 0x13d415983468a43)) (q (w 0x16b62cb86048b3f 0x12c0ec827501ed 0xa1c12e84050b66 0x16cc16f40f381e6) (w 0x1fc24a81d90096 0x196407d407f850e 0x6dc300828702ea 0x25b203fc0f300fe))) (q (q (w 0xf8418884bf0aa2 0x118c124849481e7 0x101c07f407f80fe 0x66c36c417580a2) (w 0x25b40e189988493 0x9d615e86628387 0x86c129889f03e5 0x98c0d988ef00ae)) (q (w 0x14ec058421b850e 0x17840ea8141027a 0x7560668265050e 0x202231c60d0e51) (w 0x75409e81db036e 0x14b20eac04b050e 0x21ec3f38539021e 0x12c14387c303aa)))) (q (q (q (w 0x1c0c23180cd04ca 0x99448d873300fe 0x12c022821b0c26 0x7562f081e2821f) (w 0xa1c3e180f70266 0x33413284b7021e 0x125625f84b90e5e 0x118c39987e503a9)) (q (w 0x1c0c13280cd092a 0xa1c25b810f00fe 0x118e25f84b90e5e 0x92c06884bd0d4d) (w 0x92e309805f0bc2 0x12e4397821b08c6 0x118e14384b7097e 0x92e143821b0495))) (q (q (w 0x184a124c2530491 0xa1c124805f00ae 0x1a9a124c24b0e5e 0x66c36c82531462) (w 0x92e0e582490f42 0x94c312833b0e65 0x196c2a8819b0db2 0x246a19dc07f0e06)) (q (w 0x98c24ac62504be 0x92c19d86128a73 0x9260e582490f42 0x4da125c2631235) (w 0x262435341378486 0xe8c30687330487 0x115a19dc07f0e06 0xa6413d87e70ace)))))) (q (q (q (q (q (w 0x3dc0a3813305a6 0xa1c19d87290f86 0x334132807f0e06 0x43a099c5510492) (w 0x72c0cd872f0f42 0x43c3f441338266 0x1ccc21d84890f42 0xa1c07181cb0486)) (q (w 0x1c0a087c07f0e06 0x1f0c081807f0966 0x89a121c265019a 0x9ec025833b8532) (w 0x90c39985671236 0x3341328287021e 0x4cc36c807f0e06 0xcec13d410f8492))) (q (q (w 0x33413282870ace 0x115c07b41338096 0x12c06682870266 0x1dfc22f41338aa2) (w 0x19ec05181930487 0x92613281331236 0x1e5443584790b39 0xe840db80d68677)) (q (w 0x115e1328287125a 0x6042ce812f0b81 0x115c3ae83e10676 0x246c33d82490d6e) (w 0x72c05182650266 0x43c231855101c6 0x12c125863c8267 0x12c0404249808a)))) (q (q (q (w 0x38c335812a8497 0x115e03f870b0eba 0x27e4f6809f13e1 0x114143825f114d) (w 0x118e143865c84bf 0x115c48d84d907f5 0x4cc31e425f84be 0x15d403f870b04be)) (q (w 0x97e18d84a908ae 0x98c0d982490959 0xa1c12f80118022 0x18ea12fc4570ace) (w 0x17a448d89f700ea 0xc0e22b82870606 0x151c13286fd0c79 0xb418183391236))) (q (q (w 0x14426d849b12be 0x97e22b828704be 0xc0e12f819b0eb1 0xc0c370825300bd) (w 0x994131863d050e 0x1d414381d48673 0xce422b891b0096 0x17400f846283ab)) (q (w 0x92431e86af026e 0x1fc38582870266 0x115c29c84570aea 0x71c26e83030dc2) (w 0x1e2c231401f83aa 0x1abc1298287026e 0xbac37084570492 0x16c39b41d5803e))))) (q (q (q (q (w 0x1efc186405b869e 0x94402d80090616 0x9941a4891b0096 0x159c14386e103aa) (w 0xc0c00f825f08ae 0x115c2b382870022 0x4f420f81108023 0xe8406b80b1140a)) (q (w 0x1a8a00fc28701aa 0x1fc06a8287097a 0x1f9c10e81d880b7 0x16c03b807d036e) (w 0x16e06a8287008a 0x6ec1ff8021003d 0x1f640748099036e 0x1fc02d864d04ca))) (q (q (w 0xa1c2b680d50fba 0x12f4356405b8022 0x3a43ee842b0c8a 0xa1c13b81b70ada) (w 0x4406a847d0ce2 0x100c0bb87e680fb 0x1f41fe83cf01f6 0x354143827f0a92)) (q (w 0x13c203ec0110ada 0x441fe80d5050e 0x12c0bb80fe8133 0x50c01088dc81af) (w 0x35c39d808102ea 0x3d449681b70376 0x35414383fd0132 0x26603e80110ada)))) (q (q (q (w 0x4406a828701f5 0xa64169805a81af 0x35e03e80d7028e 0x1f414c822700b5) (w 0x15042ef805b808a 0x15b414380d50fba 0x3d600885490742 0x4406a828700b5)) (q (w 0x18e448685aa80b7 0x1f7402d83550896 0xf540a18099050e 0x4406a856d01ea) (w 0x6dc00f405b80fa 0x1f413282870fb2 0x27200fc01100b6 0x6ec3ec82ed038e))) (q (q (w 0x35c1ff801f0042 0x4406a856d0fba 0x101c2c94011850e 0x141c32c401f80a2) (w 0x246c2d5854704ee 0x5f400883b3050e 0x94c39f405b8376 0x7e26e801e80fb)) (q (w 0x14a04ec3f50fed 0x4d400481d90c12 0x9dc17380dd02f6 0xe2429740098506) (w 0x3761bb84d901af 0x1eda07ac4f50a39 0x44606c80ff87ea 0xddc09ac16705cd)))))))) (q (q (q (q (q (q (w 0x4d6190813482eb 0x2b605680c1072d 0x127a0bbc37b0575 0x60423c854b097e) (w 0x109c372859d0792 0x6435c864b0b3e 0xe74081809482f7 0x5fc0c18623052e)) (q (w 0xd5c372859d0b2e 0x1a7c32580b302f6 0x109c5258290812b 0x1b920bdc19506de) (w 0x1b640e7841b1342 0x287c0bd86e483ab 0x192c04a86d903aa 0x25f419d40958d72))) (q (q (w 0xd5a0eac93702f7 0x75210ec64b0b3e 0xc6c1f084a90622 0x87437281ff0db2) (w 0x25434180110766 0x25635c80190c96 0xc6c25480b502f5 0x441d9864b0db2)) (q (w 0x25436f86b900de 0x27c231417b8dca 0x26240ef8623036e 0x126c4af802d0d3e) (w 0x1b940bd805109b6 0x1b5430686e9050e 0x1ae403780110766 0x140a0bdc0950dbe)))) (q (q (q (w 0x441c7801903f2 0x4bc26641d580de 0x75436c831b098a 0x441d983db02f6) (w 0x1b7c306806f0dd2 0x1b5400c864b012a 0x6040d6406f8d72 0xfd44cd40958166)) (q (w 0x6b60cc806e82f7 0xdc20eac9590685 0xb4c16889930466 0x264c0b841df8c96) (w 0x77c14f829d12b2 0x77e03786d50c96 0x17041ca84130399 0x1b640c883a906be))) (q (q (w 0x1b841d1864b10ea 0x1bc37286830bee 0x91a0d6c1df035a 0x6b436f806f0c96) (w 0xcc4171840e80df 0xe6c34f83ab0bda 0x113c228856913d2 0x16542b8858b07a6)) (q (w 0x1b7c2b3806f057e 0x2a420a851c835b 0x6432584f50a6a 0x15bc4ea41df88e2) (w 0x66435c41f98b2a 0x77c21b853f09be 0x299c53841df80de 0x1bc0fc81df0dca))))) (q (q (q (q (w 0x10042b4852a83bf 0x111a10ec5950b02 0x89e2ca845b02ce 0x6b636f81ad03bd) (w 0x188a0efc26314ad 0x15241328263148a 0x1b6417c86e48467 0x92626484c70982)) (q (w 0x53419484390721 0xd0a128c3e10622 0xf2c05d83f507de 0x694098842f0502) (w 0x15ec2bc819f0342 0x6427284e3093e 0x18b20d2c56d0732 0x1a0c0d284fb1326))) (q (q (w 0x8412886e113ae 0x92400c864b0db2 0x8cc1af87110912 0x5cc2a641a58d72) (w 0x694429423386ee 0x6960d686e90dbe 0x109c0a889291291 0x1404294837308c2)) (q (w 0x25e421984fd09c6 0xddc28f424987ca 0x12453d86e484bf 0x3a4425862313da) (w 0x97c12486e10ada 0x1fc341801909ba 0xb343e48283073e 0x16b4372404980de)))) (q (q (q (w 0x212c1e3864b0b3e 0x1bc141856d01d2 0xddc0cf800881d3 0xc4412884530976) (w 0x12436c80e90dc2 0x1fc3e48283073e 0x6436f82cd034a 0x260d686e900de)) (q (w 0x1ba400c864b1221 0x260d680090532 0x1a0c03f82470d71 0x1bc004864b016e) (w 0x155426087b28013 0x1e9403485268093 0x165429b825d1072 0x1be2b488c080d3))) (q (q (w 0x1b4a074c3a50ab5 0x75a0d2c00908e6 0xe94214853509ca 0x1e1400486d30aaa) (w 0x13b20d6c0b50c96 0x92600486d30c96 0x15540d683a51075 0x3fa0d6c0090da6)) (q (w 0x1e5437040ff8aca 0x76c18e828c84a3 0x38c1a887c9038e 0x29434485c110a6) (w 0x250c4aa819f0302 0x9de00486d30c96 0x214c01b81cf0785 0x150c2a08907091a)))))) (q (q (q (q (q (w 0xa6415d858d0a7e 0x1b7c0fa803f04ee 0x1294341403786f6 0x1b4c1fa835d0dc2) (w 0x12940f542778012 0x9dc48384e70dc2 0x2436985550c96 0xd4434141eb8dbe)) (q (w 0x24119822b0daa 0x139c128422b86f6 0x7ac4838181030a 0x214a0f5c6df04ee) (w 0x8ae0e7822b1342 0x3fc2e084a50dc1 0x25540c080bb014a 0x840f582991286))) (q (q (w 0xdec01b822b0db2 0x1b4c0d686df0c96 0x60419d40378012 0xc4421089370b82) (w 0x1b4c2aa864b094a 0x1c1c2c440ff8012 0x136414c84fd113e 0x1b944a1849f0d72)) (q (w 0x6540c081850322 0x7ae00486d30aaa 0x11dc128c4e3093d 0x15545238785068e) (w 0x167c2ce4277897e 0x1a0a13fc64b0166 0x9dc0d3827f0bee 0x3fc370856503d6)))) (q (q (q (w 0x6b436f864b097e 0x1b6400486d3006e 0x7ae2cf86e481ff 0x7aa13bc64b0d12) (w 0x14fc2a18541091a 0x67c4a182990576 0x192c07f81f504ee 0x1b4c01b81ad0dbe)) (q (w 0xee418d40098012 0xfc0e3858d06f2 0x6e4370403786f6 0x10bc0e640ff87c2) (w 0x26004869e8373 0x7ae07b80bb12a9 0x143a13bc0b70875 0x73c292427f859e))) (q (q (w 0x122c54581d68503 0x22148c4f50566 0x1ba40d286d50b2a 0x2636c80ff0492) (w 0x1a7c4e583470455 0x137404886830166 0x1b9452588530f92 0x1ba40d286d50c96)) (q (w 0x2438880090492 0x110420083848013 0x38207fc167088a 0x1902070c39d0732) (w 0x1b7a0d2c39907ea 0x103a004c009035a 0x15b40ef41ad8732 0xebc0d683b083bf))))) (q (q (q (q (w 0x8ae0cf8976835b 0xa5c14981290b45 0x168a094c34503d2 0x15f449080ab0832) (w 0x64402829503ce 0x79e15882948157 0x7a607d8a1301f9 0xb5a124c41308c1)) (q (w 0x275c364429589d2 0x275c36342b38022 0x1eb215dc6c90d02 0x3140b842d787ea) (w 0x10c417b40c58f0a 0xbe614485fe85c7 0x22181c31302e1 0x95c004430d8702))) (q (q (w 0x1ae23b806a84af 0x2072189c5cf0011 0x23ec1b0431d82b2 0xb9a19cc4270663) (w 0xd0e14481790642 0x78a1a7c3110e15 0xbc21a8c38b0136 0x4c17643618416)) (q (w 0x13ba005c0150016 0x13f423240158706 0xdc6239871285db 0x2421bcc2f70645) (w 0x1364506409189b6 0xe162a887928703 0x12721c8c7b10011 0x632035c4a300d6)))) (w 0x15f20c6c9ef0552 0x634150854f077a 0x2a98c7e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,116558971207721),(3,106114483224661),(4,1409068),(5,128657491853511),(6,1153047412648452265),(7,15638241382),(8,100616656592982),(9,128657491853459),(10,1153032018478702688),(11,9445881501855260352608),(12,119),(13,1044943977483362406),(14,116561655931021),(15,905332388095271008),(16,13423403111),(17,48380659310599),(21,1144045712696524903),(22,14362927207),(23,15369789542),(24,4685909879623497654278),(27,9408740301982292295776),(28,140751716122689),(30,9445877007603360727207),(31,17114718310),(32,7969822190145161535621),(33,9076870068534930620518),(35,436900846807425041),(36,495452590436704297),(38,905319193217540233),(39,9445732883617312669792),(41,900803498022609028),(42,900812294115631236),(43,8560118013149794607267),(45,9408663729242681507942),(47,8560118009301034016901),(51,38085074491528537723699225),(52,1148545461281693849),(53,160631556181250641095788153362432345112582),(54,17046683733),(55,1153027618217639999),(56,1823983139865886726),(57,9076843043636752203878),(60,1108009767845380251),(61,1783483733065269280),(62,905324691782443161),(63,106115154387097),(64,11678236816),(68,1108009768114151602),(70,140750441865369),(72,8449514115398760734873),(73,3837319124235667931153),(74,243219671330119705),(76,824251650809790550),(78,14430150752),(79,69218419655869044123377797),(80,7416383839136856023180),(85,4685909877974632865798),(86,119989208389033215431745559),(87,117659959255191),(94,531454995149824019),(98,215418191262929458797800980486),(99,32040113293497677065330694),(100,292179843205784462990648688646),(101,783718705347706983),(103,14228357272),(107,1153049059768016992),(109,968374536876777616),(110,8449478077255422976096),(111,963870386419859607),(112,959382731321753751),(116,64878098948140),(121,463918595274227734),(122,454913043340607494),(127,77380661267701892436574304),(135,7379521881134630494280),(136,74356870965626973914816608),(137,117112149622939),(141,35738288857094),(143,532511),(145,396351403905458184),(147,3505286743604634804247),(148,481909901422116870),(149,69823350636550),(151,20937734515468317633197828346332389382),(153,495231330306088107723769831489),(154,77076142299430157857177696),(155,6789226074075802443912),(156,1153040265621274720),(157,8560307181928007909478),(160,9076626847213796245663),(165,2029349032384285302800),(166,531483586814730313),(170,100067035111527),(171,19344510362924130062434310),(172,15638012006),(173,463925193484681222),(176,88521357631584),(177,477431040806371334),(178,95668317397088),(179,106114550341728),(182,88521223381088),(184,1783450743219552262),(185,106113677893728),(186,7121298997547969658976),(187,1148555356684468320),(188,106113677860960),(189,118211795779680),(190,16577388646),(195,1049464070926041191),(196,70730720678055098707157137),(197,8523538487),(198,8523358255),(199,7971739661123613089759822809792518),(209,64874877411369),(210,64987622018051470791540791),(214,959376684947275873),(215,128108473950310),(216,8560081979954259320968),(218,92919941062758),(220,1004359347591594057),(221,100616656707686),(223,96218475946086),(224,69825498456070),(225,1405107578398996510662667724559684396912869382),(226,1053962173935091798),(227,15637749862),(228,16577650790),(230,463922444504809545),(231,119311307448416),(234,19646741853858783801057286),(235,26575978586),(239,9224403479381037998243),(240,116553870221367),(242,12214337590),(243,8523276314),(244,65289373785574159936569476),(245,6789122479187261112375),(250,17114783846),(252,140203504705719),(253,292768063324028934),(255,8449568162992805453977),(260,38053431420906724872986512315650859081),(261,15235047526),(263,1153052360450613406),(264,106114483200145),(265,1765436344710070278),(266,1153050712794071142),(268,1648386740300103743),(269,8560320675132556468377),(270,9408970003707848040544),(271,1805968741356404742),(273,16040452198),(275,1148539964730384480),(277,11207630870),(279,31132533327434184111890455),(281,959377234501804128),(286,3911146628528635772934),(287,8523726942),(288,1031441426750709913),(289,24741293473798),(290,106114751766686),(291,5704589318),(292,436899197540237344),(293,783719254499467401),(296,4353913543737100484646),(298,77380624121970927688400968),(299,12953460780),(300,1841997538375368710),(301,8560194579841554915473),(303,905329639786094688),(312,118210990497894),(314,7121271975399778410649),(315,1026937271796539457),(318,7969961829224621981798),(319,292764215637450758),(320,1031444725486919776),(328,7919673350),(330,1769979532192464978),(340,684616968791662616),(342,869299193029853280),(345,7859204788742070648872),(346,35667149065324635481489452),(349,59848580335907143879557144),(356,106115154387040),(357,125357748953229),(363,9076798001594171441248),(364,26911522906),(369,477436542123147333),(373,108312768168068),(374,16040058935),(375,117112149655684),(376,124805442584708),(378,1071984267616395360),(380,1153061705292783769),(381,127558718431433),(382,6510092319),(384,27179958362),(385,25994561772642005755756550),(388,8523595838),(389,1026932878649892996),(390,1153049061714173996),(393,9445602261634724921388),(394,58280559460436),(395,477902285892876022681290211369),(396,109962437927015),(397,14362935495),(398,7859218307787290353766),(399,125907840344166),(400,141304358510688),(404,58280827895852),(406,3911115092883669123078),(407,140203102093414),(408,3579073710003935617030),(409,3911142141423495331870),(411,8449581680390435315910),(412,436884901674196998),(413,255041944922787769951751127046),(415,14610393299268996825094),(416,633902376256418630102419955753),(417,77076142299425759340732512),(419,26575978593),(420,9076626847212990832787),(421,35737148006406),(422,8634121187518869840077),(423,7896071211305891586112),(424,574467352129663715093425496161),(425,26575937633),(426,120407396073604),(427,6778781702),(428,8560113501852042068070),(430,119311307055200),(431,1876070),(432,124804368728166),(433,436884901002887174),(434,29015916919841163460083718),(435,15089873537195483340806),(436,454917994229940230),(437,869289847181017173),(438,8523358256),(439,224852409786374),(440,139650862661687),(443,17248559200),(444,802216581217981576187151458374),(445,17249067104),(446,14027432032),(447,29016618026728600356716550),(448,16577765545),(449,14027399264),(450,60480052568134),(452,14026940512),(453,941364485729419361),(456,140753058799660),(463,828762948562657382),(467,12885426217),(468,6040133638),(474,9076829517442761146470),(475,1153061703950606438),(476,140202699579488),(477,14811038588914364519153670),(481,122610110759111),(482,9445764386822726983849),(484,15369314406),(486,69823350890502),(488,9076770979995400216723),(489,140202699612256),(492,463922444504834121),(494,31133418946813199529615398),(501,14610114065644726198278),(506,119311441764448),(507,653078574978752537),(510,119311441272928),(512,140202699120736),(513,122609976205408),(514,869299193029853337),(515,119310501748832),(516,977398781112287329),(517,56631493304364),(518,77379443773591873450606688),(519,977398780306587745),(525,6778781721),(526,7121298997547969486944),(528,255044967790932801663034269702),(538,53329334050822),(541,1026937271796375576),(542,7859218300091782922393),(543,12913288357932669026334),(544,1153040265822601312),(545,1153043564894748768),(546,1153043564894355552),(547,1153043564357484640),(548,999917878492004448),(549,1144036915529629793),(550,141304291393633),(553,55617339782617703767531593),(554,15369535657),(556,1144036915530088606),(557,140202632290479),(559,3342381),(563,9076766468696171503718),(564,4685909892270431715350),(565,3800452665933491224649),(566,8449568162991865798759),(569,532535),(570,100066832859181),(573,14811038588908866625470470),(577,64684910749630317695008790),(578,1153052358101770342),(583,27381211181),(586,9408663734191557730457),(588,1144045712696500327),(592,7416419872882147139680),(594,77380660758732454326886425),(595,1143983581363445785),(596,1031433178601300070),(597,9261337482330165682278),(599,9076870068531105128550),(600,1108014716520284262),(602,495452590638030889),(613,455617247499204227614418591817),(615,1153040265352839264),(616,5704622086),(617,4685905392519095156781),(618,140199075274854),(630,69822679711750),(641,905324141758062694),(642,1648386740300103726),(645,131407411396752),(646,17280937614768967170459658445016678406),(647,35738289102854),(649,95668317429913),(650,1017922379719188582),(651,89070240825369),(654,477431041477459974),(656,1148536116775272544),(657,14647156196772661592082),(662,1044961022799724757),(664,10604380207),(677,61029606965292),(678,1153038616085397600),(684,14610114067294798987270),(687,292768064330858502),(688,9445732879218729263200),(689,9445602264932790018144),(692,12953460894),(693,11879686302),(703,628945781908712744723743039585),(705,4686004477759217975386),(706,9445732883614561083488),(710,1153061708313116862),(711,62870636635070971071570060),(712,74355948493304303560368272),(716,1004417622379003936),(717,9445881498006969508009),(718,3689546995118029029382),(719,6778789894),(720,116558433886297),(722,140200686117008),(723,9445602261634725052560),(724,4362526726),(726,125908376895634),(728,3252489),(729,106115691372688),(732,14757800630218742456338),(735,9408825884121054503059),(736,378321062007554054),(738,3252501),(739,116558433886232),(740,116559775801369),(741,8191327264457341788313),(742,3219739),(744,3350811),(748,218256078159878),(750,3252517),(753,531481937547378695),(755,900805694293991495),(756,108314177724548),(760,89070240825351),(761,3252549),(763,14430150809),(765,7933059319583089098905),(768,106114550341785),(770,117108861190276),(772,905324692453531806),(773,125907571646597),(774,116556756066369),(778,8523358240),(786,9408663733092046102681),(788,1144003375592931454),(791,127558718496973),(793,1026909785281298532),(795,125357748199527),(796,89070912028804),(802,954852191243370580),(811,819744202422255670),(812,824254399589310608),(820,729666712316706840),(824,7933059319032393703527),(826,65288783422205408773849233),(827,1071965574308085862),(839,125908511531209),(850,108312365498509),(853,128657491853468),(858,125909316288644),(875,1053962173800874068),(878,106115154387046),(886,15302098985),(894,1031448572972048517),(896,15302197404),(904,15369674953),(910,109961364119641),(912,117661167190105),(913,1144024266716463193),(930,97318390276254),(949,1031443076219551945),(952,56629010030633),(954,900820541996081253),(958,9445602257235738861721),(959,224852409729030),(962,218255339962374),(968,53330676531225),(970,463924643527991334),(971,653663776060946523738429784088),(972,1153027620231028896),(974,905318643394617489),(975,8560230599291718385809),(977,56628540129302),(981,14497259667),(986,1269822),(987,9076770979996407218326),(988,1044931881914916873),(993,959364587500781715),(995,124809067012292),(999,14698610901),(1005,8634058127776761315525),(1011,57430765657765662059315344),(1012,1031425481348817032),(1013,876570),(1016,15235481813),(1017,69825498636350),(1020,1144019862763855927),(1022,869299194036560032),(1023,1153027618821636249),(1034,74356059178275094559613072),(1039,129208187396292),(1041,10805059646),(1043,1576329145188270110),(1047,1044961022799683717),(1050,1031443076219551949),(1051,1144045712361414830),(1056,9224480051020600803506),(1058,963835197349601287),(1059,1031443076219551877),(1060,125908377247907),(1071,56629211357225),(1073,125909249663177),(1076,7969822195093433688209),(1077,463926292795432998),(1078,47832917008409),(1082,125908377215129),(1092,4353877509441516658758),(1095,4353868500592994476102),(1098,9445602264933326987424),(1099,9445602264933259878560),(1102,4353827965997123420182),(1103,15772483813),(1104,15772459177),(1105,55617339989819574940057736),(1106,92369177649176),(1109,125355600674861),(1110,15302197293),(1111,105010273116201),(1113,125358554021972),(1115,131400163311678),(1117,217710416658476),(1122,1148539965468721306),(1128,38387305910397899165007878),(1129,8043753281628209881224),(1130,77378373718300619548393624),(1138,1270064575760547858),(1141,3800358068347996520473),(1143,1031422182612582563),(1145,129204428841123),(1146,6789181034780523896965),(1155,16846094549),(1156,8523276326),(1157,1783474932475453458),(1158,6789163013784072274065),(1160,572022028023201798),(1161,572022027553439750),(1162,1053962173263904832),(1164,1053962173263970376),(1165,9408663734191557648528),(1169,69826907979841),(1173,4362461225),(1175,4362330137),(1178,53330676416537),(1179,531473140380385299),(1181,64874877280281),(1183,69825498636343),(1185,4161200166),(1189,12214779911),(1192,116561655046169),(1193,31435318265738591692202009),(1194,4161200150),(1195,1157550457016320096),(1196,35736879570961),(1201,436884901003075609),(1203,2109588495269298967992738181750792),(1207,1053968221383336147),(1208,69826907955262),(1211,3691298838),(1212,69826371133527),(1217,116559507161113),(1219,14497259699),(1221,125908578640005),(1222,3173164278886158188550),(1224,531474789715075142),(1225,218255809781766),(1227,35667370430758769427931209),(1228,33249297426088779860983830),(1239,463918594066292761),(1249,47833118335001),(1253,218259836256262),(1256,972878685253345416),(1257,218255809724422),(1259,968391031162069145),(1262,35737819258921),(1266,139652204838937),(1268,1148555360443310255),(1269,139652204839009),(1273,15235457220),(1274,127558718496901),(1275,9408668240540568248489),(1277,218256078217222),(1279,31435650374687562141933576),(1281,3579091737048036671505),(1282,999917328065290387),(1284,1044941228704391337),(1286,16577790181),(1288,1144042962843959422),(1290,65289890294415920385376392),(1294,1044961021927170201),(1295,125908377215145),(1297,56628540153878),(1298,74356059205296692592320662),(1300,14430150857),(1301,38085258972452033805811718),(1306,368666),(1307,153138881817100294),(1309,63475874371180876157657220),(1315,64874877337619),(1324,139653278580777),(1325,1153047412648313001),(1331,1053968221517553861),(1332,1071984266475348105),(1333,55531846959110),(1334,1053967671761666148),(1335,378321062208929798),(1336,15369674948),(1339,7711207445555250233352),(1344,1053962174069383372),(1349,7919648859),(1354,7919648853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475566 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4247836705a9 0x18fc0e04031831a 0xa6c2af41c18552 0xd9e0e086868553) (w 0x1702064ca470191 0x102c2e04395948e 0x294024819708f2 0xe8631f83979446)) (q (w 0x3944b3820d0295 0x23ac4c643a581ce 0x14842bc8766877b 0xca43a884270826) (w 0xc0a1e3c4770816 0x8341e3822f046e 0x2fc1878759077a 0x128c23c86730182))) (q (q (w 0x12425a87710f46 0x69c2608555017a 0x2dc17b40bf8742 0x23c195877f0bea) (w 0x9426083a50076 0x69c01283bd131a 0xc0c1f9898c8607 0x128c3b8802508f2)) (q (w 0x155405e87a30092 0x2fc24481a70982 0x1261d089af0742 0x15943db876b0041) (w 0xe5a05fc3f90732 0x1182024c04901c6 0x252c0244303904e 0x14ba024c55504ce)))) (q (q (q (w 0x322195c38309ae 0xa6c3fc40c98322 0x15540cb80e8872f 0x19fc06086ae8743) (w 0x10041228563074b 0xef6190858d0772 0xfd42b283b9079d 0x1c2438583c78732)) (q (w 0x15a42b1867e8797 0x1a1c190858d0802 0x143411b8a2a87ab 0xf2c1de800909ee) (w 0x13f41ea80bd0182 0x252c48481a310be 0x2ec3b882af0532 0x8de13381a704de))) (q (q (w 0x9543cc822f0011 0x1adc0b980c106ee 0x130411b869b072e 0x69c13789090092) (w 0xe842aa87710532 0x252c0c88394845f 0x956071823784ce 0x15540d383a1045e)) (q (w 0xd40238966845f 0x217c2ca83a6806b 0xd1427588e4872f 0xd41098a2b0b9a) (w 0x17bc0c74035855e 0x3ac038821303a6 0x10bc01a807182a2 0x2f41f883970b1a))))) (q (q (q (q (w 0x68c42f804909fa 0x99c4a5826f1212 0x8bc3b882af0532 0x5462aa84c1034e) (w 0x55c042808b03a5 0x171c1d18236810b 0x69c11781510aaa 0x69c26080708117)) (q (w 0x10ac056829480e3 0xc0c124861f0c3a 0x1c401a845d0182 0x22c34d80bd07e2) (w 0x24240d1885f0092 0xabc133894b04de 0x13040d3822f0ee2 0xe8411b40358aaa))) (q (q (w 0xd40718555034e 0x100c037857c806b 0x1af2037c377085e 0x202038c6eb0022) (w 0x10c0398229070e 0x34c0e48271067a 0xfb4377839904fa 0xf7c37b83e70dea)) (q (w 0x5641eb83f10d0a 0x1bbc0e4846706c2 0x1a141ef86f707da 0xcd41d8408b87e2) (w 0x22c02681bf0276 0x34c18e865706c2 0x9c40e4827d08ce 0x1bbc1f8868507ae)))) (q (q (q (w 0xf7c37b839907da 0x1bea026c3e70dea 0xfc434281990482 0x1bdc1cc83ed0dde) (w 0x22e1f386f507be 0x1aec2368a6b0df5 0x1bd41f886850116 0x193c1f686ef07ce)) (q (w 0x7f4149404d809a 0x2f61b580088117 0xdba055c2b10155 0xc52069c45f0326) (w 0x4ee27b8a35082e 0x220a8c2530011 0x8040044157840a 0x186030800882b3))) (q (q (w 0x7ca0c7c2030011 0x7dc03241a383ee 0x6fe127800880cb 0x2202ec05d0011) (w 0x7b400441f183e2 0x7be0f7800883db 0x2202cc0590011 0x15ac00441f38fd2)) (q (w 0x806122800883fb 0x22101c2110011 0x23d400442058f32 0x84e47980088423) (w 0x22114c79d0011 0xc5c004422f9146 0x9062428008846f 0x22003c0070011)))))) (q (q (q (q (q (w 0x6240044245878a 0x9263a280088313 0x220fbc1f70b91 0x83c004424f876e) (w 0x1f603e8008841f 0x2209bc1370011 0x145c3344009877a 0x18e031818e84a7)) (q (w 0x63e24381f109e5 0x265a0f8c0a90b71 0x6241c542718986 0x6260a8862f14b6) (w 0x6860d481a10d75 0x14a213ec0110ded 0x43408b4293906e 0x2cc4e58352852b))) (q (q (w 0xac621383a8855f 0xc7a181c41b0ecd 0x1a3c40f8a11005a 0x135c17f83370502) (w 0xc0c18bc1cf0706 0xc7e0b9811c863b 0x16cc0408245051d 0xc7c08c8059027a)) (q (w 0x95c1bb82e9040a 0x1adc09ec0e302e6 0xcea18fc41b0ece 0x11ec1af823b012a) (w 0x83405989c3125e 0xb5404e875d05a6 0x1ccc33d831f0e26 0xc7e20d8767063a)))) (q (q (q (w 0xcd618f867b0695 0x13641418a0902e9 0x142c17a417584ba 0x116453384470712) (w 0x6c217ac4d906ee 0x18a41c4808100a6 0xbd420f810d0ac2 0x9741bb8113075e)) (q (w 0x27426c89f502e6 0x18a4240852c8227 0x27d4089810b0212 0xdf4297410b89b2) (w 0x45c06b80648227 0x1adc0b989f50216 0x97426c811301c6 0x1c4c1bb81970da2))) (q (q (w 0x106c3b3831f066a 0xd1a06bc9e5063a 0xea2085c4f70bb2 0x35c0d8c4270cf6) (w 0x13dc2ec807a863b 0xf43cf838a80f7 0x287c22a8a5b060a 0x1134116876709b2)) (q (w 0x19ec16682d5055e 0xc7405b87550da2 0x1264294403d81ae 0x228410181590716) (w 0x97422a835f060a 0x19ec085820389b2 0x147427a8767143e 0x1c4c213867b0216))))) (q (q (q (q (w 0x1adc3aa80b3007a 0x35c18e86d1016e 0x35e0da81dc807b 0xebc08b810905e9) (w 0xbbc1d5829507ea 0x14c03280d70c52 0xddc12e8113062e 0xed2032c4d913ea)) (q (w 0x35e3e1853d0456 0x6d4477853d0769 0x3040d180d70c52 0x11643ae80df083e) (w 0x111c10a83f50786 0x1dc03a83890882 0xf40a380e300ca 0x13644fa837704ce))) (q (q (w 0x1d5418b86b7027a 0x10fc1e04065816e 0x10443ae81230622 0x284430f809d12aa) (w 0x22842ec80ed01ca 0x1adc09e80650166 0x19ec12e84d90226 0xc5c3918733007a)) (q (w 0x155407180b70eaa 0xbcc53b406586ee 0x35e1fa817b0882 0x35c3ae89af06bd) (w 0x194368803b0992 0x1ccc01e814706ee 0x2dc3aa83170e46 0x70a032c37101c6)))) (q (q (q (w 0xc440a6832701d6 0x1d7418d84a9097e 0x5240a787330cf6 0x27407187230032) (w 0x27cc24940d785e6 0x2dc3aa831701ae 0x19437f84d9007a 0x74c11a805881af)) (q (w 0x299c0cf8081052a 0x88c31482ef1476 0x10c00d84b100e6 0xc44007802f02fa) (w 0x1ccc264809d0eba 0xc9c1878307062e 0xc5c39984c905e6 0x35c368803b14e2))) (q (q (w 0x1ccc01e81470d6e 0x2dc3aa83170e46 0x3e03286ff01c6 0x3c38981970279) (w 0x3742d9401b8d6e 0x6c368825d02ea 0x19437f800f0e26 0x6e253800f8606)) (q (w 0x1d540698a1f0405 0x54c389867b0856 0x1d9c01e800f0d6e 0x6c4368401b8036) (w 0x1672007c00f0036 0x134200dc18506d2 0x10ac0bc80070c86 0x5201ec3a3019e))))))) (q (q (q (q (q (q (w 0x56c54a401586ee 0x10e2148551016a 0x62c35740658c86 0x1ce0fa81c90d6e) (w 0x194067c35f0dd9 0x1adc1bd824e81af 0x1a8c306842b09a2 0x190c06b869d007a)) (q (w 0x24201ec0650746 0xbb42574065837e 0x135435b81c700e6 0x246150811a80e7) (w 0x190c00880d78cfe 0x1cc35084d50d6e 0x140c06b40dd8d46 0x145406e83b30636))) (q (q (w 0x135435b80730d42 0x1ce10586a30c86 0x1c02048c0910255 0x106a039c07306be) (w 0x1acc143867f055e 0x71c0a8835f03b6 0x33c34e86430376 0x1a8c32185a8819f)) (q (w 0x33e06786a101af 0x20bc31c80a30485 0x1ab40cb869d035e 0x66c359802f007a) (w 0x33c03981930c86 0x15644fd837e805f 0x1a9c1f0848280e7 0x19fc04c867108da)))) (q (q (q (w 0x1cc0a48121024a 0x190c13f82cf0d42 0x1a7401e802f0d5a 0x117a039c6a3046a) (w 0xa7c118823904b2 0x1a8c32182d305aa 0x3764fd8170819f 0x1f3c29640eb86ca)) (q (w 0x262c3d586390902 0x3b626c803d0d5a 0x19fc0cb835d0d3a 0xfaa084c03d0d5a) (w 0xb4408489fb053a 0x1a8c32180cf00e6 0x54c1f8807a80e7 0x1a74236867f0166))) (q (q (w 0x190c25f84c10d4e 0x1a8c01e86ad005e 0x1c44356407b80e6 0x29c435640cf807a) (w 0x258c0334109807a 0x24c11e81fa8237 0x3b41fc86af0bce 0x1ec01e86ad0d3a)) (q (w 0xfb4018811b0cfe 0x13dc32180cf0d4e 0xbcc351802f00e6 0xc52039c1970212) (w 0x16fc357407b9322 0x1adc2ce81810f2a 0x120417880a30122 0x1244533830708de))))) (q (q (q (q (w 0x228422a86a70042 0xbc3218a1f09b2 0x1a8c01e86ad0912 0x35c35080730396) (w 0x24e0d3839480e7 0x6441ca89590295 0x69c2878a230546 0x35405f40d78aa2)) (q (w 0x24ac49781d4817f 0xf841df40ed8322 0x21d42a886a70bce 0x2fc05280a90d5e) (w 0x1adc076867f0b82 0x35c35080910322 0xf4356802f0c86 0x1ce35180730d3a))) (q (q (w 0x15ec18484130a95 0x11c42a88a8a814b 0xbe03986b3005e 0x1acc27a803d0629) (w 0x1aca017c02f00e6 0xbc32180730b3e 0xf443a86ac805f 0x1cc21a867e80e7)) (q (w 0x136403440738c86 0x1294210867f0d3a 0x62c35b8595065e 0x9c2034c02f0c86) (w 0xf72035c06b1112 0x14142c68217085e 0x3434e806b09fa 0x179c1bc837306ea)))) (q (q (q (w 0xafc2ca832f097e 0xbc01e86430d6e 0xecc18d86a70912 0xe3420783aa80d7) (w 0x160c265846b050a 0x1a4350806b0866 0x75c18085f30c6a 0x109c01e86ad005e)) (q (w 0x1cc18d86a709ee 0x64c53740698766 0xf43218a3501a6 0x10d42fb867e80d7) (w 0x1abc01e86ad0c86 0x1a3c357406980d2 0x1a41f683df0d4e 0xac2034c03d0d5a))) (q (q (w 0x17741a340738c86 0xc053819d0fd6 0x7c427182d88007 0x14d40c0833b093e) (w 0x109c001815b0b3a 0xf2425f803d0c86 0x1a9c03484890d3a 0xa4a001c073019e)) (q (w 0xe4424880970b2a 0x55c22a84d90d4a 0x4143bf4069837e 0x117c51a8193062a) (w 0xc01e864309ee 0xd1445d40738032 0x19fc05983a913a6 0x1a7401a86a1011a)))))) (q (q (q (q (q (w 0xbc1bb84890c86 0xd7c03980190006 0x25c1228068812f 0xc039837704ae) (w 0x82001c02f0032 0x95a00bc521002e 0xc359806989f2 0xa0c3804073805e)) (q (w 0xafc001845b026a 0xb9204bc073005e 0x1cc15f859502ce 0x8744f44073805e) (w 0x1aac1be856700e6 0xbc0fc809707a6 0xbc2ca834080e7 0x9ba04bc0730d42))) (q (q (w 0x69c27e82550012 0x1ac04b81770092 0x1a842aa802f007a 0x874113400980e6) (w 0x15c42b786ab06fa 0x1acc034802f0012 0x13a004c02f0006 0x5c35785e7039e)) (q (w 0x59c27e803f070a 0xf4356845b0b1a 0xbc2ca80030d66 0xe0c2cd80fe802f) (w 0xda027c595039e 0xf941e0804f0bce 0x10bc1dc86af074a 0x1ab41a1867f002e)))) (q (q (q (w 0x1cc3508555007a 0xbc004869d04ba 0xd741448674802f 0xdc1e383a4806f) (w 0x16940b3826d0176 0x1a7400b82990582 0x1cc35085550012 0x26017803d0d5a)) (q (w 0xc35986430b3d 0x153c14840098012 0xc3598643002f 0x1a6a001c0090d6e) (w 0x5cc0014009801e 0x15403a80e0805f 0xf60368754806f 0x19ec43a82470ea9))) (q (q (w 0x156188807a809f 0x25bc1f0835f09c2 0xd7404e83ab0eba 0xac43aa87330032) (w 0x296433d804f00da 0x6f40f688ee809f 0x13e027800880d3 0x1b4437f807f0011)) (q (w 0x12c32c406b809e 0x1b60b2810101f6 0x16b2039c67b06ad 0xd741d581330412) (w 0xf8425480430eaa 0x6433d87330636 0x1cc3b380990766 0x1b4437f807f0e26))))) (q (q (q (q (w 0x5b40014043809e 0xa1c02184a100e7 0x2437f804f0da2 0x7fc53587668087) (w 0x3c34d80430cf6 0x25e02786d10dfe 0x266021867b0b3d 0x136410d89f50c51)) (q (w 0x4cc02786d10dfe 0xc6c04c87670952 0x1a6c00880970766 0x1bfc02786d1001e) (w 0x10c4f5806b0e26 0x18bc0aa8062801f 0x291c085835f0406 0x78c0ed804b033e))) (q (q (w 0x99c144825d00be 0x1d5400c84d9143a 0x1d9c33d800f0856 0x296c2bf85268087) (w 0x13641af81510c5e 0x1c4c22683311142 0x13643aa8a1d0086 0x19ec3b384270856)) (q (w 0x11cc0074043801e 0x19ec2cf8042809f 0x17e02581ea8087 0x1ffc027c04f0e25) (w 0x13a031c04300e6 0x10e031804306ee 0x6433d809306bd 0x1d9c1d1819101c6)))) (q (q (q (w 0x10c368800f0332 0xeaa004c009007a 0x24fc364400f85de 0x10e1d386bc807b) (w 0x1342027c64709a1 0xe438440638c7e 0x1c3c13b875080d7 0x25e0b080028127)) (q (w 0x27204cc2330005 0x38c390895107e2 0x2fe0b580028153 0x218c1cd881f0389) (w 0x109c2a540cf85fe 0xe6403c80b081af 0x474001407981b2 0x2be05780f881c3))) (q (q (w 0xe6c07cc35d0755 0x19cc26880bc81f7 0x242ca82f8817b 0x1d642fb875081ff) (w 0xa641bb87f30856 0xa2412e87fd0efa 0x3fe00180ff02d6 0xc52080c3b90011)) (q (w 0x41627a848b1516 0x54c1f88023055d 0x151441a41098836 0xcdc40f800b069a) (w 0x73c17f838309ae 0x37423d400b8502 0x1b04188832481bb 0x28ec040411b8d92)))))))) (q (q (q (q (q (q (q (w 0xa340db81b30a8a 0x13640f981dd0922 0xc1c029835f0236 0x8e40478a7105e6) (w 0x39c06e808312b2 0x8b40118003025a 0x27439082d5041a 0xb4c07182cd0016)) (q (w 0x21c49780dc811f 0x8c106808f01de 0x27439082d505a6 0x4ea047c0e30016) (w 0x3cc1af40e7816e 0x46e013866b0cb6 0x18b4216834509f5 0x47608480b70c2e))) (q (q (w 0x1bbc10f8a3b0a61 0x10b407980590c32 0x13845338523052a 0x25dc0c280030a3a) (w 0x5fc18382ef0302 0xc1c1298a8b0f0a 0x1e14538817f030a 0x39c08d835f023a)) (q (w 0x51c0a7814901ca 0x38c005809d011e 0x23e0598019016e 0x292072c37b0011) (w 0xa842a7843b0912 0x5241dd82d081cf 0x199c169818d029e 0x12079c0e70542)))) (q (q (q (w 0x39c07180f31046 0x234449140f38542 0x13dc11c86c70022 0x153c0c68667046a) (w 0x39e0e0836d01ce 0x39c08dc4730de9 0xfac19f82d281cf 0x4760c689591326)) (q (w 0x1852075c14901d5 0xb4a090c0e7029e 0x3ae33380e701d6 0x39c07589fb067d) (w 0x39e09080f30cce 0xe2052c54f0149 0x15d416680e7089a 0x4243a84039831a))) (q (q (w 0x844117864481cf 0x16c1a480750096 0x46c0fa82870376 0x39c34880390012) (w 0xc11487288097 0xd2448d819f10d6 0xa1c2b3801104ca 0xe400481e10dea)) (q (w 0x18940a0824880b7 0x159c14382630366 0x67c3ca872880eb 0x191402281d900fa) (w 0x11c4143801100ea 0x2402d811b02a2 0x39c348804b0072 0x1d4427c88b30ea2))))) (q (q (q (q (w 0x16e1bd806a8097 0x12a01fc03f0011 0xb3402d406b86be 0x10202dc0390012) (w 0x27c20480030a26 0x27dc00883b3005a 0xe4004891b050e 0x106025806b00b6)) (q (w 0x1914066890d0005 0x2448d8041092a 0x762020c2870072 0x24dc13983630492) (w 0x102418880fd13a2 0x191402286fd0e52 0x1042a3826504c6 0xa1c00883b307be))) (q (q (w 0x1ac2a8804b0cce 0x21c4ff404180b6 0x136424b83bb05e6 0x167203ac1cb097e) (w 0x12c24486670166 0x11c21788c480fb 0xeec36b838d0206 0xbec29a829709c2)) (q (w 0x1d439484db00ce 0xbf4169829d0306 0x199c03e82d508f2 0x1ac2a880390012) (w 0x12c02d81530396 0x16c02085a10d22 0xe6020869103ee 0x1b1c02d86670561)))) (q (q (q (w 0x10ac01cc11b0072 0x9c4bb864e8083 0x644884027804a 0x29415583ba8097) (w 0x3ba02dc11d031a 0x11c14b8535024e 0x3740c18185010e 0xbf4076829b0b3a)) (q (w 0xb543c8820d084e 0xfc433980b302a6 0x186a023c0190212 0x105c21681070ba2) (w 0x3b42ce8183052e 0x19cc02380b3125e 0xd2c023c0b70212 0x11e023819b0ce6))) (q (q (w 0xe41f8800b0151 0x22035c047016e 0x23c023407587a6 0x19a03ec0b70072) (w 0x48c0e8809504a2 0x122406e805b054a 0xd7c49a8791041a 0x54c011810b008e)) (q (w 0x1f400c806b0166 0x6042a5849e80b7 0x122402d823b0b3a 0x42c023835f126a) (w 0x2cc0a98023084e 0x16e03e801900d6 0x11e423b8785068d 0x8c023835f00b6)))))) (q (q (q (q (q (w 0x1f403580b302a6 0x19e1af804680b7 0x103c212844f0899 0xc643e7810d0312) (w 0x299c29f854505d6 0x12440bf82ff060e 0x13042ce8497113e 0xb3402d84b700ce)) (q (w 0xe4023848901c6 0x8c0858003016e 0x1f403580b302a6 0x11e00c80c88047) (w 0xe202dc0390e11 0x9dc01c40678c1a 0x1f6142827480d7 0x97a043c15114b5))) (q (q (w 0x136410d408f84ba 0x1b6143806c813f 0x33a052c5530299 0x99403c40c98a8a) (w 0x33e1f084ca80f3 0x2206ec55d025d 0x159400440e78ace 0x3b62b7800881d7)) (q (w 0x22077c5710011 0x165400440f383ea 0x41e2c0800881fb 0x22084c5090011) (w 0xafc004411b8a22 0x4862278008823b 0x22091c2c70011 0xb040044125858a)))) (q (q (q (w 0x4ae1618008824f 0x22096c3210011 0x1634004412f8802 0x4d62c480088267) (w 0x2209dc58b0011 0x15d401540098b0e 0x4f62ba844a8057 0x11320a0c5750ae5)) (q (w 0x43400141498aea 0x45608a8002821b 0xa030c0610005 0x5bc001414b82d2) (w 0x17602e8002829b 0xa02cc0590005 0x574001414f82be 0x46608c800282a7))) (q (q (w 0xc9a001c1170005 0x38208bc31107c6 0x25c0fe415d8596 0x38204bc52f088e) (w 0x164001415f80b2 0x59e01f867682c3 0x5a614480bf05d1 0x11d20b5c14d0101)) (q (w 0x29b20b6c01904d6 0x2020b7c0ef01da 0x1a2a093c12b024e 0xb5a095c95107d2) (w 0x220b8c10101d6 0x2462004c10101d6 0x4d20b9c0ef01da 0x1c3a0bac0e7024a))))) (q (q (q (q (w 0xe20bbc6fb13ba 0x5741d8417b816e 0x98407e82e682bb 0x5fe011870a82fb) (w 0x4ea0c0c4730df5 0x4bc2e541858202 0x39c09a418987fa 0x62a0c6c1090317)) (q (w 0x1cc224418b823a 0x66e32980168323 0x31c37d419d8e1e 0x28c319804506b2) (w 0x1a5c33984270216 0x1b2051c4f70046 0x11cc37d84ab02ea 0x12bc051835d01ca))) (q (q (w 0x13443a888ad038e 0x1a5c33980f3007e 0x49413c40a38046 0x5942c2808081e7) (w 0x53410085a682eb 0x149a0d1c313029e 0xddc38741af807e 0x6ce01782e48363)) (q (w 0x5820dac0b70ea1 0x58614c81270f6a 0x5720dec0070e1d 0x6943ac415d86ba) (w 0x15340ae869710da 0x1d440b082990032 0x696387802f037a 0x69437d815f0b65)))) (q (q (q (w 0xbc102870f005e 0x91c366415f8e1e 0x1641c481fd0b1e 0x1bec09181250102) (w 0x1a5c039867308e6 0xb3404980390046 0x2d4214801a834b 0x1b34008838f0a6a)) (q (w 0x8c34b80190ce6 0xc340508186837b 0x2040fe8a6d00b2 0x46c01f812f00ea) (w 0x1cc09a813b0212 0x1bec0de81cb01ce 0xb3404981a508e6 0x57c01c80230d2e))) (q (q (w 0x4bc083820e8073 0xe40b7837d088e 0x1a5c03982cd0126 0x57a01cc15f0046) (w 0x234c00140a188e6 0x49404080590136 0x2440a1807300ea 0x110433980a10df6)) (q (w 0x1cc01c835d088a 0x26e0af80230d2e 0x24403a818d14d9 0xd6c04d80a10df6) (w 0xec42228441120e 0x1a5c039803906ba 0xe6339815f0046 0x26e0df828305bd))))))) (q (q (q (q (q (q (w 0x1642050c1b10071 0xe2083c28710d2 0x19cc050809112ae 0x2863a8842b0073) (w 0x1c3c10281610e1d 0x14f406f87c28287 0x4cc31981350242 0x7b40b78a6d0316)) (q (w 0x18402e81ef044a 0x2840ab8159022a 0x2041008127017e 0x1c3c0a1814d029e) (w 0x1b3202ec70f01fa 0x68c14180618752 0x19cc21389130df6 0x17438780390032))) (q (q (w 0x16cc04d80608143 0x16408181e70df6 0x109c33980e10232 0x18601c870f00ba) (w 0xe7c3048637093d 0x1b3404a801b0a96 0x244c05983a90df6 0x1a5c0408207084e)) (q (w 0xb6c16e814d029e 0x19cc0508061017e 0x17438780390032 0xa1c15886cc8037) (w 0x1a5c01c86730302 0x1d6202ec01b0046 0x29419440618bf6 0x54421e839f0e5e)))) (q (q (q (w 0x19cc15884270d9a 0x60402e80230d2e 0x18400d80390082 0xe4020805d0302) (w 0x18600d80230d2e 0x1b343f380f1026d 0x60409286730562 0x52c0a980810072)) (q (w 0x6c011869700c2 0x35c4bc405d80ba 0x10bc06b857880c3 0xe641fc80d5079e) (w 0x1bec03087590ada 0x19cc02e8067079a 0x8c34b80390032 0x19cc268401b8036))) (q (q (w 0x1763a880398036 0xb9c14c805f024d 0x65c366828904ba 0x17e00d80bf01fa) (w 0x4040018045015d 0x4e422282cb0616 0x5dc36689570a9a 0x6c039835d0762)) (q (w 0xe37d805d00be 0xc37d86730671 0x1bec00d805f0e1e 0x17e09681ae8007) (w 0x17a04ac1b50d2d 0x17a04dc4b70c6e 0x266202fc25d038e 0x30443683110432))))) (q (q (q (q (w 0x2840b887588143 0x4a402f86310042 0x26c0c980b30bb2 0x9742a6872f0152) (w 0x4b40178095115a 0x8c387801b0ce6 0xc34b84350d2e 0xe37d801b0ce6)) (q (w 0x3fc33983cd0e1d 0xc37d801b115a 0x22b405e875080bf 0x8c387802f0036) (w 0xc5204ac05f0d2e 0xab427b829912e2 0x22b401780950746 0x17c34b80230e1e))) (q (q (w 0xe001801b0032 0x17c04ac4350d2d 0xe001801b0ce6 0x6a02fc54d02b9) (w 0x47444b409b9156 0x41a057c12d005e 0xd744c3806d024a 0x174011869700e6)) (q (w 0x39c04d80af0e1e 0x8e411e405d8006 0x19cc0a382d505a6 0x6c02e870f09ee) (w 0x24dc0c98a3680db 0x1cbc188811f146a 0xf7c051806d087a 0x8c34b8011050e)))) (q (q (q (w 0x6c00c86730e1e 0x1d4404d805d0006 0x34c34b40398072 0x19cc04d803900fe) (w 0x33a01cc0030036 0xc6c397851509a6 0xd741d9843d0fe2 0x1a5c0398011050e)) (q (w 0x1c3c04980230746 0xe404d80030036 0x17604d80030592 0xe400d86730061) (w 0x1fc04a403980ba 0x26c02e80390e1e 0xe001801b0ce6 0x2d44e5401b8332))) (q (q (w 0x10a427a81d70c8e 0x133a01cc01b0006 0x17a02ec40701ca 0x16c02fc07301ca) (w 0x13e400140398072 0x24e092813280db 0x1af401c80230d01 0x424004401b8036)) (q (w 0x46c049400981da 0x2d421480f48073 0xc02d86530127 0xfe01f8240812b) (w 0x1c204dc1bb02cd 0x412038c5530aaa 0x661d180030032 0x6dc0794095812a)))))) (q (q (q (q (q (w 0x13e404a40a381ce 0x9c04940958006 0x176039805c8127 0xf6c01f80dd021d) (w 0x1dd40b3403f8022 0x17418d803f0972 0x441ed8553108a 0x58a01fc05b0126)) (q (w 0x10a405a84f5032a 0xfc02ec0b70c7e 0x111201fc0e500b6 0x39408083fd00e6) (w 0x174001801b007e 0x26a00dc05b0006 0x6a01fc31b021e 0xd5a00dc05f00da))) (q (q (w 0x8c00d80030c7e 0x95c46a401b812a 0x814017816080bb 0x6c017805f825a) (w 0x49c1c484408037 0x6a049c179025a 0x95c0d9401b80da 0x32c1318a24812b)) (q (w 0x6ca03ec0d100fa 0x6fc0d9409b823a 0x2f60758184816b 0x167a060c42b00b5) (w 0x2dc02d40cb8ca6 0x6c065800281a3 0x171400080b88197 0xe8c000c3530b3e)))) (q (q (q (w 0x8c00d80030182 0xecc00840b98196 0x1a1201fc6ef007e 0x1f404040c18046) (w 0x474073860102fa 0x934173407d850a 0x23607e808c8197 0xb84174814d024d)) (q (w 0x35e0a7816a81ab 0x49a06ec1bf02d1 0x35206fc29907ee 0x3c607e80d584ae) (w 0x167c3238283004d 0x6c00180b90332 0x6e03680b901e2 0x3ac07781210275))) (q (q (w 0x6c00b80028173 0xc0cd801a81e7 0x11c42f1801681eb 0xc25c801b0a9e) (w 0x40e02c85b281ff 0x83a061c0c30189 0x1b400340c589fa 0x64035819d005e)) (q (w 0x5c00d40078036 0xc00c80070cce 0x3ca00bc42b000f 0x1640ab4019804e) (w 0x95c16f85b30037 0x242a035c0bf050a 0x1b74323406d815a 0x66407f801901e6))))) (q (q (q (q (w 0x200cc0f50006 0xc00380170046 0xe24480018032 0x4f2003c35f0001) (w 0x136c0004017827e 0x2b617f80008033 0x2079c4d90001 0x120400040f588fe)) (q (w 0x41624b800081ff 0x2083c4910001 0xc140004115860e 0x47e00182f68233) (w 0x2092c4d70001 0x7cc00041358926 0x4e65068000826f 0x209ec8490001))) (q (q (w 0x211c000413f94ce 0x52e43a80008287 0x20a6c98b0001 0x287c000414f913e) (w 0x57622a800082a7 0xad2043c0870001 0x182c000415f8006 0x58e236800082c3)) (q (w 0x20b3c0030b39 0x29c400041698a5a 0x5be00182e282d7 0x204fc09f0001) (w 0x18bc00041778ed6 0x606195800082fb 0x20c2c3810001 0x1a4000406580ca)))) (q (q (q (w 0x61e450800080d3 0x2006c00d0001 0x324000418b83be 0x2e00580008193) (w 0x2001c00300c1 0x48421240018d6a 0x1f3c1aa840f021a 0x254a030c2ef01de)) (q (w 0x1e41aa41218992 0x63608a81ac80f3 0x36450280170161 0x5e132839900f2) (w 0x13dc213816f0241 0x10d401486470cb6 0x10d40cb864680f3 0xf601e86ba8243))) (q (q (w 0xeac50a803703d1 0x740ab4037829a 0x9c21a401d820a 0x134421a8690820b) (w 0x2dc031416f8cce 0x66632984d0832b 0xddc1c182570a5d 0x1761bb805c8337)) (q (w 0x1b1a0cec197009d 0x109c33381a38752 0x16c05b8366834b 0x2b6056816a835f) (w 0x14fc2a380f51081 0x25dc036829681eb 0x56c0d481830a6a 0x24ec21380b302ce))))))))) (q (q (q (q (q (q (q (w 0x199c21a86f5006a 0x1b600385510d22 0x76c32282211029 0x4e402b815904b6) (w 0x640df828302c2 0x10d403684270346 0x10ac05686910cce 0x52c01a86c680db)) (q (w 0x1c03282cd03ca 0x3840818236815b 0x52c36384c1015a 0x19600380bf00ca) (w 0xa24028825d03c5 0x52c3634051824a 0x146032819700a2 0x1fc03e80fd0195))) (q (q (w 0x196003811d050a 0x146036842b00a1 0xbc02e80190335 0x23c04c86c68033) (w 0x6600c819500bb 0x13a036c1250335 0x64036805d0592 0x2c002401980a2)) (q (w 0x540288019005e 0x14c0ee400580a2 0x4540ac805902aa 0x974002815d02ae) (w 0x3cc0558015800e 0x6616681e5004e 0xa644a1819f03b5 0xa2416681e5080a)))) (q (q (q (w 0x13e12e80f3017e 0x3cc00e40198032 0x14600281bf003b 0x64028804f02dd) (w 0x13e09088a48033 0x9c16681e509da 0x13b40f2405d8032 0xf2036c027059a)) (q (w 0xf603681970bee 0x109c0428a030659 0x15dc15c82b709fe 0xfb43b881a70092) (w 0xf439486f50d8e 0x141668319004e 0x1c02e80e30032 0x14c0158a688033))) (q (q (w 0x57409b8187022a 0x196c21a403d800e 0x43405840498d16 0x17a417580d90026) (w 0xe640c683af0232 0x34c3494013830e 0x4c33540538026 0x124229805700a6)) (q (w 0x3cc12e8a09007a 0x64002807f0506 0x10d400e4013800e 0x4c12e86670d22) (w 0x4e00c800500fe 0x281407a841f0161 0x4642f4801701b2 0x840c681ad0c0a))))) (q (q (q (q (w 0x5e003856d0732 0x51201ec0ff020d 0x2242d9808101b6 0x50406b80590846) (w 0x62c109806902ae 0x5a024c0ff04c6 0x95c0244017800a 0x5e00b856d0732)) (q (w 0x4f410987cf1501 0x103c12b818d001e 0x3e00c8017000a 0x1c740cb80790d01) (w 0x3e0078013000a 0x5e00281970d81 0xa1422981970565 0x5c00380050042))) (q (q (w 0x4c00c800f00d6 0x3e2158013034a 0x3cc009c01500a1 0x1a00ac0f1051e) (w 0x3c00a4017806a 0x14ac2cc81328033 0xb940a380d70236 0x1438e80fd04ae)) (q (w 0x660078019023a 0x9c08580a71469 0x35a024c019006b 0x3cc12e82e71412) (w 0x47407e804f0506 0x660248019001e 0x95c172801b024d 0x3c01a80bf01fa)))) (q (q (q (w 0x3c00c808d0032 0x2d42d98012801f 0x21c1c480f301ba 0xa64025401386ee) (w 0xddc00981b30c8e 0xcca00cc257001e 0x8fc2bd84130262 0x154427b852709fa)) (q (w 0x3cc1bb801b800e 0x1bc222403584ba 0x191c26886c707ea 0xddc2a8802f006a) (w 0xd60038019001e 0x1b24079825d0035 0x640078377006a 0x2a409586908037))) (q (q (w 0x10e42688314806b 0x13dc29384fd0af2 0x1c1bb8551004e 0x3c079825d0592) (w 0x12e27b807a8093 0x191c027c31109a2 0x154400780490d82 0x1400d83b30e42)) (q (w 0x57a00cc0070032 0xf8418c85511322 0x1400986c10622 0x22dc2934013800e) (w 0x107414c80070aa2 0xddc079825d0512 0x191c1f0804e8093 0x154400280490d82)))))) (q (q (q (q (q (w 0x6c00c80070026 0xe240624013801e 0xa6415e85b30af6 0xddc12b81b306ee) (w 0x6cc45781e48033 0xb341bb82570032 0x65c0038551000e 0x54009c013001e)) (q (w 0x4c09682570136 0x4e409d4015801e 0x61c48c80750033 0x4b4089817301be) (w 0x6e003800504ba 0x3609383890019 0x14345801b0ddd 0x4d200dc00f0026))) (q (q (w 0x2405c853f0fb6 0x1c0108171017a 0x1d407780188013 0x660048187038a) (w 0xe8c1ec842f0819 0x18c409480a10b82 0x6418889370bb2 0x64c01784bf0aa2)) (q (w 0x97408980090e42 0x1c002812d01e6 0xbe094807a8033 0x1a1418880b3016e) (w 0x2439080190dee 0x3cc0898551000a 0x64c013825d025a 0x4b40064009800e)))) (q (q (q (w 0x1c840b88034801b 0x2200cc0070042 0x3cc00a801b001a 0x3c057800f0026) (w 0x5c44c140098026 0x6e00380050042 0x191c05b8193005d 0x6c36483110166)) (q (w 0x1b0434080190aa2 0x540048007000a 0x352004c00f0026 0x72c1478197025a) (w 0x5600780130012 0x47409681970129 0x4c00a800f0012 0x14cc0dc81328013))) (q (q (w 0x154413587950532 0x3444a4015800e 0x360bc812d0512 0x5d200dc17900bd) (w 0x1702017c3fd0312 0x7340d0838f0726 0x10bc08086c9002a 0x5600386470266)) (q (w 0x266425182690115 0x1c2a8831107c2 0x1b24080802e806b 0x5427e811b006a) (w 0xc6401086c101c6 0x140cb812d000e 0xc44061889c802b 0x5b436481930356))))) (q (q (q (q (w 0xd741fe80830d8e 0x24c14c812707ae 0x65c3608647002a 0x3400d80050aa2) (w 0x3400d8475000e 0x19400780090026 0x3c009800902f2 0x5441ad8350800b)) (q (w 0x3cc0a9808702ba 0x1401187028013 0x1bac00b86bc801b 0x4140048023000a) (w 0x1414683670292 0x45a007c09d0013 0x57409b82f30066 0x5fc188804b000e))) (q (q (w 0xe8c1468557001e 0x2c054800d097e 0x1c00283670012 0x1bac4d786bc801f) (w 0x21b2009c005000e 0x5fc00980c1054e 0xd9c004800f013a 0x2600281af000a)) (q (w 0x149c1c580770055 0x5440a98119030e 0x1c079808702ba 0x143298434801f) (w 0x1402140138046 0x524009800f0046 0x1e52009c00506ce 0x4440bf81170f72)))) (q (q (q (w 0x45408382eb08de 0x6140a8803d05e6 0x3425f802102ba 0x1400380f30016) (w 0x27402a817e802b 0x3400a83a309ee 0x1c00580a90aae 0xd9c0098009000a)) (q (w 0xbcc0b54009800a 0xec04e817f022e 0x2c00684bf0d7a 0x240118005000e) (w 0x34400283670026 0x1092004c00506ce 0x4030810d00ea 0x45409f853f0a8a))) (q (q (w 0x54c0a7803d020e 0x10c00480f302ba 0x1434380d1000a 0x25c09781fc801b) (w 0x39409283830302 0x454030813e8027 0x5740a9814f007a 0x3200ac00901e6)) (q (w 0xac434040178046 0x5600b863f002a 0xc442a880a500f5 0x5c3458693000e) (w 0x2c010801902e2 0x1c1d18009002a 0x260048012802b 0x1a02009c1510039))))))) (q (q (q (q (q (w 0x18fc0048013048e 0x1040bd805b00c6 0x26002800d002a 0xa1c067400d81c6) (w 0x1c2c49f84330dd6 0x1af40b187030bee 0x4e00280070012 0xf3400182b30d75)) (q (w 0x52c00780210c8e 0x19aa001c0070012 0xc4012802908d2 0x52400980030bee) (w 0x57a001c0050012 0x58c38185f7069e 0x53c0be89150822 0x24002800701e6))) (q (q (w 0x1c0b18703097e 0x5a2007c009000a 0x50c1e887cf0002 0x84075839907f2) (w 0x2435e81630003 0x42a009c007000a 0x4c3858311126e 0x58c38180710ca6)) (q (w 0x1c00280090d7a 0x1af403880f3001e 0x3e00480050006 0x4fc08480ed031d) (w 0xf443e783ad05d6 0x3ac1cc83f90286 0x1c004814b0042 0x19ac2d486f68027)))) (q (q (q (w 0x1c0a580210566 0xaa401f40158012 0x240a5865b0d82 0xc44447815e802f) (w 0x154400a8017097e 0x3c00180070026 0x240a58000802b 0xce401f4001800e)) (q (w 0xcc200bc0090cb6 0x66004827d0cd6 0x16c408f800d0f2d 0xc441a3801b8be6) (w 0x400b84bf0032 0x109c0a583a301e6 0x5e004800709ee 0x1aec00d83110575))) (q (q (w 0x1b0432380c7068e 0x109c27b80170632 0x1c0a580210746 0x540018009001a) (w 0x58c3814003801e 0x1400480070d7a 0x1341e68000801f 0x58c008865b0e56)) (q (w 0x241f683df01e6 0x28a43644001800e 0xfb400780010d82 0xe9a000c00307be) (w 0x196c1584003800a 0x242007c0090296 0x5600485f70cd6 0x54009866b0751))))) (q (q (q (q (w 0xe0008003084e 0xc44260855102bd 0x3c188888f000e 0x400180070aa2) (w 0x11a001c001032e 0x196c4eb804d034e 0xfb41ef80210e56 0x3e0048007001a)) (q (w 0x5dc51481250191 0xf5c00083df001e 0x4fc3e340018006 0x3ec1ae818702d2) (w 0xe07980090002 0x17dc07c839d006d 0x3e004800106ba 0x7341b9842f0321))) (q (q (w 0xeac179838d0646 0xf84000835d0762 0x4e00480070622 0x99c007c28b001d) (w 0x5600280010016 0x5435d80130575 0x8400183190d82 0x3400083a30016)) (q (w 0x140074003800e 0x146428d8440801b 0x1a4083818f02ca 0x65c004800106ba) (w 0x1fc4302813f001a 0x53448383b1130e 0x72c07d835d0f56 0x24000800b0006)))) (q (q (q (w 0x4002805a8003 0xc2a880e88007 0x404016400b800e 0xe0c203801f0886) (w 0x36004800701ca 0x3e00185f109a1 0x4e01384d10005 0x2a00ac19d0005)) (q (w 0x66400140138026 0x3a002c00b000a 0x59405d80f7008a 0xc442178039113a) (w 0xe3c1ed810f039a 0x44143809f001a 0x10403380e50aa2 0x400380030012))) (q (q (w 0x2c0098005002a 0x48c12580f68007 0xa1c051827b00e6 0x19c00a800901ce) (w 0x4c06682650016 0x2400180050082 0x2 0x0)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h26 h28 h29 h33 h56 h58 h60 h62 h64 h74 h93 h94 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u30 := (R u62 (R u29 (R u26 Z1507 26) 29) 62)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u61 := (R u62 (R u57 (R u29 Z3112 29) 57) 62)
  have u126 := (R u62 Z3158 62)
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
  have u54 := (R (R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u46 := (R (R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u38 := (R u54 (R u46 (R u37 Z1913 37) 46) 54)
  have u110 := (R u46 Z2329 46)
  have u118 := (R u54 Z2753 54)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2475566 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1124 u82 82) u94 94) u118 118),Z2260,Z3665⟩,⟨(R u71 (R Z333 u69 69) 71),Z1393,(R u121 Z2523 121),Z3940⟩,⟨(R Z598 u74 74),Z1753,Z2824,Z4066⟩,⟨(R u18 (R u1 Z814 1) 18),(R u120 Z2053 120),Z3251,(R u18 (R u1 Z814 1) 18)⟩⟩,⟨⟨Z88,(R u71 Z1167 71),(R u101 Z2320 101),Z3754⟩,⟨Z386,(R u29 Z1557 29),(R Z2618 u179 179),(R Z3963 u14 14)⟩,⟨(R u7 Z710 7),Z1818,(R u120 Z2903 120),Z4094⟩,⟨Z921,(R u121 Z2106 121),Z3321,Z921⟩⟩,⟨⟨Z178,(R Z1206 u56 56),Z2408,Z3896⟩,⟨Z503,Z1588,(R u60 Z2656 60),Z3987⟩,⟨(R u71 Z748 71),(R u37 Z1879 37),(R u121 Z2940 121),Z4120⟩,⟨Z958,(R Z2195 u171 171),Z3412,Z958⟩⟩,⟨⟨Z293,(R u120 Z1228 120),(R (R Z2460 u64 64) u176 176),Z3918⟩,⟨Z545,(R Z1654 u94 94),Z2700,Z4009⟩,⟨Z788,Z1958,(R u57 Z3015 57),Z4148⟩,⟨Z1021,(R u60 Z2231 60),Z3501,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u7 Z1132 7),(R Z2270 u124 124),Z3689⟩,⟨(R u7 Z341 7),Z1437,Z2541,Z3947⟩,⟨Z626,Z1760,(R u120 Z2834 120),Z4070⟩,⟨(R u65 Z849 65),(R u120 Z2057 120),Z3259,(R u65 Z849 65)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1174 71),(R u62 (R u46 Z2335 46) 62),Z3773⟩,⟨(R u10 (R u1 Z396 1) 10),Z1562,Z2639,(R Z3969 u14 14)⟩,⟨(R u7 Z719 7),(R Z1843 u164 164),(R u120 (R Z2908 u118 118) 120),Z4105⟩,⟨Z932,(R (R Z2164 u110 110) u122 122),Z3325,Z932⟩⟩,⟨⟨Z183,Z1213,Z2414,Z3900⟩,⟨Z515,(R Z1600 u93 93),(R u60 Z2667 60),Z3991⟩,⟨Z764,(R u101 Z1889 101),(R u121 Z2944 121),Z4130⟩,⟨Z969,Z2214,Z3425,Z969⟩⟩,⟨⟨(R u7 Z306 7),Z1358,(R Z2485 u110 110),Z3922⟩,⟨(R u10 Z550 10),(R Z1658 u94 94),(R u37 Z2712 37),Z4016⟩,⟨Z795,(R u37 (R u7 Z1974 7) 37),(R u121 Z3039 121),Z4161⟩,⟨(R u29 Z1032 29),(R u60 Z2237 60),Z3545,(R u29 Z1032 29)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1143 7),Z2276,Z3703⟩,⟨(R Z360 u136 136),(R (R Z1446 u90 90) u124 124),(R (R (R Z2589 u82 82) u118 118) u122 122),Z3951⟩,⟨(R (R Z649 u69 69) u93 93),Z1773,(R u120 Z2841 120),Z4074⟩,⟨(R u26 (R u18 Z866 18) 26),(R u57 Z2076 57),Z3263,(R u26 (R u18 Z866 18) 26)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1184,Z2383,Z3821⟩,⟨(R Z436 u74 74),(R u29 Z1566 29),Z2644,(R Z3973 u14 14)⟩,⟨(R u7 Z725 7),Z1855,(R u57 Z2920 57),Z4109⟩,⟨Z944,(R (R (R Z2169 u74 74) u110 110) u122 122),Z3353,Z944⟩⟩,⟨⟨Z187,Z1220,Z2424,Z3906⟩,⟨Z525,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u120 Z2679 120),Z3998⟩,⟨Z776,(R u101 Z1895 101),(R u60 (R u57 Z3001 57) 60),Z4134⟩,⟨(R u18 Z982 18),Z2220,Z3449,(R u18 Z982 18)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1368,(R u57 Z2490 57),Z3926⟩,⟨Z577,(R u101 (R u65 Z1704 65) 101),(R u101 Z2746 101),Z4039⟩,⟨Z799,(R u101 (R u71 Z2000 71) 101),(R u121 Z3143 121),Z799⟩,⟨Z1056,(R u60 Z2242 60),Z3613,Z1056⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u7 Z1149 7),(R u37 Z2291 37),Z3746⟩,⟨(R u71 Z365 71),Z1553,Z2594,Z3955⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z1799,(R u120 Z2890 120),Z4086⟩,⟨(R u26 (R u18 Z879 18) 26),(R u121 Z2093 121),(R u120 Z3310 120),(R u26 (R u18 Z879 18) 26)⟩⟩,⟨⟨Z160,Z1196,Z2394,Z3854⟩,⟨(R (R u10 (R Z462 u2 2) 10) u14 14),Z1572,(R u60 Z2649 60),Z3980⟩,⟨(R u71 Z740 71),Z1867,(R u121 Z2936 121),Z4116⟩,⟨Z950,Z2188,Z3385,Z950⟩⟩,⟨⟨Z287,(R u120 Z1224 120),Z2434,Z3914⟩,⟨Z535,Z1641,(R u120 Z2686 120),Z4005⟩,⟨(R Z780 u14 14),(R u101 (R Z1904 u69 69) 101),(R u57 Z3011 57),Z4141⟩,⟨(R Z1017 u82 82),Z2225,Z3472,(R Z1017 u82 82)⟩⟩,⟨⟨(R u71 Z327 71),Z1389,(R u57 Z2503 57),Z3930⟩,⟨(R Z594 u74 74),Z1749,(R u62 (R u54 Z2771 54) 62),Z4043⟩,⟨Z803,Z2048,(R (R (R Z3232 u61 61) u64 64) u191 191),Z803⟩,⟨(R u18 Z1077 18),Z2253,Z3645,(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1125 u82 82) u118 118),Z2262,Z3666⟩,⟨Z334,Z1425,(R u121 Z2525 121),Z3941⟩,⟨Z599,Z1754,(R Z2829 u56 56),Z4067⟩,⟨(R u18 (R u1 Z817 1) 18),(R u120 Z2054 120),Z3253,(R u18 (R u1 Z817 1) 18)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1169 71),(R u101 Z2322 101),Z3756⟩,⟨Z387,Z1558,(R Z2619 u179 179),(R Z3965 u14 14)⟩,⟨(R u7 Z713 7),(R Z1839 u164 164),(R u120 Z2904 120),Z4102⟩,⟨Z922,Z2117,Z3322,Z922⟩⟩,⟨⟨Z179,Z1209,Z2409,(R Z3897 u14 14)⟩,⟨Z509,Z1589,Z2657,Z3988⟩,⟨(R u71 Z751 71),(R u37 Z1880 37),(R u121 Z2941 121),Z4121⟩,⟨Z961,Z2201,Z3413,Z961⟩⟩,⟨⟨(R Z295 u69 69),(R u121 Z1276 121),(R Z2482 u110 110),Z3919⟩,⟨Z546,(R Z1655 u94 94),(R u54 (R u37 Z2703 37) 54),Z4010⟩,⟨Z790,(R u37 (R u7 Z1962 7) 37),(R u121 Z3036 121),Z4152⟩,⟨(R Z1022 u82 82),Z2232,Z3506,(R Z1022 u82 82)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1135 7),(R Z2272 u124 124),Z3690⟩,⟨(R u7 Z342 7),(R (R Z1442 u90 90) u124 124),(R u54 (R u18 Z2548 18) 54),Z3948⟩,⟨Z629,Z1761,(R u120 Z2836 120),Z4071⟩,⟨(R u65 Z851 65),Z2059,Z3260,(R u65 Z851 65)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1175 71),(R u62 (R u46 Z2341 46) 62),Z3810⟩,⟨(R u1 Z398 1),Z1563,Z2641,(R Z3970 u14 14)⟩,⟨(R u7 Z720 7),(R Z1844 u164 164),(R u120 (R Z2909 u118 118) 120),Z4106⟩,⟨Z935,(R (R (R Z2166 u74 74) u110 110) u122 122),Z3327,Z935⟩⟩,⟨⟨Z184,(R u120 Z1215 120),Z2415,Z3901⟩,⟨Z519,(R Z1603 u93 93),(R u120 Z2674 120),Z3992⟩,⟨Z765,(R u101 Z1890 101),(R (R u121 Z2945 121) u122 122),Z4131⟩,⟨Z970,Z2217,Z3427,Z970⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z1363 u25 25) u28 28) u155 155),Z2486,Z3923⟩,⟨Z551,(R u101 (R u65 Z1692 65) 101),(R u37 Z2716 37),Z4035⟩,⟨Z796,(R u101 (R u71 Z1988 71) 101),(R u121 Z3040 121),Z796⟩,⟨(R Z1046 u5 5),(R u60 Z2239 60),Z3547,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1145 7),(R u46 (R u37 Z2278 37) 46),Z3706⟩,⟨(R u71 Z361 71),(R (R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61) u157 157),(R (R Z2591 u82 82) u122 122),Z3952⟩,⟨(R (R Z651 u69 69) u93 93),(R Z1787 u33 33),Z2843,Z4078⟩,⟨(R u26 (R u18 Z869 18) 26),(R u57 Z2080 57),(R u120 Z3298 120),(R u26 (R u18 Z869 18) 26)⟩⟩,⟨⟨Z141,Z1187,Z2388,Z3823⟩,⟨(R u26 (R u10 Z443 10) 26),(R u29 Z1568 29),Z2645,(R Z3974 u14 14)⟩,⟨(R u71 Z733 71),Z1858,(R u57 Z2926 57),Z4113⟩,⟨Z945,Z2170,Z3375,Z945⟩⟩,⟨⟨Z189,(R u120 Z1221 120),Z2427,Z3909⟩,⟨Z526,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u120 Z2680 120),Z4000⟩,⟨Z777,(R u101 Z1896 101),(R u60 (R u57 Z3002 57) 60),Z4135⟩,⟨(R (R Z995 u28 28) u148 148),Z2221,Z3469,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z319 71),Z1381,(R u57 Z2493 57),Z3927⟩,⟨Z579,Z1712,(R Z2748 u118 118),Z4040⟩,⟨Z800,Z2011,(R (R Z3155 u93 93) u126 126),Z800⟩,⟨(R (R Z1073 u69 69) u93 93),(R u60 Z2243 60),Z3635,(R (R Z1073 u69 69) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1158 71),(R u101 Z2313 101),Z3749⟩,⟨(R u71 Z367 71),(R u29 Z1554 29),Z2613,Z3959⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z1813,(R u120 Z2891 120),Z4088⟩,⟨(R u26 (R u18 Z882 18) 26),(R u121 Z2096 121),(R (R Z3313 u124 124) u126 126),(R u26 (R u18 Z882 18) 26)⟩⟩,⟨⟨Z161,Z1199,Z2401,Z3866⟩,⟨Z493,Z1584,Z2650,Z3982⟩,⟨(R u71 Z742 71),Z1868,(R u121 Z2937 121),Z4117⟩,⟨Z952,(R Z2191 u171 171),Z3386,Z952⟩⟩,⟨⟨Z289,Z1225,Z2435,Z3915⟩,⟨Z538,Z1651,Z2689,Z4006⟩,⟨(R Z782 u14 14),(R u101 Z1932 101),(R u57 Z3012 57),Z4142⟩,⟨(R Z1018 u82 82),(R u60 Z2226 60),Z3488,(R Z1018 u82 82)⟩⟩,⟨⟨(R u71 Z328 71),Z1390,(R Z2511 u33 33),Z3937⟩,⟨(R Z595 u74 74),Z1750,(R (R u54 (R Z2776 u38 38) 54) u56 56),Z4044⟩,⟨Z804,(R u120 Z2049 120),(R (R (R Z3233 u61 61) u64 64) u191 191),Z804⟩,⟨(R u54 Z1080 54),Z2254,Z3651,(R u54 Z1080 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R (R Z1128 u82 82) u94 94) u118 118),Z2264,Z3668⟩,⟨(R u7 Z339 7),Z1426,(R u121 Z2529 121),Z3943⟩,⟨(R u29 Z618 29),Z1755,(R Z2830 u56 56),Z4068⟩,⟨(R u18 (R u1 Z821 1) 18),Z2055,Z3257,(R u18 (R u1 Z821 1) 18)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1171 71),(R Z2325 u110 110),Z3757⟩,⟨(R u10 (R u1 Z389 1) 10),Z1559,(R Z2620 u179 179),(R Z3967 u14 14)⟩,⟨(R u7 Z714 7),(R Z1840 u164 164),(R u120 (R Z2906 u118 118) 120),Z4103⟩,⟨Z924,(R u46 (R u10 Z2124 10) 46),Z3323,Z924⟩⟩,⟨⟨Z181,Z1210,Z2411,(R Z3898 u14 14)⟩,⟨Z512,Z1597,(R u60 Z2661 60),Z3989⟩,⟨Z754,(R u37 Z1885 37),(R u121 Z2942 121),Z4122⟩,⟨Z964,Z2203,Z3415,Z964⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1277 121),(R Z2483 u110 110),Z3920⟩,⟨(R u10 Z547 10),(R Z1656 u94 94),(R u54 (R u37 Z2706 37) 54),Z4011⟩,⟨Z791,(R u37 (R u7 Z1971 7) 37),(R u121 Z3037 121),Z4153⟩,⟨Z1023,(R u60 Z2233 60),Z3517,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1137 7),(R Z2273 u124 124),Z3697⟩,⟨(R u7 Z343 7),(R (R Z1443 u90 90) u124 124),(R u54 (R u18 Z2560 18) 54),Z3949⟩,⟨Z632,Z1763,(R u120 Z2837 120),Z4072⟩,⟨(R Z859 u82 82),Z2064,Z3261,(R Z859 u82 82)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1182,(R u46 (R (R Z2351 u14 14) u38 38) 46),Z3813⟩,⟨(R u1 Z402 1),(R u29 Z1564 29),Z2642,(R Z3971 u14 14)⟩,⟨(R u7 Z722 7),Z1846,(R u120 Z2910 120),Z4107⟩,⟨Z938,(R (R Z2167 u74 74) u122 122),Z3328,Z938⟩⟩,⟨⟨Z185,(R u120 Z1217 120),Z2418,Z3902⟩,⟨Z522,Z1606,Z2676,Z3993⟩,⟨Z768,(R u101 Z1891 101),Z2999,Z4132⟩,⟨(R u18 Z971 18),Z2218,Z3443,(R u18 Z971 18)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z1364 u25 25) u28 28) u155 155),(R Z2487 u110 110),Z3924⟩,⟨(R u10 Z557 10),(R u101 (R u65 Z1698 65) 101),(R u37 Z2719 37),Z4037⟩,⟨Z797,(R u101 (R u71 Z1997 71) 101),(R u121 Z3041 121),Z797⟩,⟨Z1050,(R u60 Z2240 60),Z3548,Z1050⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1146 7),(R u46 (R u37 Z2281 37) 46),Z3742⟩,⟨(R u71 Z362 71),(R (R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61) u157 157),(R (R (R Z2592 u82 82) u118 118) u122 122),Z3953⟩,⟨Z680,(R Z1788 u33 33),Z2850,Z4080⟩,⟨(R u26 (R u18 Z873 18) 26),(R u57 Z2083 57),(R u120 Z3299 120),(R u26 (R u18 Z873 18) 26)⟩⟩,⟨⟨Z158,Z1193,Z2389,Z3824⟩,⟨(R u26 (R u10 Z450 10) 26),(R u29 Z1569 29),Z2646,(R Z3975 u14 14)⟩,⟨(R u71 Z736 71),Z1860,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u61 61) u185 185),Z4114⟩,⟨Z947,Z2181,Z3382,Z947⟩⟩,⟨⟨Z190,Z1222,Z2430,Z3910⟩,⟨Z529,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2683,Z4002⟩,⟨Z778,(R u101 Z1898 101),(R u60 (R u57 Z3003 57) 60),Z4139⟩,⟨Z1002,Z2222,Z3470,Z1002⟩⟩,⟨⟨(R u71 Z320 71),Z1384,(R u57 Z2497 57),Z3928⟩,⟨Z581,Z1726,(R u62 (R u54 Z2758 54) 62),Z4041⟩,⟨Z801,Z2029,Z3211,Z801⟩,⟨(R (R Z1075 u69 69) u93 93),Z2250,Z3641,(R (R Z1075 u69 69) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z1163 71),(R u101 Z2316 101),Z3752⟩,⟨(R u71 Z368 71),(R u29 Z1555 29),(R Z2615 u179 179),(R Z3960 u14 14)⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z1814,(R u120 Z2892 120),Z4090⟩,⟨(R u18 (R Z887 u2 2) 18),(R u121 Z2100 121),Z3317,(R u18 (R Z887 u2 2) 18)⟩⟩,⟨⟨(R Z162 u2 2),(R Z1204 u56 56),Z2404,Z3868⟩,⟨Z496,Z1585,Z2651,Z3984⟩,⟨(R u71 Z745 71),Z1869,(R u121 Z2938 121),Z4118⟩,⟨Z954,(R Z2193 u171 171),Z3388,Z954⟩⟩,⟨⟨Z290,(R u120 Z1226 120),(R u46 Z2437 46),Z3916⟩,⟨Z541,Z1652,(R u120 Z2692 120),Z4007⟩,⟨Z785,(R u101 Z1935 101),(R u57 Z3013 57),Z4146⟩,⟨(R Z1019 u82 82),Z2228,Z3491,(R Z1019 u82 82)⟩⟩,⟨⟨(R u71 Z330 71),Z1391,(R u121 Z2516 121),Z3938⟩,⟨(R Z596 u74 74),Z1751,Z2806,Z4045⟩,⟨Z809,(R u120 Z2051 120),(R (R (R Z3234 u61 61) u64 64) u191 191),Z809⟩,⟨(R u54 (R u18 Z1083 18) 54),Z2256,Z3661,(R u54 (R u18 Z1083 18) 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1129,Z2267,Z3670⟩,⟨(R u7 Z340 7),Z1428,(R u121 Z2532 121),Z3945⟩,⟨(R (R Z621 u5 5) u14 14),Z1758,(R u120 Z2833 120),Z4069⟩,⟨(R u1 Z823 1),(R u120 Z2056 120),Z3258,(R u1 Z823 1)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1172 71),(R u62 (R u46 Z2332 46) 62),Z3769⟩,⟨(R u10 (R u1 Z392 1) 10),Z1560,Z2627,(R Z3968 u14 14)⟩,⟨(R u7 Z716 7),(R Z1842 u164 164),(R u120 (R Z2907 u118 118) 120),Z4104⟩,⟨Z926,(R u46 (R u10 Z2135 10) 46),Z3324,Z926⟩⟩,⟨⟨Z182,(R u120 Z1212 120),Z2412,Z3899⟩,⟨Z514,Z1598,(R u60 Z2662 60),Z3990⟩,⟨Z758,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R u121 Z2943 121),Z4123⟩,⟨Z966,Z2205,Z3424,Z966⟩⟩,⟨⟨(R u7 Z304 7),Z1341,(R Z2484 u110 110),Z3921⟩,⟨(R u10 Z548 10),Z1657,(R u54 (R u37 Z2710 37) 54),Z4012⟩,⟨Z794,(R u37 (R u7 Z1973 7) 37),(R u121 Z3038 121),Z4157⟩,⟨(R u29 Z1028 29),(R u60 Z2235 60),Z3524,(R u29 Z1028 29)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1139 7),(R Z2274 u124 124),Z3701⟩,⟨(R u7 Z344 7),(R (R Z1444 u90 90) u124 124),(R (R Z2588 u118 118) u122 122),Z3950⟩,⟨Z638,Z1765,(R u120 Z2839 120),Z4073⟩,⟨(R u18 Z865 18),(R u57 Z2067 57),Z3262,(R u18 Z865 18)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1183,Z2382,Z3820⟩,⟨(R u65 Z424 65),(R u29 Z1565 29),Z2643,(R Z3972 u14 14)⟩,⟨(R u7 Z723 7),Z1852,(R u120 (R Z2911 u118 118) 120),Z4108⟩,⟨Z940,(R (R (R Z2168 u74 74) u110 110) u122 122),Z3352,Z940⟩⟩,⟨⟨Z186,Z1219,Z2420,Z3905⟩,⟨Z523,Z1614,Z2677,Z3994⟩,⟨Z775,(R u101 Z1892 101),(R u60 (R u57 Z3000 57) 60),Z4133⟩,⟨(R u18 Z973 18),Z2219,Z3445,(R u18 Z973 18)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z1365 u25 25) u28 28) u155 155),Z2488,Z3925⟩,⟨(R (R Z571 u28 28) u140 140),(R u101 (R u65 Z1703 65) 101),(R u101 Z2740 101),Z4038⟩,⟨Z798,(R u101 (R u71 Z1999 71) 101),(R u121 Z3142 121),Z798⟩,⟨Z1053,Z2241,Z3550,Z1053⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1148 7),(R u46 (R u37 Z2285 37) 46),Z3745⟩,⟨(R u71 Z364 71),(R (R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61) u157 157),(R (R (R Z2593 u82 82) u118 118) u122 122),Z3954⟩,⟨(R (R Z700 u74 74) u110 110),(R Z1791 u33 33),Z2858,Z4083⟩,⟨(R u26 (R u18 Z875 18) 26),(R Z2086 u33 33),Z3300,(R u26 (R u18 Z875 18) 26)⟩⟩,⟨⟨Z159,Z1194,Z2392,Z3825⟩,⟨(R u26 (R u10 Z456 10) 26),Z1571,Z2647,(R Z3979 u14 14)⟩,⟨(R u71 Z739 71),Z1865,(R u121 Z2935 121),Z4115⟩,⟨Z948,Z2183,Z3384,Z948⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u14 14) u38 38),(R u120 Z1223 120),Z2432,Z3912⟩,⟨Z531,Z1638,(R u120 Z2685 120),Z4004⟩,⟨(R Z779 u14 14),(R u101 Z1901 101),(R u57 Z3010 57),Z4140⟩,⟨Z1004,Z2223,Z3471,Z1004⟩⟩,⟨⟨(R u71 Z321 71),Z1388,(R u57 Z2499 57),Z3929⟩,⟨(R Z593 u74 74),(R (R (R Z1737 u2 2) u33 33) u38 38),(R u62 (R u54 Z2762 54) 62),Z4042⟩,⟨Z802,(R (R Z2035 u38 38) u56 56),Z3231,Z802⟩,⟨Z1076,Z2251,Z3644,Z1076⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R u71 Z1165 71),(R u101 Z2317 101),Z3753⟩,⟨(R u71 Z370 71),(R u29 Z1556 29),(R Z2616 u179 179),(R Z3961 u14 14)⟩,⟨(R u7 Z707 7),Z1817,(R u120 Z2895 120),Z4092⟩,⟨Z917,(R u121 Z2102 121),Z3319,Z917⟩⟩,⟨⟨(R Z164 u2 2),(R Z1205 u56 56),Z2406,Z3895⟩,⟨Z499,Z1586,(R u60 Z2655 60),Z3986⟩,⟨(R u71 Z746 71),Z1870,(R u121 Z2939 121),Z4119⟩,⟨Z956,(R Z2194 u171 171),Z3390,Z956⟩⟩,⟨⟨Z291,(R u120 Z1227 120),(R u46 Z2439 46),Z3917⟩,⟨Z544,(R Z1653 u94 94),(R Z2697 u124 124),Z4008⟩,⟨Z787,(R u101 Z1938 101),(R u57 Z3014 57),Z4147⟩,⟨(R Z1020 u82 82),(R u60 Z2229 60),Z3500,(R Z1020 u82 82)⟩⟩,⟨⟨(R u71 Z331 71),Z1392,(R u121 Z2519 121),(R Z3939 u14 14)⟩,⟨Z597,Z1752,Z2817,Z4049⟩,⟨Z811,Z2052,Z3247,Z811⟩,⟨(R u54 (R u18 Z1089 18) 54),Z2258,Z3663,(R u54 (R u18 Z1089 18) 54)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
