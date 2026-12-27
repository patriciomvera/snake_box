import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2443280 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178845) (lf 155653) (lf 155653)) (lf 125905424130181) (lf 1679555) (lf 9076870068535266394310)) (node (node (lf 86321394720901) (lf 92369446043676) (lf 86321394720901) (lf 86321394720901)) (lf 129205167022243) (lf 46734814781461) (lf 139104127639725)) (node (node (lf 118209782161559) (lf 109963645616186) (lf 118209782161559) (lf 118209782161559)) (lf 12550840499) (lf 14967087323) (lf 16577781943)) (node (lf 12819095707) (lf 17248428193) (lf 8265145767599913156766) (lf 3227913))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (lf 100616656707747) (lf 14832771277) (lf 7047258153)) (node (node (lf 1433745) (lf 102265856147496) (lf 1433745) (lf 1433745)) (lf 130303739076749) (lf 4353827965996922093590) (lf 140203773485287)) (node (node (lf 119307817394327) (lf 14362894422) (lf 119307817394327) (lf 119307817394327)) (lf 1107989974220161190) (lf 68725718605853) (lf 17114816747)) (node (lf 10805829785) (lf 1613893) (lf 141302345441489) (lf 3326235))) (node (node (node (lf 581639) (lf 13422362631) (lf 581639) (lf 581639)) (lf 3837138962656239321096) (lf 1958095) (lf 7315742763)) (node (node (lf 11879456905) (lf 116559775957036) (lf 11879456905) (lf 11879456905)) (lf 4058562945784431853606) (lf 5973401673) (lf 1007735)) (node (node (lf 120407060603027) (lf 15301640271) (lf 120407060603027) (lf 120407060603027)) (lf 1126004372998078618) (lf 121510733455517) (lf 139105000063196)) (node (lf 6644080675) (lf 117111747289221) (lf 15772459235) (lf 3178801))) (node (node (node (lf 92918464454789) (lf 92369177608216) (lf 92918464454789) (lf 92918464454789)) (lf 32438747504683) (lf 1008921229322190992) (lf 7315742765)) (node (node (lf 46730922074131) (lf 16912908412) (lf 46730922074131) (lf 46730922074131)) (lf 3288703017) (lf 123709622509769) (lf 2056403)) (node (node (lf 120957017759884) (lf 139653010145376) (lf 120957017759884) (lf 120957017759884)) (lf 12819325087) (lf 69825498701915) (lf 9445881518900173848766)) (node (lf 55528357437477) (lf 44535120437257) (lf 130307766132901) (lf 3162439)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436549) (lf 1925315) (lf 1908841)) (node (node (lf 95118293049477) (lf 13087506460) (lf 95118293049477) (lf 95118293049477)) (lf 1417261) (lf 396363501956268052) (lf 139104127393965)) (node (node (lf 6715326495144419672198) (lf 123157785346106) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388643) (lf 14967070931) (lf 8389615723)) (node (lf 1318945) (lf 140750240481440) (lf 53332690051153) (lf 3211535))) (node (node (node (lf 4630814725) (lf 10470088732) (lf 4630814725) (lf 4630814725)) (lf 127005875314855) (lf 13758931085) (lf 7047028777)) (node (node (lf 927837191354318982) (lf 13892911144) (lf 927837191354318982) (lf 927837191354318982)) (lf 1062944631225090188) (lf 9076798002144061571222) (lf 1144045712696983758)) (node (node (lf 118757524684936) (lf 16912449603) (lf 118757524684936) (lf 118757524684936)) (lf 9076653868811560468630) (lf 68725987057741) (lf 16846119099)) (node (lf 10805813393) (lf 46734143692805) (lf 9445746397716005126304) (lf 3178789))) (node (node (node (lf 1630343) (lf 1695879) (lf 1630343) (lf 1630343)) (lf 97318121824421) (lf 6510223437) (lf 4501501009324950700074)) (node (node (lf 7674638256168252833928) (lf 1491124) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745452199) (lf 6510288981) (lf 1007715)) (node (node (lf 1286173) (lf 17046683727) (lf 1286173) (lf 1286173)) (lf 68723570860077) (lf 123709890928797) (lf 69826438225983)) (node (lf 3615787041520735256611) (lf 8412634141899923931268) (lf 15772442787) (lf 3244349))) (node (node (node (lf 110512261111941) (lf 102264782405656) (lf 110512261111941) (lf 110512261111941)) (lf 58827831861283) (lf 5704933395) (lf 7315693645)) (node (node (lf 46730922074117) (lf 1597622) (lf 46730922074117) (lf 46730922074117)) (lf 97318524526761) (lf 123709622493337) (lf 1728691)) (node (node (lf 4228128799) (lf 139653412798566) (lf 4228128799) (lf 4228128799)) (lf 17114325175) (lf 69825498701855) (lf 17249050849)) (node (lf 10773348923200854310916) (lf 3837319128084159954952) (lf 1044961022799544484) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (lf 8412526040113757855876) (lf 5436448837) (lf 7047274569)) (node (node (lf 253969) (lf 117658213859356) (lf 253969) (lf 253969)) (lf 2213825486369090469900) (lf 990910679573217476) (lf 1957999)) (node (node (lf 18143619768341) (lf 139650460008506) (lf 18143619768341) (lf 18143619768341)) (lf 12148162724) (lf 16846119067) (lf 8523833435)) (node (lf 18143888220177) (lf 565315) (lf 436900847076180000) (lf 3326223))) (node (node (node (lf 11074117765) (lf 11543830572) (lf 11074117765) (lf 11074117765)) (lf 6715398561535624495238) (lf 8707854109071898083468) (lf 128108608430249)) (node (node (lf 3288473609) (lf 12081004588) (lf 3288473609) (lf 3288473609)) (lf 4228259887) (lf 1777753) (lf 7449976913)) (node (node (lf 32437673631771) (lf 13422420040) (lf 32437673631771) (lf 32437673631771)) (lf 2287666513556575436826) (lf 51132995575837) (lf 68727664902204)) (node (lf 123705863905425) (lf 97926681079912863791333380) (lf 6913040483) (lf 3211559))) (node (node (node (lf 40134925950981) (lf 14362402902) (lf 40134925950981) (lf 40134925950981)) (lf 97318121808009) (lf 6510223377) (lf 15906726059)) (node (node (lf 5570207763) (lf 13423247432) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 5973385241) (lf 811059)) (node (node (lf 51129505521685) (lf 125358553464916) (lf 51129505521685) (lf 51129505521685)) (lf 1423205656064000028) (lf 139103053717709) (lf 572024230268092478)) (node (lf 11476983971) (lf 98530627489893313900199942) (lf 59930162520101) (lf 3211583))) (node (node (node (lf 110512261243017) (lf 10201194520) (lf 110512261243017) (lf 110512261243017)) (lf 96218878664867) (lf 14698586323) (lf 7315497005)) (node (node (lf 17044108140563) (lf 14228570196) (lf 17044108140563) (lf 17044108140563)) (lf 97318390276241) (lf 1008925627905638552) (lf 974935)) (node (lf 6375596055) (lf 140200551866551) (lf 105784551419033653416149022) (lf 3195139)) (node (lf 99517413499043) (lf 128107668971721) (lf 61029808365639) (lf 3260747)))) (node (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (lf 56628003282983) (lf 6241755205) (lf 860261)) (node (node (lf 647199) (lf 139648446742556) (lf 647199) (lf 647199)) (lf 97318390292621) (lf 120960776315076) (lf 8523735143)) (node (node (lf 396330512580509704) (lf 1597519) (lf 396330512580509704) (lf 396330512580509704)) (lf 1482916) (lf 68725987057755) (lf 17114833147)) (node (lf 10625473221738958618640) (lf 1614019) (lf 123709890961617) (lf 3277079))) (node (node (node (lf 1105927) (lf 1491079) (lf 1105927) (lf 1105927)) (lf 26940786663461) (lf 909391) (lf 128108407095464)) (node (node (lf 5436219409) (lf 13087637548) (lf 5436219409) (lf 5436219409)) (lf 7449468971) (lf 48934106603545) (lf 60480388137040)) (node (node (lf 10404368998033204142098) (lf 139651399532616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4501275802401721630746) (lf 123709890978005) (lf 139105067180253)) (node (lf 1335331) (lf 125908377215173) (lf 6913024035) (lf 3195179))) (node (node (node (lf 40134926082057) (lf 16912449543) (lf 40134926082057) (lf 40134926082057)) (lf 1044931881915957412) (lf 123709085556881) (lf 9224444023324234498218)) (node (node (lf 14161207443) (lf 14362771542) (lf 14161207443) (lf 14161207443)) (lf 26941189365801) (lf 5973286937) (lf 2023651)) (node (node (lf 87971467575436) (lf 125358687682646) (lf 87971467575436) (lf 87971467575436)) (lf 1432179320012783646) (lf 9298167940976811344076) (lf 9445881521099734106334)) (node (lf 24741763391523) (lf 7896134315035445444742) (lf 486445941139456036) (lf 3178821))) (node (node (node (lf 24740957888517) (lf 123155503644696) (lf 24740957888517) (lf 24740957888517)) (lf 129204227498147) (lf 14698569875) (lf 68726792233005)) (node (node (lf 10256777031044682629126) (lf 15436529766) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1466419) (lf 6376104027) (lf 17114783975)) (node (lf 10805829783) (lf 9371806279240076607646) (lf 140202833862875) (lf 3293443)) (node (lf 95119098552453) (lf 8560262138234951729288) (lf 4353900032388126785574) (lf 3211601))))) (node (node (node (node (node (lf 286725) (lf 3211615) (lf 286725) (lf 286725)) (lf 99517413499013) (lf 1794253) (lf 9076870068535266394278)) (node (node (lf 95117487743109) (lf 12080873500) (lf 95117487743109) (lf 95117487743109)) (lf 1053937981860438178) (lf 51132995510293) (lf 139104127590605)) (node (node (lf 100615985488019) (lf 13893058618) (lf 100615985488019) (lf 100615985488019)) (lf 12148170915) (lf 14832853203) (lf 16577650871)) (node (lf 14966579355) (lf 12752126112) (lf 9371954918371161129118) (lf 3178765))) (node (node (node (lf 4630585349) (lf 10200743943) (lf 4630585349) (lf 4630585349)) (lf 127004935774371) (lf 15906513101) (lf 57731139051561)) (node (node (lf 1302663) (lf 11274838056) (lf 1302663) (lf 1302663)) (lf 792728653582860428) (lf 4353854988144777674774) (lf 131407411994799)) (node (node (lf 119307280507017) (lf 15033983072) (lf 119307280507017) (lf 119307280507017)) (lf 1107989974220161174) (lf 53332555767885) (lf 17114816731)) (node (lf 123705863954585) (lf 46734412161093) (lf 9445746397716005191888) (lf 3178785))) (node (node (node (lf 1122439) (lf 13422878792) (lf 1122439) (lf 1122439)) (lf 468396903785332744) (lf 1712209) (lf 7449960547)) (node (node (lf 11879587985) (lf 125355869110316) (lf 11879587985) (lf 11879587985)) (lf 11879702695) (lf 48934106505241) (lf 974947)) (node (node (lf 120409073885339) (lf 15302516836) (lf 120409073885339) (lf 120409073885339)) (lf 1126004372998013082) (lf 139103053766813) (lf 140754468831452)) (node (lf 2886000675) (lf 125907840311429) (lf 15369789603) (lf 3211569))) (node (node (node (lf 110510650499205) (lf 94568200896536) (lf 110510650499205) (lf 110510650499205)) (lf 32438613270563) (lf 1728595) (lf 68726792478821)) (node (node (lf 46731190509587) (lf 17047126142) (lf 46731190509587) (lf 46731190509587)) (lf 3288702993) (lf 123709622509721) (lf 2056371)) (node (node (lf 1302559) (lf 126459138850916) (lf 1302559) (lf 1302559)) (lf 17114325179) (lf 53332690034719) (lf 9408965512754617893054)) (node (lf 55528088969221) (lf 3837319128084159971396) (lf 1062977070778040516) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 1106053) (lf 1106053)) (lf 6641602578041397330052) (lf 1925339) (lf 7047274597)) (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (lf 33538393350181) (lf 414379549934518292) (lf 1135037413930598604)) (node (node (lf 7895918115861830975622) (lf 125356808634426) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282388627) (lf 16846151899) (lf 8389615707)) (node (lf 18144022470681) (lf 140750240481440) (lf 53332690051105) (lf 3244303))) (node (node (node (lf 2508919334607006007301) (lf 11274616839) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 100617059360931) (lf 15906611405) (lf 7047028777)) (node (node (lf 1187857) (lf 116559507521576) (lf 1187857) (lf 1187857)) (lf 1062946280693858444) (lf 9076770979996205891734) (lf 1076488969238724782)) (node (node (lf 972865490711134344) (lf 16913031292) (lf 972865490711134344) (lf 972865490711134344)) (lf 1531963) (lf 53332555702301) (lf 2072701)) (node (lf 123705863938193) (lf 55531042086981) (lf 9445746397715736690848) (lf 3227941))) (node (node (node (lf 1122313) (lf 14227767303) (lf 1122313) (lf 1122313)) (lf 92919941079177) (lf 6510223433) (lf 16040960235)) (node (node (lf 1204243) (lf 12483723322) (lf 1204243) (lf 1204243)) (lf 12819226795) (lf 53332287332377) (lf 1007699)) (node (node (lf 18143888236565) (lf 17047347326) (lf 18143888236565) (lf 18143888236565)) (lf 68723570860061) (lf 139103322218701) (lf 572024230805094494)) (node (lf 11208532131) (lf 8412670172895966150788) (lf 8634112179769926238370) (lf 3277117))) (node (node (node (lf 92919001391241) (lf 10201096216) (lf 92919001391241) (lf 92919001391241)) (lf 10994520702001000833058) (lf 6107619411) (lf 7315693613)) (node (node (lf 46731190509573) (lf 13423263816) (lf 46731190509573) (lf 46731190509573)) (lf 11879702701) (lf 119311307448473) (lf 1126035161941164210)) (node (node (lf 6375612447) (lf 139654889193596) (lf 6375612447) (lf 6375612447)) (lf 17114325167) (lf 69825364451415) (lf 141304291885280)) (node (lf 95119098552483) (lf 128107668906183) (lf 1062975421309026468) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 6241787981) (lf 7047274537)) (node (node (lf 385041) (lf 125354795368476) (lf 385041) (lf 385041)) (lf 3984766962290204688420) (lf 120960776315090) (lf 7449960551)) (node (node (lf 13745439023113) (lf 13422362691) (lf 13745439023113) (lf 13745439023113)) (lf 1482930) (lf 9224371956933029675162) (lf 8523833403)) (node (lf 53328528777241) (lf 581699) (lf 436900846807679008) (lf 3326229))) (node (node (node (lf 13221601413) (lf 1474567) (lf 13221601413) (lf 13221601413)) (lf 8486285992611741450374) (lf 663631) (lf 128108474212521)) (node (node (lf 5435957257) (lf 12215222316) (lf 5435957257) (lf 5435957257)) (lf 7449485359) (lf 53332287348821) (lf 7449976881)) (node (node (lf 50031738724379) (lf 116561655005256) (lf 50031738724379) (lf 50031738724379)) (lf 4501284810151336230954) (lf 68725718556701) (lf 68727664771132)) (node (lf 15100813465) (lf 97926681115943859833552900) (lf 7181475939) (lf 3227943))) (node (node (node (lf 22541666230281) (lf 15033491552) (lf 22541666230281) (lf 22541666230281)) (lf 128104984289445) (lf 101553310987325458780586000) (lf 16846282987)) (node (node (lf 1812127763) (lf 1474639) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 6510288969) (lf 679987)) (node (node (lf 51131384602653) (lf 126458065109076) (lf 51131384602653) (lf 51131384602653)) (lf 1564735) (lf 121510330736797) (lf 572022031244836926)) (node (lf 15235113123) (lf 98531217785703672605851654) (lf 55531981545509) (lf 3277119))) (node (node (node (lf 7379382255801213173892) (lf 13892780056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102816082665643) (lf 14295916691) (lf 68726792429645)) (node (node (lf 47830433718291) (lf 14362787926) (lf 47830433718291) (lf 47830433718291)) (lf 11879686289) (lf 1008925627905540248) (lf 8523800679)) (node (lf 6375858207) (lf 140200551866543) (lf 105785658228184424664121374) (lf 3227907)) (node (lf 125905692565667) (lf 8560262142083443769540) (lf 4353927054535982596166) (lf 3293515)))) (node (node (node (node (lf 1597603) (lf 3342703) (lf 1597603) (lf 1597603)) (lf 56628003266595) (lf 7315497029) (lf 7047258185)) (node (node (lf 9961593105864873607174) (lf 94569274638376) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 95119232770189) (lf 1761367) (lf 7449927727)) (node (node (lf 396334361072549896) (lf 14227767363) (lf 396334361072549896) (lf 396334361072549896)) (lf 105015642841239) (lf 53332555816989) (lf 16980599019)) (node (lf 10625756950164884652048) (lf 1630403) (lf 141302345474265) (lf 3326231))) (node (node (node (lf 73735) (lf 12483354682) (lf 73735) (lf 73735)) (lf 26940786663433) (lf 1712335) (lf 1925227)) (node (node (lf 2951695242168969035784) (lf 109962706092076) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 4228243495) (lf 53332287348809) (lf 60480388137008)) (node (node (lf 87421711769747) (lf 14227767375) (lf 87421711769747) (lf 87421711769747)) (lf 4501284809600976371738) (lf 139103322218715) (lf 1153060609606910172)) (node (lf 2617548835) (lf 117111478853765) (lf 7181459491) (lf 3244331))) (node (node (node (lf 79790579942186610048679940) (lf 16912539772) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1044928033423917192) (lf 123709085524113) (lf 1941613)) (node (node (lf 12013756563) (lf 15033860192) (lf 12013756563) (lf 12013756563)) (lf 3288719405) (lf 123709622509781) (lf 2023635)) (node (node (lf 120957017759898) (lf 138552827412566) (lf 120957017759898) (lf 120957017759898)) (lf 1432213954964602910) (lf 8265136760400524181660) (lf 9445881521099734106302)) (node (lf 55528088969251) (lf 8486430125394151096454) (lf 468429893160960036) (lf 3195205))) (node (node (node (lf 42334217805837) (lf 125354526933016) (lf 42334217805837) (lf 42334217805837)) (lf 129205167038635) (lf 8043744303020015894674) (lf 110016824868412175078228012)) (node (node (lf 100615582834835) (lf 16912924796) (lf 100615582834835) (lf 100615582834835)) (lf 3959840803) (lf 6241869907) (lf 17114783959)) (node (lf 12819112095) (lf 12819243169) (lf 140202833862871) (lf 3326211)) (node (lf 125905692598437) (lf 8560262142083443753096) (lf 4353927054535982366758) (lf 3244369))))) (node (node (node (node (node (lf 286727) (lf 3277151) (lf 286727) (lf 286727)) (lf 125906229502117) (lf 1925325) (lf 9076843046387410583718)) (node (node (lf 95118293082253) (lf 12215091228) (lf 95118293082253) (lf 95118293082253)) (lf 1053944578930204834) (lf 414379549934633028) (lf 139104127590573)) (node (node (lf 118209782145171) (lf 116560715481146) (lf 118209782145171) (lf 118209782145171)) (lf 12148170899) (lf 16846135515) (lf 2056315)) (node (lf 12819095703) (lf 17181425840) (lf 9371950412022486253726) (lf 3326221))) (node (node (node (lf 2483200005) (lf 10201653272) (lf 2483200005) (lf 2483200005)) (lf 100617059377319) (lf 14832738501) (lf 860233)) (node (node (lf 1433735) (lf 13087604776) (lf 1433735) (lf 1433735)) (lf 1062946280693907620) (lf 9076798002144061571270) (lf 140203773485231)) (node (node (lf 87971199107208) (lf 15301640259) (lf 87971199107208) (lf 87971199107208)) (lf 1107986125593821334) (lf 68725987057749) (lf 17114816699)) (node (lf 15100813471) (lf 55530505183301) (lf 8302034753247350751392) (lf 3211553))) (node (node (node (lf 1237127) (lf 1695751) (lf 1237127) (lf 1237127)) (lf 468400752277372936) (lf 53331750395977) (lf 7449960491)) (node (node (lf 14027071633) (lf 138550008840236) (lf 14027071633) (lf 14027071633)) (lf 12819243183) (lf 5973401625) (lf 974931)) (node (node (lf 981871590655615122) (lf 15435874383) (lf 981871590655615122) (lf 981871590655615122)) (lf 1126002723126591642) (lf 123709890928845) (lf 2089087)) (node (lf 6644097059) (lf 125908377182341) (lf 15772475619) (lf 3178813))) (node (node (node (lf 92919001325701) (lf 12080840728) (lf 92919001325701) (lf 92919001325701)) (lf 58827831877675) (lf 5839167571) (lf 59930565189677)) (node (node (lf 15944596496389) (lf 12483739706) (lf 15944596496389) (lf 15944596496389)) (lf 3288670225) (lf 119311441666201) (lf 1859795)) (node (node (lf 2214846491) (lf 138553766936676) (lf 2214846491) (lf 2214846491)) (lf 12819292335) (lf 69825498701911) (lf 17249067261)) (node (lf 55528357404677) (lf 3837319124235667931144) (lf 1062977070778040484) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 1204357) (lf 1204357)) (lf 8412526040113757855906) (lf 1053962173398220994) (lf 7047274597)) (node (node (lf 918828891648401540) (lf 13892812828) (lf 918828891648401540) (lf 918828891648401540)) (lf 59926672416805) (lf 119311307530437) (lf 1067481769849749676)) (node (node (lf 7896026205551422750854) (lf 126456320278586) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550824099) (lf 14967070875) (lf 8389615675)) (node (lf 53328528793629) (lf 17181311136) (lf 53332555735073) (lf 3260687))) (node (node (node (lf 11074084997) (lf 11275395112) (lf 11074084997) (lf 11074084997)) (lf 127005875298467) (lf 14832738445) (lf 128108608659657)) (node (node (lf 5435957261) (lf 117659019165736) (lf 5435957261) (lf 5435957261)) (lf 1433647) (lf 9076798002144061472918) (lf 1144045712696787118)) (node (node (lf 118757994471560) (lf 17046683715) (lf 118757994471560) (lf 118757994471560)) (lf 34638710399019) (lf 68725987057693) (lf 68726792364093)) (node (lf 15100813469) (lf 55531042021381) (lf 9445746396616225063072) (lf 3309861))) (node (node (node (lf 22541666164741) (lf 14228185172) (lf 22541666164741) (lf 22541666164741)) (lf 128104447402149) (lf 53331750363153) (lf 15906726115)) (node (node (lf 1543675923) (lf 1474627) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 5973385289) (lf 1007667)) (node (node (lf 15944730714125) (lf 117661971955796) (lf 15944730714125) (lf 15944730714125)) (lf 68723570745373) (lf 123709890863261) (lf 572024230805094462)) (node (lf 11476967587) (lf 1630279) (lf 1876069) (lf 3309885))) (node (node (node (lf 110511187435657) (lf 13087473688) (lf 110511187435657) (lf 110511187435657)) (lf 10994736874783114616866) (lf 5839151123) (lf 8389501005)) (node (node (lf 10182981046450943836164) (lf 1491023) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11879702697) (lf 123709622395033) (lf 1040503)) (node (lf 2080595991) (lf 17114325151) (lf 69825364451359) (lf 3162371)) (node (lf 99517145063587) (lf 119311039013061) (lf 1062977070777794724) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (lf 25841275035683) (lf 7315529805) (lf 7047274569)) (node (node (lf 253959) (lf 126454307012636) (lf 253959) (lf 253959)) (lf 3984712917445207425036) (lf 118761551708356) (lf 8523735147)) (node (node (lf 18143619751945) (lf 13423370312) (lf 18143619751945) (lf 18143619751945)) (lf 12148162724) (lf 1810525) (lf 8255266875)) (node (lf 53328528777233) (lf 680003) (lf 436899747296051232) (lf 3211543))) (node (node (node (lf 13221798021) (lf 1474695) (lf 13221798021) (lf 13221798021)) (lf 8486322024707295297670) (lf 647239) (lf 128108541542600)) (node (node (lf 3288604689) (lf 102266124582956) (lf 3288604689) (lf 3288604689)) (lf 3154468903) (lf 48934106603593) (lf 7449747505)) (node (node (lf 50031738740763) (lf 117661166649416) (lf 50031738740763) (lf 50031738740763)) (lf 4501284810151336230938) (lf 68725718491165) (lf 68726725247036)) (node (lf 15100813457) (lf 117111747322053) (lf 6778806307) (lf 3309863))) (node (node (node (lf 40133852274697) (lf 15301640199) (lf 40133852274697) (lf 40133852274697)) (lf 128104447385737) (lf 123709085556937) (lf 16040943787)) (node (node (lf 3025491222364862709779) (lf 1695924) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8781505959783715651750) (lf 53332287234073) (lf 549504032302579762)) (node (node (lf 51131384569877) (lf 138552693194836) (lf 51131384569877) (lf 51131384569877)) (lf 69823216705583) (lf 139103053717661) (lf 141304358887647)) (node (lf 8338730055520019054755) (lf 98531217821735768159698950) (lf 59930162274341) (lf 3309887))) (node (node (node (lf 7379454313395251101828) (lf 116558433779736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129204361732267) (lf 14698602707) (lf 68726792429613)) (node (node (lf 47830836387863) (lf 15033876576) (lf 47830836387863) (lf 47830836387863)) (lf 11879653521) (lf 1008925627771322520) (lf 8523800663)) (node (lf 3468267126628559306774) (lf 140200551866527) (lf 105785658223678075989245982) (lf 3252619)) (node (lf 125906229436579) (lf 7969930299079227113608) (lf 4353927054535982596134) (lf 3342667)))) (node (node (node (node (lf 873787397950718084) (lf 3252619) (lf 873787397950718084) (lf 873787397950718084)) (lf 10846892702916925472774) (lf 7315628109) (lf 7047258153)) (node (node (lf 1187975) (lf 12080971816) (lf 1187975) (lf 1187975)) (lf 97318390243469) (lf 4353854988144777773126) (lf 8523735087)) (node (node (lf 396334361072533512) (lf 14228676692) (lf 396334361072533512) (lf 396334361072533512)) (lf 105015642742935) (lf 68725718605909) (lf 16980599003)) (node (lf 10805829789) (lf 1728707) (lf 141302345474257) (lf 3195163))) (node (node (node (lf 188423) (lf 1105987) (lf 188423) (lf 188423)) (lf 26940786647049) (lf 1695943) (lf 7449976939)) (node (node (lf 10805715085) (lf 11543371820) (lf 10805715085) (lf 10805715085)) (lf 7449468967) (lf 6510288983) (lf 60480119504944)) (node (node (lf 102815008792731) (lf 14228774996) (lf 102815008792731) (lf 102815008792731)) (lf 855786745484361882) (lf 123709890977949) (lf 140754468946156)) (node (lf 2885984291) (lf 125907571875973) (lf 106993846205060452603936802) (lf 3260715))) (node (node (node (lf 79791760605864921497911300) (lf 17046683655) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1044931881915957384) (lf 1008921229322191048) (lf 7315742821)) (node (node (lf 14161240211) (lf 15302295652) (lf 14161240211) (lf 14161240211)) (lf 3288719401) (lf 119311441764553) (lf 2023603)) (node (node (lf 990879889489084556) (lf 139652339056726) (lf 990879889489084556) (lf 990879889489084556)) (lf 12819325111) (lf 1826911) (lf 9445881521099733975230)) (node (lf 55528357404707) (lf 8486466157489704943750) (lf 486444291670442020) (lf 3227973))) (node (node (node (lf 9887797112474236461060) (lf 138548666662936) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 102816082649251) (lf 1744981) (lf 139104127639781)) (node (node (lf 100615985504407) (lf 17047142526) (lf 100615985504407) (lf 100615985504407)) (lf 3959840787) (lf 6241869851) (lf 17114783927)) (node (lf 14966595743) (lf 17248542897) (lf 140202833862815) (lf 3350935)) (node (lf 99517145063557) (lf 745549) (lf 131407277777063) (lf 3293521))))) (node (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (lf 125905692565637) (lf 1794243) (lf 9076870067985174806694)) (node (node (lf 112710479126669) (lf 10469531676) (lf 112710479126669) (lf 112710479126669)) (lf 1053944579064422562) (lf 414379549934632980) (lf 130307497500845)) (node (node (lf 118209782210711) (lf 117660227125306) (lf 118209782210711) (lf 118209782210711)) (lf 12550856883) (lf 14832853147) (lf 8523849851)) (node (lf 14966579351) (lf 17181425824) (lf 1843297) (lf 3162383))) (node (node (node (lf 4630683653) (lf 10469212167) (lf 4630683653) (lf 4630683653)) (lf 127005338443943) (lf 15906480325) (lf 860201)) (node (node (lf 1433759) (lf 109962437656616) (lf 1433759) (lf 1433759)) (lf 1062946280693907596) (lf 8191327264458147414166) (lf 140203773452463)) (node (node (lf 118757994471574) (lf 15302418532) (lf 118757994471574) (lf 118757994471574)) (lf 1107989974220062870) (lf 53332555767837) (lf 16846250171)) (node (lf 10805813401) (lf 55531042054213) (lf 9445746397716005191840) (lf 3326241))) (node (node (node (lf 1368199) (lf 1105999) (lf 1368199) (lf 1368199)) (lf 468400752277356552) (lf 5436448841) (lf 7181459499)) (node (node (lf 14027202705) (lf 139649520484396) (lf 14027202705) (lf 14027202705)) (lf 16040468655) (lf 53332287332425) (lf 974899)) (node (node (lf 981886983952621714) (lf 16913129596) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064438813) (lf 139103322218709) (lf 69827243663423)) (node (lf 6644129827) (lf 7822338331541218279556) (lf 15504007331) (lf 3195197))) (node (node (node (lf 110511187370117) (lf 12215058456) (lf 110511187370117) (lf 110511187370117)) (lf 32438747488291) (lf 6107603027) (lf 8389501029)) (node (node (lf 46731190542357) (lf 1491011) (lf 46731190542357) (lf 46731190542357)) (lf 11215841098488869093392) (lf 123709622493385) (lf 1859763)) (node (node (lf 2214846487) (lf 139653278580836) (lf 2214846487) (lf 2214846487)) (lf 12819292319) (lf 53332690001951) (lf 17249067233)) (node (lf 10773096719422698307588) (lf 3837319128084159971336) (lf 8707908163813707907236) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 1335429) (lf 1335429)) (lf 8412490009117514285188) (lf 1679437) (lf 860263)) (node (node (lf 139271) (lf 116558702215196) (lf 139271) (lf 139271)) (lf 59927477755949) (lf 121510330785989) (lf 1135037413930401964)) (node (node (lf 1253401) (lf 138550948364346) (lf 1253401) (lf 1253401)) (lf 12550824083) (lf 14698569883) (lf 8523833451)) (node (lf 53328528793625) (lf 1597507) (lf 436900847076180048) (lf 3293455))) (node (node (node (lf 13221568645) (lf 11543085063) (lf 13221568645) (lf 13221568645)) (lf 127005875364007) (lf 15906480269) (lf 128108608659625)) (node (node (lf 2214731785) (lf 138549740404776) (lf 2214731785) (lf 2214731785)) (lf 3288719399) (lf 9076798001593970114710) (lf 1144045712428351662)) (node (node (lf 1269787) (lf 17047249022) (lf 1269787) (lf 1269787)) (lf 34638710399003) (lf 68725718556749) (lf 68727664902236)) (node (lf 10805780625) (lf 97926090784102505085681668) (lf 1859683) (lf 3326245))) (node (node (node (lf 40133852209157) (lf 14362001415) (lf 40133852209157) (lf 40133852209157)) (lf 97318121824393) (lf 5436416017) (lf 16846266603)) (node (node (lf 1812111379) (lf 1597620) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 48933972287513) (lf 811091)) (node (node (lf 33537319477269) (lf 123159530176596) (lf 33537319477269) (lf 33537319477269)) (lf 1423171021246398492) (lf 139103322218653) (lf 572024230804963390)) (node (lf 12013838499) (lf 56630687899719) (lf 59930162520133) (lf 3326269))) (node (node (node (lf 110512261177481) (lf 109961363914776) (lf 110512261177481) (lf 110512261177481)) (lf 10994736881380318601250) (lf 14430150867) (lf 8389500973)) (node (node (lf 1237015) (lf 1695926) (lf 1237015) (lf 1237015)) (lf 11879686313) (lf 1008925627905638600) (lf 974951)) (node (lf 4228112407) (lf 105015911309487) (lf 69825364418591) (lf 3187075)) (node (lf 125905424130211) (lf 114912455598217) (lf 1892455) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (lf 56627600613411) (lf 5436448781) (lf 7047274537)) (node (node (lf 385055) (lf 138548935098396) (lf 385055) (lf 385055)) (lf 3984766962290204639244) (lf 120960574963908) (lf 7449960495)) (node (node (lf 396334361072549908) (lf 1695811) (lf 396334361072549908) (lf 396334361072549908)) (lf 12148162724) (lf 53332555817045) (lf 8255135803)) (node (lf 53328528744465) (lf 811075) (lf 123710025212065) (lf 3227927))) (node (node (node (lf 882795696314450053) (lf 1490951) (lf 882795696314450053) (lf 882795696314450053)) (lf 1384489) (lf 778319) (lf 128108541313192)) (node (node (lf 5436088337) (lf 11543273516) (lf 5436088337) (lf 5436088337)) (lf 4228243499) (lf 5973401685) (lf 7315529777)) (node (node (lf 10404224882845128286226) (lf 138551887888456) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4501284810151336165402) (lf 105181121517887267174711324) (lf 141304224768221)) (node (lf 8264866511433774596240) (lf 125907840344261) (lf 7181492323) (lf 3326247))) (node (node (node (lf 40134926016521) (lf 15301927012) (lf 40134926016521) (lf 40134926016521)) (lf 792726454291169416) (lf 114912724066449) (lf 15772442795)) (node (node (lf 10403111059) (lf 14228553812) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 6510288921) (lf 2056439)) (node (node (lf 88521223397517) (lf 139652204838996) (lf 88521223397517) (lf 88521223397517)) (lf 69823216705567) (lf 139103053652125) (lf 141304358756543)) (node (lf 1351717) (lf 127008023060679) (lf 486445941139456068) (lf 3350935))) (node (node (node (lf 1155085) (lf 117657945423896) (lf 1155085) (lf 1155085)) (lf 102815948431523) (lf 14430134419) (lf 59930162339885)) (node (node (lf 10256524826167014998022) (lf 15302312036) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 797232803100295312) (lf 1794139) (lf 7986798679)) (node (lf 10805829787) (lf 140200551833775) (lf 123710025195735) (lf 3285391)) (node (lf 99517413531813) (lf 8560226109437932765320) (lf 4058752127208773959718) (lf 3178833)))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (lf 10847144907794593103878) (lf 3984911095072614285324) (lf 7047258185)) (node (node (lf 1302673) (lf 12215189544) (lf 1302673) (lf 1302673)) (lf 130304007577765) (lf 4353854988144777773078) (lf 110621361574202983892762670)) (node (node (lf 88520954929289) (lf 14362001475) (lf 88520954929289) (lf 88520954929289)) (lf 855784546461073558) (lf 51133398294557) (lf 16980598971)) (node (lf 123705863954589) (lf 1859779) (lf 141302345474209) (lf 3277083))) (node (node (node (lf 319495) (lf 1597575) (lf 319495) (lf 319495)) (lf 468400752277372964) (lf 1827023) (lf 7315742819)) (node (node (lf 10805715081) (lf 13892943916) (lf 10805715081) (lf 10805715081)) (lf 7449600047) (lf 53332287348761) (lf 59380607877168)) (node (node (lf 102814874558611) (lf 15033172047) (lf 102814874558611) (lf 102814874558611)) (lf 1126004372998078634) (lf 139103053766869) (lf 140754468946140)) (node (lf 3422855203) (lf 125908377247941) (lf 15504023779) (lf 3309867))) (node (node (node (lf 84122371432581) (lf 17046757502) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881915941000) (lf 941365585509941392) (lf 8389501035)) (node (node (lf 15944596496403) (lf 15436513382) (lf 15944596496403) (lf 15944596496403)) (lf 26941055115281) (lf 119311441764505) (lf 2056419)) (node (node (lf 120956816408716) (lf 125359358771296) (lf 120956816408716) (lf 120956816408716)) (lf 12819325103) (lf 53332690034775) (lf 9445881521099197104318)) (node (lf 24741763391493) (lf 1646665) (lf 486445941139210276) (lf 3342661))) (node (node (node (lf 9887797121271134789636) (lf 139648178307096) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 129205167055019) (lf 51132995624981) (lf 130307900350637)) (node (node (lf 118208171548823) (lf 13087752250) (lf 118208171548823) (lf 118208171548823)) (lf 12282405043) (lf 4501428942933745877018) (lf 16577781975)) (node (lf 10671579287) (lf 17248542881) (lf 140202699579551) (lf 3211529)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 128108608413863) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p2443280 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a642d885f4963f2a143994b1d8ece15ec2d34b1b8dfe0f5c3004b198c7a1d2a1a1c343013528160048a050f292c5e3b388f496271d3435d82dd16252c5623486d496271d2c35d817305ca1e363c68358958718bc56147718ee20022588c06104ad2c3e1d383e4961b1a643a64b0b872e1b52584c6b90d7e1a541728994960f14943974b058b0e1daa581c70d160526e606189b8960714943994b018b86075257fc10506452bf609c8338901f00242de877b0fae203a57dc277067d2be6393833e95ef09e40ea4af58aba1292579c7090cbe1cba578c4b709a221da577c703020e0c8a576c6e30eb92bae215842d054d194e329875d044a1b8c1904ae98202129a553c903154d2b9e183872704f60cfa572c7070e5d2b8e2b7856b13292b86283815895bf170c2f54add95ba026a0ccc09b03322b763c3881f0f452b6e350875a895b110c34886bc894f129c36d84ac902f1dbc3ec47d38c5a178a3c6c7d301350d0e40b878c867b0d0c371833c95b3196c3974ad78dda23f256ac4c909a221e2282c5050a0e0d02569c6f111e52b4648489110aca241a1e5c39907952b3e1a98388959b0d8c1c44acb83120e22564c9df01520bac1c44ac788ca12dc2424ac58d9e12042ed4ac38b7e17a22f3c1fb0b7e179a560c02f0bd12afe077875293af0c8c19080fd13ad2af6112832095770d4c348874c9573140c28084a492d31bb44b449858d2226124d7c387071a06144d74ab786ce0d940544ab585ea26ba329c6fd0ebe1d7422086e30ca60c8411486aa95670404095476180d603223afc7610dae1d7a558c733155f1b2c2424aad88ca1282555c44b0d7d287e0348a1e95531c1c3994aa7907602a2552c65505052a8e13b81d4954301bc12e4a9f88d6157c24e4a9d8e0e1d3a3b6c81f0eda00223eec81d0fb91e0640e878095371c3454cc52d0e651fd63fa83fe952f196c3a04a958db61242549c46f09ba124a4dbc44d07cd0b3e1928323059e26da548c31f04960c52547c315151b1ba424a4a8b8dae0c82544c5b70b7225e2543c525090d2a1636584869507016422583e89503085c2fc4a7f85e60bac05447c185ce1f0404d4a7d8326165253dc4d514c925863b48960884f109c24b47898f12026a53cc3cf14ef16c42f94a758306051a539c09b0fee207c3c34a7184520c8252cc60d14b129be29384868847108c210874294db11942434a6b83fe0c42534c205062d299e21485ea949f039c5274a6588961652524ca4914c71b8c1894a61820a0c9252fc6e306211fbe3f783fe94bb04042554a5b874e186c2ef4a3d81ae28f252cc5b10cd6176252bc5db0d9e122252ac3a70915294e080832294a30d4c1904a4f8326292a526c4cf1497016408e4a498e32238a4b4c6ef12d1291e2178160948b047c12b4a4384420c82520c3bf0bd51fc60ef82468eef0ffc3bb87f0947f1b841da84dd092128f60bf81469477016426c811894730ef42f44a378d92176251aca150402096c2f285e9084e00bc1e34a338c5228c622583e6945f04041924a2d8b7e1bfc1eb862d0c0928ae317825894531bd438389e2944f176436487308fd7112422883ff00fa1fac40f8782943314fc50c4211860e0d741a0420d841a003c1084a25835e0bd41c54a2386020c423e9c78d102e1f4a510c6670e61287e100825a943b030c0544a1b877e124250cc471092d285e2df83b90c5a17a250ac201078a17a2509c0fd015128462388490941f17042f14a0d80ce0eec1fc4a0b81860b1c054476f8ede1fac1ff4a098d3215943a84a078b621762502c8210ee1280e22886be94030f7431883d893ff1c1c39849fd830614342c1475388ca127a3a8c7530d821d424fdc713066527e636386cd0e9d27be13989ee93ef0ee42f149f58d321ae24f9c6df0e8127c61eb84ae8fdb1fb41ff49ef86de0cfa4f6c6fd064527ae323833a93d3149424549e784ee0d124f2c46f092525ae38f872512d50d861af836093c715943a749e18e0623624efc36b06da02a24eec25d0396097a4edc5250b2927661ae832293af089405449d58b7e178a4e9c6850bc927460f88310939f08a412d47e7902e1f9a4e6c3d70dfe12aa4e5c473092927263868732938f0c8c4e2c6d70681270e1dc85e893830da437e875a937f00741cc839b07f126f617f831086c30d8405449b5844a26d41b289bb8dba0c9a4dcc2c5136f05ec05449b586ca0c7a4d9c2ed044a09724d8c52d069a19d439a49af85da02a24d6c66b0d7d26ae0f68310935316c430685da934f0c0c18849a588e2124a4d1c6e5092926861eb86048f3b20843ce499f8d0a1cf24cec4eb0251266e29384c909151ee641087b8923b247400e499988ca12dc24448ff91fe20ec00e47bd902e1ef24cbc69b0d26265604d83ff0f1220843f6499386420c940c2810a891b1b9424685e8932311bc255498f860a0c4a4c6c5bf0c5e180a4c5c17f01ae04224c4c6990d75261e2b28590930b15743a54983898a24d24c0c46f094925fe299873292fb145439747918fd21df604d877d0f2125ee2968590850f0aac15381cd050d1dd6004809b0ee220843c4477380121dd43b9497980120ffc3b9881d0fdd25de38687308f831e1c40f87c092eb06b41c44409881200724b9c4490a5616524b8c51b0abe16424b7c4bd09ae21da4b6c3b90921258e30c860f12c5) (q (ReplayFast.packedGroup 6 0x1da446d84f509e22e5c1ef849b0c4e2e3c5c280e701c203a4441816100ee02ec3c48771172a23745c688b105c2076411f8213042e28b446f40bb80a60b9422880ba972b0bec5ca4b85822e04745bb8b47009a1e241a187db170e1e645c280f8972f1c4c2b48b7297271344376871310662334469876911b613d40c9818f032e189c4418b8f0f122e4c07080e9022a1dc417d8b9511ba2e3445882e103b2091a5cac1db0b6a2b1436a4b9391a62334419871316ee2e1c46e8b8d11622e461708b4f0cc219c43f64b4f8d7e1aec2248b4e971f1c4c1aa869d0e992e1e5c386d305f60bf424483ad0ee12e365b786850e821b7c38e8b3d076e022c2f183f108612e1e5c58b79170e295a5c5c1db03c61dc423486d50ba612225c4cb790bbe2e1e1d587ec970b11a4243848916ff148c1d849f393e617aa454c8a916fd2e0e1018318970319a43f74b7f8022006c00c880a96fb0d4c1c14b7b8d321bcc3a547f388a61fcc3da4b798cba16cc2ec4b7788ce145c2434b758d2a197435d4b7386ae1d3a3e9c3b70fa52dc62ec823f0b5e084c3014b6f8e3619f43a04051802201425b6c38d070e0d9c53f49898e861cfc32d898914912dae10980ef0651188e267862296d31194537481d802220725b3c03d007604625b2c3cd0d2218025b1c6830cfa2cf646a8b3c96c307842ec4b5f91de006c0088019105929be26580e714dd2d7638989e296b7082451c4b598e262c325abc6010c0a0b443564b5585c219ac5554b53858e160a5a8c5230fe92d3e34a87ec93c71bd44f14b0d8de62c325a6c7790fca0f4a311c623074e295a424c01110912d2e22186be969315842b48994968f014c5a2c19702392d0e02c8629048d2d060268242966324f403ccb3100f12cbe0088b2e967f11a42434b3d8036006400888209677064c0c7819706a21f1c3c44a33920628ca59cc66b14b52cde0a08018966b0c0c41f4a33966228ca594cb3116512cce2248994961f188c5874b318e7e1d0c38d871d0d120042597c0190036201a596c4cb00b218a42258a4d07d2120c2ca4b2b8cb61afa594c73f0e861c6c38e8689164f006c00c883094671cfc3a1871b0e3a1a24424c01b003223fa40ec01b0032207226ac05909aa28ca03cc73f0e861c6c38e868900a3006c424402b81d601e41d4805103be00aa592c8050ae10fee22183fa96470ea42454a8985c21afa532c4350f220f524f7c09f05ed1f5e3708492871f0e3c3eb8774938b0d744c1838305d629fc07e892e93070bbc1c1492f860e0c7c19186d70e020cfc13b8232925709dc57c801a924f20c4262881e8a271ca428949239246260c43749238982136443b492189ae134c437491d894e12a437f83da923317043754915861e0c3420348e9884e2bac1538429092d109e2158426919f0c1c1b888b98e4a0cfa030c0610191216e17582f310b522962d986d491131b744e2486d8b6a1b5242dc361015204f419e48538dc21252428c6e9092d212600c8828908f0e6424b484389a6299200ec853003920fe42d88a490632094436482d90722222410c835104120a6426891c903f214440f481d90522072409c8571025203642f880c901720b440548079062201a3fec8430ff910f621e89ee881b212420647d7908e1f5a1cdc04907350e3e41e838e87bb10f41ee43d9887a0f621edc43d07b50f5621a83d487a710d41e943d1886a0f421eac39307a90f4e1c983d287a30e4c1e8440d907e103200dc01b08190046008840c80330064206401d92460072452c92b003921b6436801c911323a400e4821919e007240fc92100392076444801c9027249c00e480d925e0072405c8a50039201e45c801c8ffb245400e47d792320072203c40700390e6e1cd801c871f0e3c00e439d873a0072200c40100390e661cc801c873f0e7c00e477b8fae1dea3e7c7d70f9d1ede3eb87b68f5f1f5c3d747a78fae1e9a3d0c7d70f411e6e3eb879a8f271f5c3c947858fae1e121ffc80707fd026e403809a8013201c00447f3900e1ff22dec81d0b791ece40e87b28f5720743d54797903a1e5a3f2c81d0fc91e2e410878a8fdb20843f6477190421dc23f0c82110251f6e41087da8f8f20843e34787903e1e1a3c7c81f0fc116f640685bc8f17202c2de43ff8fe60ffa04dc78f01351e1e3c3809a8ef31e2c04d40098ef200223bdc77b001126be02289ae8fd710cc3f54a35802228d2527c397151128362638a4e941712dc53649c7860e271a2f3c62f0bcd281e2758a0c9403183450349ef87362802355c30713dd087e01f821e843b00fc10e40f7807a03da2dec3970b790ec61c883b08d3f10e434f4575886e15d22b8c4370ae115ce21b857287670e441d943af87220eba02ec03b00b9016e01d805a87ab01041ea43d380820f4a1e8c04107a1114e219845281f300f407c44418882282a22fc30313a10f1e1cc83c680eb010c03a4073808601ca21dc43b08bd118621d846088bb10ec22e410b808a042a086c0450219042602281088467011c119458388821aaa118c047046108d60238234887f10fc2c1447b873a11ea1e4c39907911aa622086a88d5b110435646af88821aba2e5c39f0b95161621f85848b0310fc2c043dd87360f721ecc39b07b10f6e1cd83da954b0b3455249fd887e27f24c5c045131512b64ef87670afa1d7c25685a89643) (ReplayFast.packedGroup 6 0x1d0432d86bb0eca2174496889902c2056c03b842f0542231c36389670d82078414b46c78eca252c5b78319006207d459b880c8d83196c2e6868d03c20a5431d8a01057227ac40d869e8543117c1508089101a0c1418b44138ac6164204cc15d0f1602641d484d1168d026604c83a98eca25821adc43308721af219bc4130822122a04dc1c3047d026626889fd14922e145bb80990d8e1b04362848914de1f8404d8095031e189c08b816f01e205b419a833b149a0474026874113d6196c3ef87f5076219145bc823d0d750cc63ee83b0856b0e741cf86ea8137134404c86c50fc229bc24484870dde1bc436086c70c4e026c5c983ad07520b745d6409b89a2189c5c28a49056a026c16e87a081372d9c3c3809b0f1229943e287d90faa0d6c19883b100b228c2198cb6716f219740ed81e10ee20d4419983350c8a034c35d823d02310ad6268862716ce2ddc5c287ed0fea1dbc3c487cf0fb22ea41d882b50b1a045c5da833106760cd4130835086630b7415d82bf047e175435d42b585ba1af435f82bd0baa08fa04cc4d116ee2d9c15a8099031e293408b811d02de05c4078816d009a164c2c885270a462e1431383370d9a1b24365871509121fd43b787cf0ef61f641d881db0bb21adc335823f06a2070c1984337970a0cdc369833b066a27ac3fa826504d20d4400487cc93d71f3c3bd826306a10cde5c284890c8227ac17d87730eda1f243ec83b116f219740f08351066e08f432286ba93d727ac36a46418fea1dbc3bd87d90b7b0bec43683b08aeb10cc21b8592856b13445bb8b85149227f4313864105ba1e8415a87ed0892148c35f841b09150ad6268862717520b745b38b77170a1f8c2ba86cd0d921b2c24487e117261fd43b787d9076216f415a86bb0ef61754133821503912ea616e80590ba7112c12282bd0d790ad62688b77170a1f843b787d90fea1f3c31382dd09122e4c5378487076216f435e86bb0b1a17543358117047e0d4406982b505760cc22dec4d116ee2e143f0876f0fb2122431382dd17260ec43fa87cf14de121c15f869b05720af41e9823f0baa078435f83510b121634198849d176a045a2bac8030f2a0b7431384d116ce2ddc2de846508d215d45d48bb9009a174a3d0c697152e1aea2e9c4d116ee2e143fa876f0fb21f3c3d084d116ee2e143bd8215048a08fc02c81db0762266c09c8ba08b7b0b745b38b77170a12243f085d3172616f436a82fb0ee61db43f787d90d2e1af435d844b0cba0ec22dec2dd0c7e16f25c9c04d0052091a31fc215038208fa2e9c2dd000e000417e86d50b7b16f4321863f0d7516f616e876f0fde1f642de86bd0d76112c2e783b08b7b0b7434d82bd0b7a174c11f49fd8eca2522320c4d116ce2ddc5c287890c821b2c38a87b58fc21fb2320c4d116ce0d0c3cc88050f121e7404d87d50f6a1e1c3ec87c50c4e2ddc5c289fd16162e4c36982fb090e122453787e106b61dc401481390fda01341218247023a087c170858d0d260d4435c8641066d2e4e2688b67170a189c4fe8b77172611942ba8bb90fda2eac3ce84d116ce2ddc5c2877104d22eec50683b113352eee09c835b06752ee622485230b1d2e4e3ce8b77170a29bc36a87e102721fb432186470c7e0ce435d82e106a12c2e003800105fa2c2a3f0c487083212223c5cb930c7b13443768053023a02dc05a8093170a2d9c31386bf048a1af4123863d0d3206ec3c586d305fa122410f80290ee21ec23c5c1bb170a1c4c3c58bb70fc22e2c3b8802903be122c20e867a976f1ec410f478b837611a424486d5043e17543c587b096a31dec5a84bb596ee2e1406980f90f2a1e743f681390a46266c208859497272e4c5d24bb388ce04cc28f8b8d09fd2e965d78ba497632e342b84baf85fe0c4a5c9c6ed09a22e3c5c28b950e262e645c98b7e970b0e541c8848896ff134408e804d149a2d9c3c387d90f12189c38986ed13fa2e145058b7f13312e4e0c984d10dda2d9c5ca871317322e3c3c387c516ee189c3c48b19072a2e441a886d30f3a11a409c846506861e6407c8119009a2e4c5d08ba696332ddc5cc84870912148c2c6858b07222c2458c87ec974f001c09c833506720d4c0e1838305ae08fa0aec15d174d2eb65b3878706861f643cc83b100022eae0268ba981f204625d3c76511c52e6e34287409617189c2688b7716162d9c3c48779173e1dc43f280591476112c1f483e708d203cc1d183d517361b525d2c76911e92e563898b9d16e6045a5c6c46709f2121a5c3c9fd01c203a45ca877093fb2ddc5c3415d8dda1c4c5cc8b8d10661da446d8b970c4e2e3c4fe80e701c203a4441816100ee05743c480bb832e02ea0aec71311b6056c0978ba3119a20cc5cc877117222e54458815d11b92e8e23385170ac213fa5d0c2fb03b206f41a8833893fb1bb42688b8f0c4e236c5cb88cd10661c4c5cc8b77168e1e245c388dd172222c40ae8883141a064c2938a0b1709057634288db119a2e643a28b6f0e821b8436b871d167a103c04587ed02ba1a544fe8a3d0e9612a42b288d8940b281407c4b738e2605c45b94b9f8f0e1e243ec877108d2121c244841907612e760b4816b0e9d2b7656e819a973716dc3f64b99887210dc3a54b0b872a2c2a5c9cb770f121dc423484870a46162c3f686950e952e3626886ed0e262e4c41988cd11a6))) (q (ReplayFast.packedGroup 6 0x7a410281610f420c5c04482dd0d6a0c14181838e9743291c36a85bb0c861dec35d86b90ffe0b942294b8b85f20c5c569c2051165291e5698ad711ea291c47546b588a61ad402c811b02e205bc47a875110331d9c47e47a18d7e2d0c22942d989a20474029804d149a0b643d083ff0fda1dbc40c87e30ff21f6422983b10d721afc244899905ba08ec36286cf07a217e434f47a189a204740298117149a1b043d082fb0b7609a43248697169e1e1c3fb84530d7e08f411d81c8969f05bc0b6833a8f43134408e8053009a045c52686c1169e0b745cf887902de05b43b687d90fee0ec422984890d721b4c3d046c397161b0c58446d197260ec2361c34b0e1a199c39785250a3a14bc5c4896101aa03840748483175e175c1cb85b30fea20dc3bd40d589a225845b38b85170e0b741728add02ce059451d8119009a08f42ec8b790bbe1b4436186cf01aa19025c8ca4d023a122c02683b097172dc4584cbaf11ed0b6626886ed171e1b04526811d12a6014c16c8b0896e31c34333872f0a4a14742978b71171310cc21c86b896e313444b086c116e2038407484830bae0e5c2d9897896e313444b086c1170a2dc24b0c5b512c12e1e26886bf0d7602dc5bf816702ca28ec08c8453009a1fec3b982fd08d203525bfc19b15ba1e9434b87ec96e313445268117023a01340298b4f05ba08f42ec8b790bbe1b0c367899510f219025a7c6bf0d76114c3fd87f90fee1dcc3f680f10d2e1e1a59dc5bf0c5a179259bcb67170a2652594c941124a21544ca4b1d80f2227458ccbaf113d27c637f89f096171a4c2f94ad1933203e23f8c04d0fe12b2643d88e095071ea40f44a7386a60e1a256c4ad159129461b4838694670f442fc49fd809a078c12349fb848e06ec1224989845e0b524a9c6ed1729251e10f82448fc3076c3f08b8a80f301e44a388e0929f1a5c35d494780f221ea49dc6ef0be524365bc8b890cd21fb243dcbaf11f521e626880e101e2045a438c6690cba17543fa877b08d2038424447e185fa1dca211c6bb0d7e0af416cca7308a502664a3801b0022006441f40798132241443a82d90c4e01e209cc55d0e9d01e643a89fd11ae1c4c37687430cb624ec49e884b0e7e01e437186d70e361c74460805105c2103c211868312a2078409c894f0b5215745c782471686177c3a7804d00a60ebc1ab87e085b3189c16c47c58d2218b458d42d991ae24143b282d90e821c6c38e8051081e1b5c37186df12ae1bb449d891b109624143e288c105c21da44a784d7027225445c78b9710e227cc2f181d7041207d411f8247168620a402680531266032c3bc862d0ee6085c4a9487187420edc54189328f8b1d0438d871d00a2103c36b86e3120a1da44a7813914d2254209cc6ed171e1c4c49d891b109604e43e28b7905ae0b945a48b7d0e9d1f165c787131276246c4258b75047e091c1098053169223c4528874e85b31d944ab86ed1276246c425865b05b225445b786850d06230402882e109ee1da44a78b8f172e1b1a16cc65b0eca255c376893b10961f1446081e105b2177c3b4894f172e0b8435f8b431726112422883af0fc31f743bc47c58eca255c376865b1276246c42582890d121a045c78769129e135c5cb805109ee1b1c17287890efa1ee409c8b790bb2177c3fa86d10b6a1064224826d0b1e1ae42ca8749167627ea09cc1d7137a23c2028c93d00a1026604c81390c4e21a44fe87430dda21cc39f8b2910c621943f0840f0d0621ec17081e116ea1f123f0c71d0e3621cc00887e08f8b21cc594886305b21cfc38d86d70dc61d0c32d871310e2208c43582e10d1a1afc12387c5084602cc3a7855d169216a443c41398132134409c89030e7e1b7c36b87190e361c7452488490dda1d0c51984230cb61a0c45a890b05c2078431389890d762d0c11f85d9121a1a4448082130d9e2dc430383cd07ae0fac48385ad15a2127216fc2df048d0646029819102390b66389835505b21d3415e823e948f138458e463d8de21d4a09cc9fd0272039c31e88830e86058421787b58e7e1c6c38e8b3c8c7b1cfc3a1871b0e3a2ebc5af8a47110904e637684d10c4e1c4c5cc8b8f0c7a2d9c5ca87890efa20243da84d10c4e1bb45c78b67172a1c4c5cc863d0f122e145bb813906a61d0c32d8b51169d04e626886ed0c4e2e543898b67171e2e6431e8789170a2dfc58c86d316ee064c3ce8b87161604e45c88b3b06691ed63da83530e86196c59b8b5185ae0e223dacb8517321d3c3a68b8d0ae21a5423287b4966f2d9c3be87ff0f122e1438986bf0d760cdc2298695149a1fb45d98adc964f22c43448681167927f6524873e8133026446589eb975e23924b0c1db0bb124b60eb89bc90bb05bc08b409981321f523f0c8730e361c7459347d5854221923e6c1950b291f161a9886706420c4410981d7047d1b1e35f8b4f08a21e22150cbaf10cd05763b887730f121a5c3f7409982ba02645d280e901c2039c36382a08f43191419d478b80b2090a363c6ed0e2613445cc8627175e239c363808f00a6065c1728451048e09142c986bd0b2a06ec2b0869516a11b1e3898baf11ce2e3c5cc8b97106e22143c4815b0f3a1f1c3b8812f05f62e8c5d08b9106a22e9a360c03d0076046a150c0e714921d0415082e10d810a863b28899118e0a840b046c181ce03a407086271492) (q (ReplayFast.packedGroup 6 0x1e00388cb000e27aa135c5b316ea1a5416e826b0c91085638085c7045a180a003c0070fa905061d681e314ad044e10f824081b71b9c18b4007963a044c46b870d169e001c398873310662334469866f0cbe14cc292851d1162220c46d87f50ece238c04dc6ed00ee0384074816102b60214044808b013501de26886ed171e1fb43c787a6800f1c342688b4f0e560d241a588b1106623344698883000e11fc32d86670e5a01dc46d876711c61bb45c780db01c203a40b0815b010a0224045812f01361fa43ef87f508ce13fc242856d0ad60ec402c814105ca113c35e83e70d320f520a0c34315ba1e6407c811a813704bc5c7865b11aa20d446988cd10661dec0dc8821028204ec00c8a7f015209d415281d701360d5c3be805305ca27ea04dc2fb0e9a0cec359809a81b71344243848b12a615d42338469166e02d43fa8053172627ec3bd407791aa20d446988cd106613442c381c30ed60384074816102b601dc0428089011604bc05d89df01b613dc23384ff167a12142ae85630abe1c8446c86fb0ec61a94054813b104206e43b8876d0f121f645d483b081b713440e180e901c2237446a883511a6233441987f5042a1dec56381b911b2208446486fb01b6050409d80d700320ca405487210b820b4413a8658842b1dbc10a87d9031e2cb41d8447f800e0d2c44188d5106a234c4668833069222c43868b4f0e5e149428e88db0fde1d9c47186ed065a0384074847f02c2056c3b980850112022c0dc82fb10421b5446481410276293c55b801914fe02a446f82750d462622196c70d0e5e14742928b4f0f4e206416c400791a62334419834b0e1a2d3c32f872f0a4a236c3b388e30dda2e3c34a86bb0e961d341728173065a1de4003864901c203a42dd87728f771bb456b885f1296226446386458c8a05823d7c46709091e9e3f688030fea1e9c26889530dda2cdc0cd8355149a045c08e874f009a15c4232899901e61902003c4d115ba1e243bc8a4d022e04743ed8797009a1ebc5cf83b1000e2b423d7c5b30fc21762089cb1d02261e8a322c085156e19123d1cbaf11e11e8602c83e48f37136449946978d2a1d322fbc38315de29fa1c7c36913d9044e3868b4f0226288439887330cb619bc32f85330a4a14742fb80e101d21a5c5d7881711ce0e3c41b863e8d2f2504449892510aa230c3fa816102b61dec09782fb0d2e0cd22fbc7a10f462ebc47684d1170a1dbc3ec87f50f361e845d787bb0bee1ebc000804d172604644cc816701f11ebe3d787a709a22e145b389310ef517de5d785f68f770b943dd493189a2001c23481e9091225241d882e516851e8e2688a4d022e04740b6893f117a0e3c4988767040a2cec4b4416d809a13445c287f50ede1e6c3ec83b109122664369846901f205bc0b683348f4313445c2894112be1fb43b389670dda2e3c4a98b290f1f014c172811d13f6091405b86bd0d322eda361c05907cd1a5e1a9864485b31344386872f0a3a2e245c28b4f16e20b62322c319053a0e0a0e1c697168e070c0c7878e82270d2c1a4870d09a22d3c36185cd02261e845d78817071e239c32280e101d22e2c41b86470cb6197c396863f08ce121436a83a10b5e2b4c2f5464786922e2c41b80e901c21c34473834b169e1cbc40c851d08fe1b5431f85bb0c8e1db43e287a303352d3e2978b178cda1cba322c4d1170a1c3440b838f06960d24322865f0e5a122c24386d308ce11a45b387f50ede1e9c3ec89490d6b014c172811913f61b445c986b492931eec0cd86d102ce28ea322c4d1170a2d9c386872f1712147440c87bb0c8a1afc5c387ed13f61fe402c845290330b9405b86be8c8b13445c487bb0c89205e58b8ad68c8b13445c48b670d762e1c5bf864505f61f160b4816506751eee5b382dd15ba254c40c88f48f4317341a5834909a21c34292818f032e1cbc336865f0f1e04545d7883709a217343c780e901c21a5c118863f08ce12143d087d907622ea43c485f70ee11e863b6878705ba27ea3c7c69704622d9c2458b7704291a5e21984370b1d08564ca876f05ba2ea43ec86d0822717341a5834909a21c34089866d0cbe1cb410a8575175e23b45d78b8b01d2038426882310d82173431f8467090a1a5c02c811b0bee1ad63b9876d0ee21eec3d481e916860b74172878904da2d3a34bcbaf0b9a0ec43ec85f70ed918fe3fa877b0bef06e44598885040a058418b8089060a20b22bac231090e2e4436284670fb21dbc1c7c93f17321d9c4a442158e5a08c432f866d0cb61b042e6834913b616442ba8b2d08a21ac435b81c3175e0852118c3950722121210ac0e901c217341c784670ac6157c24286d10fb21e3c3b6878707a206e415682150c7e17dc11888f911d628b4479438f81d217343f6876f0fc61f641d884850d8a1b3c23283d1116623ac2f98205167623e20e1cb8516ee205c5c8411386960d24386872f0a4a14742978113175e239a089c4d117121b042e682d901c203a4241847f175e2e2c1c787f50fda1dec3f187f90226016408d83e9089e27ec16e8995169e070c0de82428227291c36a85af0b7207140e083d3047e090c172811308a6128435c88f311d61f1447c438f975e2e2c3608ba100b20f9408d83e9089e0e3c2dd82690daa19245a786f10dde1a5c532438f975e1b042e6877b0eda1ffc3d488b3110a) (ReplayFast.packedGroup 6 0x15ca4ecc1970235265e0c3810893130c0c18288fe92ff198c0ed897892eb1b6c24a49698e161cca4afc7330e62107428c87ee92230d4c0c483828abf159c2af899482fb05e40be8910917b06a40ce8ab71179254e48b85d69283184c4a0494f8cbe1c24398494b8d3a1a544ca4949889618444fa4945832625ea4a1c2130bf524fe02b844f127d250634d86bc927f18441e783e681ef11b43cb80f6927b182c379869914ed24ee3058b2092631bd434c8a78922f1b24397491195da0c8a484c3090e0208b419448bd94fe0e1245bc44b0b25224e58686c90be5209e0fb83108f07209c2f1407d8f0e1e0c03e486d8e1e21b2443c65d170121ce34c8b0d0ea21c3c5a4486d8e22265242bc6cf0be5215624a802f0251213629f8492908b1c443a5483b87761252417c4511665209e01a83c6904b112c31486bc903319ac35d48178e3a14fc39f47e185ea0e323e2c2e116851eee0f9820708111e962df86048f3f1ba4249479183fe0c623bac4eb09291cb6472870d11f51ad63f183d085070b2414146a3861a2bea332c30f027e0d02141c1d105051916487863f860e27622b6c3d10fca1fba27fc5f50be608643c883d0895b0134072811c865b2adc1908323045e284a06ac66501a90b66381810113210af6184830b07310a6607a80f30ee909d61dc89a30bd107a62b2858e838b1bd42b2874a83871bd424e8b650e9506e633a8b608337175c367848482db19bc3984165840a08240fa898f100d04d60828477139904ce25c8a6c8223132c228819713b5026e35f86bb08a211244cb40778a4a119437a8565150e127c08885908007189c001403982662e8a003c3491551000e0018007163a00e43838077122100e64828039013622d206ac5b316c1026e33782e10e5e1afc2928443121216a42ae807712221bb45398a9c80ef29444724039920620ec5b688e48007000c432800311ae2c74003800300721c3439985250a5e147400288d5106a1cc432f866f116201dc4718387071a0bcc4ef4077910622c446988cd0fea20cc04d4039963a001c00188c90e1a13445a780051106235441a88d3119a20cc1a488b102ca236c09a88e301aa1cb432f866700720e2455b808502c100e626886ed171e0b5c53f816300ee119c2428487004e03843f0803900b21e243ed86d080ef1bb45c78077132a0384074803881ab13441a488b1106a235400288830e1a059446d813511c62d3c46988cd10661cbc28e816d03361a5406a87f501c203a43bd816102b606e4044808510422adc09d8a7f12e9066e35d86a30e9904d61b4813512e905b637686f111c623641b4857b12ea16a416b8b4a82cb2d3c46a8835119a20cc45885250e5e197c33388dd03860384074816102b602240428ab707120b5c53f8299053a04ec41081b90b860c243b681d50f52084c0f4823e80072c74003800302da21cc412870d0e6219bc0b2416782ce05c42c8416d90e620941a4816590c62db4433413585ae0bcc2564003800e2c740018165127a2134337813482cb24f4426870d0e620d2409ac8c116da23c2049c2fb10d9000e58e800700060b62048c2fd1629023e15e82b3047d0016386834b12fd000e32d870d0cbe199c337866d0006039c07080e90c7e024401c883d000900e60478816800b1344073863f01d203840028467090a0e840498135108a00e4413882f0c8a20da09ac16505f61b540e281c70382090c11f805905ae0b741d883890fb20d4c3c38135067505963b687a90fb207a41d8856d1685024e37787bb14a223dc45988f9040a16fc2f5400581ce18fc07480e100090246001866f01ce03a4070866d0cce197c28e883d0c7e00161ff87ad012200ec01f800503d2090a048c63f0659000e336866f0cce197c32d84d10e1a2d9c5c280910e66070c243848b06961b4c23384690742024c3b780030fb21ad2049c8bd128213fc10285ea8007134424587ed07fe1dbc3d287bf0fb22e440cd80970ac61f141d8800304d902462688b850cda19bc333865f0e1a1cb429985250a3a20f41ff877702ca1efc3d6879f0126024402982e513f6091c13681e904ea2e4c244416589a22e143f6816d10321e94244819b0da605a40b28334903313445c287ed0f4a05b440c804d0336059c08c483d975e23b240cc4d1170a1fb43b7816d0f4a1f640cd856307611a8e16b8ace8aeb16cc2eb45639476059c52642d98e1a1cbc297851d0e620d2c1a4856301aa0384074848305b215d431f8b89065918fe48b883d116e221c32288e6865b1a8c4618baf0c7d0b662ef816b83ae0c6206ac4d117121c34397852f0a3a1494398834b16ce2e1416c832d0fda1dbc06a88190fc61e943fc88150fb2066c04b816b02ce18f451d811907a2114c02686b90d7e0ec434f823b09121bbc3c7c6cf0bf1158e386873106960d242b1878e902f014c17287e193f6091c3d3c76d15051e3e3518baf11651a8e351876b975e2212351c16101121a8c1028baf062e1a96182830310591a8e4a188570c8a23da323c2dd129d15d6268870d0e5e120c5c485250e620d2c1a480410076211401c8827105e1b0442a83e50c8a291c323456d85ae0e322b1cb890e1a1cbc297851d0a4a1cc41a58b710b66035424185d682db134408e8117149a05b227fc439086a16bc2df893b128911fe3f785b50ee509d6369846915f9)))) (q (q (ReplayFast.packedGroup 6 0xa9c32d86270512052446e8bef028e238a5f7c6ed0e0e234c466835306562b944ff834f153a1d343e584f90d2a2cfc20c877697db2a8c00a827703962f8e42d82a291d3005400788ed04ee24ac35186e110b623a2551c015001e23b40458be31255088e1118aa297d70c344e8889c97d309dc00a885b002a003c4768be9125609dc35186e111d12fa65f18be1002a003c476827705522f9c15181d706ba23e447d8b3311ed2f9e00a827710b52f9639786c90e0e17644b342a983e62f741544a4183e61a1c5204bdd8cfe2f725f1c015010a0d825f0c015001e23b438f85550e822f7e344868100352f76343801a97572c3446f4b3f8cce177a570c73d08561cfa4dbc057136d2b5e180831293cf14fc2a88b5e922b1c743a048ed82861ca448a89e6917303a40a047eb81c22cfa20bc2e505ba29321bdc6b10d3a16542c78197149902b638885610e961ac42c7401f803e23c418c83130d4a080c104803503fa22cc47b8851113e19ac30e85150aaa02b447d432f922e05ac2ec41b986921cc200fc01f0625051e1b188b880fb118c243401f931e0c6418086a5040600c40fe801f11ea06b40b081590a7a051c053809f03020bdc1c1401f8292263c18c86a5040622cc0fe889f05c2082447b861d0cd600c400f830111ca075c41c88ef11da20dc0dc832f00fa23f45d5841706f61fac5708160882f1b8c36e875b070e0674220432f8292263c18c81d706021a9400f82031166082447b81fd113e06e4170861d0cd600c447286e30dba20e4477883711ce0d2447d873d0e7e10ac2a1868d0c76192c5ee87130dda0cba0dcc2e10c3a19ac472883711ce06e41a488fb0eca23f456b871316f20cbe5c78b970d7e10cc2b087d3065e1d3a0dcc2e10c3a19ac47288ed106e01f447e876511f61494056c917037101f63768b8f172e0a5c35f80ad082e01f25eec8fd17561d6c3f5c37b06da051c0ac42958fd60a525dbc3c510a12ece30f8489874e13342444ba38e9e0afc3a5427f86be09fc19f4af98e52050c1a046518ca22be2040c1a9010205825cfc51515c92e66066811a96ab0d0c3cc80f8969314a439a4b2f83e2080c41f4aa3861a171c0f58aa28a27050c2894b138dca178a588c06b02490d6e01f835a93b3014c4ec456d872615b2571c525155119061c88640930b2e645894423970a2e7a1adc35b0845252e37f898481370d6c04d415d8872057203bc4b300ed18a63148b54905f10e44a54433886620ba2afc4370abd0a6601e8298953710dc57147178e2e2eca526c4371691215e37b88568adb10dc2b641038dca124a009c013020528d61c88a4c92570c3449542cf97260b3a50fca1f14692236317888c92830d2c54d493185ba2502305c60b126102ce1a480b280731c5c01c4a6585e22c42034c63300d10dde37e837694bb1c0c52e47d38e222e8a31ec5bf0fa512de25b863c9377010453249898e0626ea481c703176d22fe45f8b2e9093240c424443d86022622024c04908790f7602483dc87b701241ed4b0b88ce11a43bd8b0a97b707441194b0b8fd21fd41e88b0a97b314042c240bf817e01d25ebc27b06892f561dc849497a71a0439e4bd1821a04aa5e7c8d115a623625e6c611079e215e42b84a0979708a438087a496430bd45904bbf8d0a0aaa5b2c35d060e0c82588c1f9162126863818b14895318c4380822907ae268430282f505da2efa1f5c4af07d612a24d0c2290c622d944d0456d8aca15842b64a1f8c66287a5e4c309061620825b2c6e70db208a43188b64978f25f44b64bc58cd60b6c35d4a0f877218cc50749f3878a17ac4f985c10a7e15440084b7d91962df45ac47a58c5e1e925e1c67d0e792f061a98b5c977f1b9c53049939726264a1ecc04907b1298655b8aef0151096e530807304b52ef6183822506de0c825ddc5570e852ee619086e909492b4e308869915a52ede23b8105095d2ed62268592975b1a4c132864897570e341c2836b0f212ea60178256974f0c2c0854ba583da07f41ce4ba1892a124c21283c89727011402383249723064c296859486ef08941bb832097170964016825c94870c24521478f8f1e12825c3c8e1069222c258ac0d716292d965b2832104ba01bc55b498587ae2c6c4c284a497031a640e2406980d2080412f4b7f8e0e2c324d5c30313552dc61c182d50f212d96021804704b92d2e1ae83849667199c5004b2d8cce2b9249dc6f31275040e18581029653199c5834103956e02a40818322964301bc12f4b1582fe042a57ec309045a0c9257dc53302652bb6184839a94c30964060825a93770c2c530488d8b7e08040f7839b0c092076446881c863f26ec18f4ad3879e1bd42b285f30d921d2a50ec1771439299e2178a66934f07d44d34ad1868e0cd2567c3bb151d2a1e542872e8913122436785d68a37146c2b085909507112c2c7447f8b6611fa53cc6990be90c9e17a82ed156e02a407e8326933b03ec4ce499182021c0c26f899094e70bd41c14a6d8cce1cd2528c7071441284e37c8a1292d314844b4414f829e05542ca4a4f8a3615842c7432d8e020cb2526c76d0fb20eba523c66b1169284e353836b0eb527b607e812a93d71ecc3bc42af85660abc2fa47918352067405440b38f22232a058c0b101661afa0bec3690dfa0e1c1c2817d08810b661eb82d89007039c50545739006) (q (ReplayFast.packedGroup 6 0x2e2e36e8b8a886b010421a42d989ba0b6250fc6dd143d2c460d78b109483170c5204ad58b0e2b5200ec5470039307e1838c1e95b71be456d4c198e0230621e4c42907911a9617f86a493a716fc4e9486390ca31cc4314c8d8c4e0912645c6bb0d7a10542294b6b96d6046a339c52f0ce61cba644c703145d321e343867f1679301e00c8011180d313645d8bdf189932163448b5e9907080c511494793f6251a404c391072e175a2b8c8090ae132064c7880a98ff01ac0964c7d83ae29644054c7b87260e5c2f94c4983c22962538c1ff1891226e3808a709017202c0fb81ed03fa201a405c89b040607c44054c7980660f1a5aac03d16a90136074804c98ef0b341434c7586020cfa639c2ff104d1cde39b807898e30aec2fa4c6f8e3e1cfa026c04d023931b6340827b054931ae1d5848a98d3148c224859498cf17042f24c658d121d0220ec7110ac21d3a20cc41908392b5626b8ad510e9318e104831892570ee44958a16983b0ee4547892b92561252449c699112522462e08c1c909b11c4426488b91162242630c34b144129de30c85da8873183453b4437887210dc3a84c5d8402317262fc319131e07b40fe882c98bb07bc41644bb8aca12ec5414181867e06041a24c5b877a17b2622c69918893166417886d0e99315e3a8874f0e2220ba62ac067006d06060c081449897078c625401d8a7e0072629c5b70be93146338882e988f07d462343c980660f22627c707169e20ba20ec41d0bbd3136340801900221ff261ec0b51879312e1d685da989308240fa880a988f08244164c458bea1b245bd4aa39546127a4e7c2290e0218bc44689ce988701c41dc863307f12b4e56987fc912b170432c488b912a2b4c4454c4182de127a61fc50f08f530f605c859283a30c1c0e84aed8dd22bb452e42f183d6095c17482f1015130ee112825698731c4c3a64c3783da07f44144847873a211a60bcc05182e0c7a5edc307067e0c8448fc2c917b50e561c98395123e159424e41d183a230da610c03d0082128a021c0431841074619481d1067d30de194833f059208ca5dac565096d06560ca8bb4969b1a444124435886a2d32556c03d00822ab44274c35887e12ba57ec70115f9309638f873c8a2711c42894c1f8e0208bc1b783289833171c6124af595ea238a42ac10109be264442a839a943f1b9c1148a1f183130062a88c0082fb0da4602817c9803004400d8c0093d700fc4f54c15861630523d2c229183e1e945768324986708a418f432784520c9a56dc72115b530c6114832704b930be1e28c2d840e17aa615c1af034202a2614c1010c7d274e0fd89d29803006441848819102300444d4c278d4e0122612c22d0c09308e48c83be898f308c25984c71269308e4a684bb1265017e02f812c984301b40544c1f80ca08a418f8325171626e40924a1f8c5e287a3cdc4d10f35012630380490c0505f63b2871902f9307633e85ea97171b9c114860517162bb260dc62f0b7e285460c86ea803b154400e4c1984522bb43d24bef88fa20745f74c17844a02a260ac4770dd52bb61858aec9827004400c801b103d007600c801100360072608c01104150efe1e283bf081a303e00c801b073130362e186ea981703bc08d4c0987761262603c01b0ff905f60be89c0980b0114023831e98071e5407c4c018a861a044544bff82de046a5fec0ef04262fee1a9831e97eb145424c4997932e129246ac46f17e9075646a81d4895323542544ab591aa2ad25efc8d517bd2f7646a8bdc943b235450e49f391aa27ca193c8d5064d004e46a801294c3235453048bd91aa22f23c8c8d50f210cb646a832c8bef23542fb4b6d91aa2db2008c8d50021006646a801894ff235453f401b91aa006a4e2c8d513892ade46a8ab6937323544dc49df91aa277a4d7c8d5135d275e46a89d6859f2354167436191aa0d82054c8d501512fe633385d884b718bc2df888d143e096a5abc5bf16de2d5a285c50b0dd52fde1bf832297eb13744b64bf38c3a17625f8c3b909312fbe4aa88970aa6150404c481d8aaa14fc2a8881c97db0e841fb47cd88a21f325f5c2ef07092fa6077831e8f5b19bc572400980121eb40f34be7879e1272477c66d0a6a1cd246ac8d511dd2f962288be3832a164a46acbaf11a9268619089a1063d2f860d3838296e3064c2c849eb93d6087a551c6cb16f5294e38f8740925707d41048473073923b62da81c891d314b41a68aa8919f03ec192485b8e06294a102c20514450aa61d385de85471c0c4c041d583aa09dc49584050546233c354835d16e10a8e4748015001e23b413b8aa30552216c15181d717ca23da5b8c2771546005442d82a303962dc2495c01504ee2a8c495885b054d24ae5518277002a24ac0eb8be29257005400788ed0cb62a8c13b892b055207541ae8be097cb2ccc47c4be191ee280447c42238c3a078c1d68b3e82bb14740ae41d584ee2a8c00a822310b60a8c0f8889d061a09dc5518015001e23b415481d511d2216c15181f103ae0a9c32d814705120cac0a488cd11a6237446b88e30c3a2f944ff851d0a5e0d3c3e58b790eed2bd637a88d893a324f45bd83cd15e923a600a800f11da09dc551885b054e0a8c0f88bdf11c107565f088e903aa0d7447d41d5802a003c476827715460aa45f4822317d60c344e88be711d2171c5f681d503ae) (ReplayFast.packedGroup 6 0x336261ac00b19550ed600583b49743002c5d042b580160ad2495c00b125530760058c1c908f002c423432780160c9a615c00b18552d5e0058b568f4b002c3d244a9801612a255ac00b156928760058a1c974b002c5d24a618016298245ec00b11791e460058790857b002c15e47bb80161eea196c00b06592db60058b6c94ff002c53f439980160e621cfc00b073d101e0058406937f002c4df4409801610221cec00b073910060058400923b002c48e49c58016271255bc00b156d26e600589b893bf002c4ef49d78016275a220c00b08810d8600583608153002c0544c338202049a502c03d140930c62b48b9d0b21307e26e84a497f70b8435d4a5d8e06297408084e318692eb61e786150d322eb40778bfb1125265e4cb84aa96a7089c19f45ef8bde2d4a0e9c5ef03a5089e2f78c98832b089c0ca420d841a065260cc5ef196928be51781949137226c0ca4bcb979606524e9c9d3032924ae495819495872b0c0ca488b8bde222a5edc5ef17b5273e4e7819483a317bc0e842d985b20652602cc1f03292bf657e8194864f0c9c0ca498d931a065250fca1f03292e2e5c58194979b30cc0ca4adb95b606525d5cbcd03292e4e60c819496af30c40ca47a58f4a0652024c0490329247e2f7891e96772d5c0ca425b84b60652254c4a9032927c64f88194963717bc5d5494b92960652446c88d0329284e509819495e72c6c0ca49d593aa0652484c9090329070e0e18194865b0cb40ca4135826a065231ec63d03292a9e59d8194842b08540ca45e78bce065250bca17032928ae5158194945b28b40ca49cd939a0652117c22f032917fe2ff8194845b08b40ca43d787ae06522fec5fd03291a9e35381948d431a840ca45c78b8e0652114c22903291be637c81948dff1bfc0ca462f8c5e0652318c63103291c0638081948c5b18b40ca42338bde08ca2c1c5ef0b0508d62f782348c0f181c0ca46038c060652302c6050329180630081948d5317bc35449638bde258a357c5ef0d5d17162e281948b7f16fc0ca43dd8bde0f7231ac5ef0c690f6e2f783da8c6f17bc31b485f8a3a325a41cc71d0e7d20d63af86f91931053e3e5834e814b149457940a38896053a04eccd70135011e30c86bc808b065c2ca400b9072002c04e8045008e0c7c1a986fd10be1c4c3808b0d0329002e41a883900161a945c9409d9072028c04e80a5154e0d74602883899c70d2c4bb4ce18a2a282a32bc6570d3d05b6386816c99bf01c40808ab3136a30aa527c71f0d5630ac4e248f986ba0c1c19f48df88a20b9435f419591f2237a0c6c44b149e12ec2b2852b0b2606540c6882f184e1af266ec71919b9048661581211369097e038825e99bb1d9439f4cc98a4e332266dc82f184e1aea559c4e5156533661c6838705e60d82543c667150d335e38585190e5d2a263378a888fe30b843f84cd5805a03220b6c34902d9334e180814699a3196c5724bd1813e03045e84ccf8a662cb2666c34d13fd332e0558452999306342c84a7d8a4e29f247ccbaf11f11cde3958736998f0e341c3836715692f763108a2682630d5c0984adf97ba2b7a513c1e1144d331603884df020204a262dc63318b5077e0ec81df12f129d62868a7486870b741728342988714b465d4c0f8dd232521dac3bb076a303a5efcbdf0c66310c50a81ef0735330e470834b11051bc637888d8841b08340e58048881b103400d801100320e641ce849099831b6c64a4aa38dea2a8a65fc69b043217ea591c0e9164532f617282dd132932ee3378cb9869a1cd2331c7090cc61cba65bc7dd0ff532d6392833f19321d6a659c565094532c639f8c018a7e3002648c693192132be30c8b3e85030a0419f435586aa0ccc15c874c995b1a1c33f801899270b846494bb9927624f45868b7b04260f341a9855d1771309e3a58751056221b2513c675144d089e1138c26995708240fa839c995305e40854ca7869219d44bb4ca58396073c1904ca385fe0c825ffc16917fd319e33f8c6695ff0c2c57f4ca18cce254264fc3bf0bd5257e3f7870b12bd327645a8c7311412f5e291851709062f5a48bc9170bb131363648bf295f7039c57d48bb91761a246264c6b8a4631aa64dc1db0ee12fb60258bec8beb183c2fa4c998caa0b342c14c95881a325264bc467090d325600c82b4992718740f0823e90bb05a442e4c798dfa290a5ebc47f0bb525fe11e811a8f5f1ebc23f85db12fe175a568c72717ad10a62148c788f071e0c2f249f991be0f5c46c47af8a3a1eba4c3c4bf130d034e069811682631c4c098856913f22b42394c7290dd532462db85f28c23184430988a6965f263c462cb2f1189323e1e4849898fb13e4235849c97bf18cc13a4ba1806a0e6253bc6e10e4e1ca41df8490924b2f7c3a0481b80e201945d047b784120c522fcc041007e17e232bc7b71035172e1c8839714ee24920e9c65703a6172a61fc0dd187d0ad6008801b0569274e31789d2945f08a438086df0dc628bc0244c5985fe32041884b0b88ca2c2a618c70118611e9638087a485e319841784c298e0630a2585c6c5161510de21b8c5886f71a541bd4c45846e31f22fbcc050bed306e3798c4491271bcc449447f872e11fa5e6c7011835215623788548f4b18bc3d24bad8dee2f32178c7151759000e11b8002802b005417843278e020c9a440c42b1101))) (q (q (ReplayFast.packedGroup 6 0x1b5e41e88708d8f20f43634641907a2b72211c83d084518f641e89948b7720f43204511907a2432207c83d166d0ffe41e83fe87d720f43b74355907a1dda199c83d0fd90bee41e87f484d320f43be4139907a1e22051c83d0f0d021e41e87ee80af20f43bc40398e3a1c6c5318b3d02720f945248039117e08dc2888a6300ae1b5c37188d71192021c05180ef020207265da88d881470c94191836514cd021e09c83e51492298c288803911ae132445f871f11921c1436b86e10dc61b7c43280871106149c50680e70326266c099859111a2045c1d088d90aba03bc1f585e2810f219446b84c90c2e20cc466840f0de608dc395855717762c741bf8bf70f220c8407782ad0d322dec10989d918a6293201cc8bf0a22298c09c871f0dae1b8c59d8c11081e0f9431e88d711a2132401c88830aae2eec04388650e6e01640c48c0b17ed021e19681a7010e058201cc83d0e3e232c52486ed0a22235c5cb84c91066233409c805703ae1c6438e87050dae1b8437186df141a00e4432832d0156027c4f780e301d6028c0e482fb0ee22e3c3c441c9907a20cc46683550f1226543b882690b760ccc0e48213128527be293899b14160e844f788d89677298c46449ef93de178a533c1cb0465250e1a98321119122fe45f8942802f003400b820a94bf2f2c114898907b12636114898c928704e402b8a490e3a1c6c38286d70dc61b7c00c801b11522e842f1862f049a2c341a9832118b922fe53188bf0a22235c09c83e51492015c10081ef08021c1436b86e30992297c31786331285297e09c83e514921c6438286d70dbe178c1d08425076e2344312844b07c60f3459d8bcf16f6157448188c8917f298c44e47398c4a229a2f0c98f14e10f963b48d00878706d455b415f83ae1f1209cc05714921c6438e871b0dae196c34185e10d0a1ce400c801b002222fc1cd8b3b0d32183c5b18bfb14e1015e2888a5f0e3a1c6c59e86df16c617ac1db85e514ce29241e1862f11921c7c46586ed11a2235c3048b8f113a13341d0871d0e362cf438286d70dc2057c46c80570ed22eec4418d091a1a113c09c83e50096016443284e31a0504e61e689bb095e0d5c09c4d0d8dae1b841f183e9079a016425584e310c9015e5c78b9708960f8c1f480571375057e46888d70dda133438e871b167a109438f86d70dc634340af88829a1b20f446886090e3a1c6c59e8425106623340c68d0b8ed21d0a1e1ca5f0e3a1c6c59e86df16c617ac1db88d10a22235c52485e5099a0f0c38286d70dc6250a684c0ef020221940738a3a9287234458d863706a6232452183231286100408288d882bf2eec0af8161147a2fda52ec6d70dc6275a4f7cc890bfe2972053c0a713dd144638d871d077e1b842888c118e361c743718313167914462a884968a17006c60845098a12142a287c50f0a221baa683c69b05b61af258fc4c90a4a2c7a574c4e315d1234e22d81b50b5520f641e88d29a0b06cc0934d03836604aa495c4e7125527de31685bf13ed307e1eb8c1e818b169c06285a29a03152c3a14cff83fa0c6267ec6ed0e9533ee2bd8758803b007466dc5470e7d2e265c48cda92871bcc4a143558e260d5265fc16903312f9e37b8be69967184c65f4c098dea32ca4e3c17b138d090e0d78242803b139c00e45138a82144a46dc0a11855161e2758c0889df161c27744f58b0e13d2278c58709e106de2c381b68ab7161c2ad45598b0e1562279c58709e511862c3846088bb161c22e443f8b0e10fa2c0c5870b0116ae2d588da8b4b169446d45a98b52236a2d3c5a711b5168e2d188da8b5b16b446d41b18362236a0dac1b511b5067e0cf88da8347068c46d41a5834a236a2bbc57711b514f629e88da8a7714ec46d459f8b3e236a29cc53911b506ce0d988da89b7136c46d44e389c6236a270c4e111b513b627688da8b3b167446d45998b32236a22cc45911b516862d088da88b7116c46d45978b2e236a2bec57d11b515e62bc88da8af715ec46d45458a8a236a2a6c54d11b5152e2a588da88ab115446d45498a92236a0d5c1ab11b5153e2a788da8b37166c46d44e989d2236a2a3c54711b51d9e3b388da835b06b446d47698ed2236a273c4e711b533e633e89f699ef1a0c31e401d8dc21c6c00e4cf58dfe0f5c30246c38c56136436149a3877213ac4d14ad98dce0f1442885eb0a2a2b62626c667189a1cba522cc2b044a29144da49c782f205dc4e348cf8616233a679c70116c932de20883af196e114a0dcc70d037131fe0d78c7e99e3035c093494b8c62252a588c1af06592a4617f89b5162230ac55b8a91024933be318807116ad12362e1839e84eb0ee413a848d092d33b62df86ea969703f409349cd83c22ce23dbc2ff0f6d23d626e89cc91b723d45d788da943b1c7c5a5835d04220e1c1768a1c803b00742494ceb8cfa283a4ebcab713ad2f7e2758bde99d330ac0954ce78b8e1c0418486ea998b33141ed899099cb0d841a04cdf93be1d7245ec8bd16d90df61be8ab519b303f418f49438d32183c1e789431759331e1c18341027a2ad255dc0fd0151085611682150ec32aec19042c3870e0b0c0bc80c30151090e17a876083ab090c14582448303005c13b81d5030132d61ef843486531c041944cab88de1bfc375400b8016331a64cc00b19bd293e0058a4e8243002c0904c978016) (ReplayFast.packedGroup 6 0x167655b84610802108454a8a428b0b012464c83dd09d60fd44ce81b308b6115455b85850b3a2a545218409080e1032445c3690dfa290c1ce8494849b26743198123049a094c1d08ba1057a0734447888b06d231e2445cc990092048c0eb8cbd035e30ac52e8ab705aa1a4419f89a912ce256448588578e260712403c04902460e3c64c86330b0e09344a68951100e048c0eb804914022ccc33589551182293c0f58905105205f407d895717820c7a403c123071e06cc09580fb186e235a2c3c3dd03fa00d446b84eb0b0e223c63f83f5084211821c7c123049a0124403838f1132048c02488c310510e3e024830b01f60c7c1c7835306ba255c5ac8904900f01241ed8123049a094c4c8881b116a222c42b8407101a0da437e8635063e2d940fd80fd11fe201c329876502da20fa329c6fd06d2194c1c585810365222e45a881b00920f6c4c8888b024624cc461881e92670124091824d09822eb2461c1ef0c6922d602481231133080431a488f836613a4096488b8246206c42b87fd04021e9242bc12303de1e9240dc0fb04951e9631a80488f1f26d4674424b936a30ac092406b8246092c0358ab7063d17ee44588988b331e8c46b412b80e213b409541238246166400545c795a620322ccccbf148916161c589ed1569131e26083cf0c2a1bbc3c7424f863a0e0a091c24f0246089421d40658dde1854032443b985631fc55d812684af01ac55b838282470df40918256864f12f42b28aa286371574481425592ba2d64483424f8242095455a837d01fa093c092425582420e0c55b806b04ae0c74092420d92ba24ec4ac41c98aca306a0cac5010b01048e0358ab7148a0e0a032c3cf098217ea024ccef0e0208a4193804904ae28ac522806500d60cb455b86e70dd20c2c1848bcd102610243fe8407080203bc07e81010246304c21d80a9103613040ca882910ae16141d38465090a2ed46814049864e0124035825517160cb2024c2290e020724050804905fe226c4eb81ed03fa32241b484c680931e940eb82290e020c6c44d8c8906a60da402481eb0b8e08343488af516ae18243d28c8511ba238c22cc74d146e1c4c523404984520c6c644889b06d22bd4380832501f60d4c0e481af01422d5c30487a503ae0c9c6428cef1742131c01881f900c204b422180490d221ab4202845d09d21ae422c89671872242a22ccaf508b219ac3a687131169116649c89571672231a024c1af025a1e94114870119de28bc02485af0b8a1164346845d0b42166439d8b570c121e94642888f12ca242c0b688c2911f2fe447044598dca108422c849709dd131e204839f0d5a012218dc1c9035e131c18d8124898f07240d78327070507260eb83270e020cb455b86e70dd20bfc1858309179a2e8407e8101015206541c1810101de2d5c30487a519de06cc0d38121092a2bd42e588e3098e0724425888f126606344a6417b89b611bc37d817a84eb18cc13a41a38362068c0544d0988e60e72681c5150b491d1e22d80a88b5706c422d85aa8c8711cc1dd839c87a7190c1e981c50fc61c3c19946438e8e1b542f8864307a634063f28086999b2b5c4504cbf85da30aa05bc0b70b2117c62b286cf093a1b242f881c4997b01c4275812c84c30994130863c816f02dc2c74c3d8aca30f25dcc76900162ee464bc1a5156a0e1208cc32b000502be08b80af02312c961aa8b24900b0d5440248859192007e00f8884990b08a46794c4b8cc6258439786c90bae312c1d5878698ef30ac0964c6385e6020c1554c5d85ba08fa5fec1e31681265e3748305132d2f861ae821117c2268255ec633138523f65d788fc95231c0c55b8abd14c1236e559810111b60b3a244c4cd0c3e0e9c2eb84890bbe15d436785b5004a038c242877b0a3e14c417d49d781f62a4242bc85713ad224e2a3873a90af0c24185880c8bf71a6442b889317fa17ea4e7c23f0426180a3d2c7a501f6273a629c66f0d7506ae0d580a8984f19bc6664c1f80721cfa608c66f0c4e0b845554bc380722f0a605c9a7131e318c4144bd78a961cea5ddc36307c12ee655b81b50015091e30c824687c30e141c381a51569091e33581e105c2091c2ef86bf0162008c1f08cb696ab0f6430042cb869625a20bdc57b094902f615582a5017a05ec1654b1d98ee0a9a45ec8bd12aa1a2434080510e3a1cfc281868512a223c430c892d0bb228042d78978917b2c74482870d117a223c1a58730917b22f44784b3b8e062ee2345c40308161a2a59bc6ff07ae2ae258ec8f1138f0d7464b8385138e29fa41ac7250eba20d419f4b0b834a06d4054480199422b9229bc53707d62002165c2cb01512b7637d857b0eb9298e64b8385036a0d824c6c701131927be262894c93d719c419949d9836630ca42dc06d156e216a4cac4710a7225b24bcc2ff0e021baa4afc3b919f2286400c49438dfe11bc60f490d875e22fe3ee8086910f2b5c472487398be2322438c7db075d21b63408c84815f02bc32044b588ca12d4243483d907a257a0c6c83d03191fd641e89ea868720f41a147ef907a221a3f6c83d19791f0641e8cbe8f5f20f461341df907a077a3c6c83d17ad1e2641e87ae8f0f20f44bc477d907a2d523bcc83d10d911fe41e847e8eef20f43c64199907a06623b7c83d16151cde41e87c08e3320f44394299907a0a6227fc83d09fd)) (q (ReplayFast.packedGroup 6 0x1d9c2d687210e462cf42a28a3e8067238426888d7098a236423784d911a212c4019810311ba25b428a8aa8820700cc52888e08067238438384d111ae131446c846f09b2234426b84b10066232c6618549035a235446e81030dfe23d41eb84a50aee28f40ad410391ae11bc4e88703119100ce26888d7098a236423784d911a212c40198bd511b900ce470870709a2235c26288d908de136446884d70962043c081834d110615240d6803311ea0734254898b02b5073626884d7048e2272019c1ad0a921bb434c874b161a15741a985130b4a115459e8727050200cc33288208207238426288d909a2235c26c88d1096209343a78103049a0bbc47087070e8a2c341a988c90e062ef40e641038cce1c1c376846f15ca1454081474f91c2199c26b84c511b2134446b84d911a2186419587070dda11bc258810f10662274572851510261bfc1eb84a50aba15dc3a78353103611bc47a898b0fae1e7c1a0481b95ce0ed424c48138d322612406cba3016e04e23f3c0f9140a1e642dc82170fce28ca403c5b9042e29e22fdcc2d049916065b6824c84b7297c114825a8a1f1c941b1875a8a0b199c55541bd837a079a21dc43b0d7512ce4698cde885b14943f58cd71895102e2598484880b210c49a42c983661da41c342838e7e2f4c40e420d82fa074e47e88e282ef2ee40be800f060e28741ae8c850e3e2b5c47c8211059226840e9817705061014205867d16de170428a855b085a283c2fd8bcf10fe160449c41d3801e0d74183871f0422268410988f902fa321456b8bb903a6258c216820d0392238a216c35d060e1c7c1088a1d05921c0c5778aff0a1e05120bbcb9b05de07ec5df842d133e0c1c1ae8211059231b4282838302ee00640a244a3872222fc1d9446b879e2f9c251846b01ea18f23d2c4db13010a3e2b0884485170a3c1458a008f23145c242478f90e6227a3c5c48508d2119c3c345e5857e31c20d5c6fd0df623ca0cfc19f035502fe09380bf0251131e17f86e50db611bc2398471186a17942f583bf07720f1420483d90c6e08b42638b008eaf0c14204474785c6280a384c6e10e361c741da849683df07bc12946a98d32215a34fc6710d7119565d788d68ca70b844d642c985920d741838cc68103125c04084988c871c0c16a4635889e1afa13fcb770f0d020623784f280671c9c2a481ad02b60584040813d006602a4428827e85031c9c18682808c1308dc2e3cc81063116b6270857b15ba234c4ef45ab8dc61cfa2c0c193108514360368c76888306942208384830714340c185808b432c2c2d385ad0afa1d1a00ec7690039040e081894a8b3b16b43ab85a48b0f11bc26d84928b0b139c4ca45738c1e026a1d7c3af004e008c08e44c78caa181a261c6b905661cda209c18f082512860aa8153022d116661a83168877175c2ba85b10d3d093612688b288371c24385808681731aec05c86b8880718ac3c543dd807233b21e5cc2b071f010c559437d89da01b40964377836613b44ec8387071a0da41b38ab7018e16ac5ec85ac85870b0c1c2417982f202a2164c8f9060e0e043c882c917c10c9e3898353161a0486114863102410c7620d841507d10ba631c8b54817302e439b42d586123032142c76919b5095e5d2831484ab190c24c42538b862af2128c0ab156d093e3838b80849b2ebc458424b89860f3c63e84a117ce0ccc07a8572847308e435d42498a7e28420fec465096615940e141ed869229420f5c4e91a09073e585838a839b0e0c1c28b051615072e1838b65024726844444035806a2ea2090c367156e2ad4550411f8d0619f400c406b87b2181a030c31f0646299c380404985d230ea007c123001e0944035811f04ad003e00781010495003e00781210f1e03ec091804903fe08044104049824231fc52e812d034e062421d81230f1e03ec0078ba100c2072c264804907ba07ac17a8ab504ba18d41fa844308c2100c2028401028a07e40e686530eca16542938525112d07361b286a905aa0a141838ce4801f072c090804907ba07ac17a8ab500c211f4091800f039a073c0f781ed087631fc1b2837705aa1aa420283cb08c20fd20f6c12303de07ac17a8ab50f4a09720e5c121036604b2090c1211036072a090c12303da07bc09081eb05ea2ad412e80490c6a13b41c1835306d20d7412a8a0911c5072e02481230396208411b8a71188a204a0e5c0490246075c0e541eb824608941248c2b049e092a0e5c1fd040207e446e8a59116101860f581cb049a018440d882880c307ac12689b31856048c0248031049610ec07e8101156a02a412e8061063a28942d0858709dd09360e5812300923314126825303fa092c07780fd156a097410988d9098e23420e5c1230396277455a82f586ce3362129c25309d2093440d8049198a048c204881f064e0bd412485ef14ba0df44e085c6864f093412e821310360124662881f0ffa131c077824a84a7093440d8049198a26cc615878f13da03bc55a89dd04ba1ff440f8213098d09360248cc507ba206c4d98c2b09d6281c4f689bf156a27720f5c04902461824129838f193218cc1ee8587100e13ac4ce824d07ea110c3c780ef0b0a222c2ce81eb103e0c9c40641eb8246075c02481eb111e0d4c1ae8899116a19ac46386ef0d32116245ac96716b2242a44cca0113ea259a447c1af0705) (ReplayFast.packedGroup 6 0x17ee087803309a2135c25885990bf611bc37d817b07b616b42598721076a12522fdc60f098a135c258810f0bf6241c0b688db12b2199c50085b10bae075c1d08a8e91b712c4491896d0b3a236c49345fb821e248c26b8767098a1344258836306022eec4568835183219bc12386db178e25622d6c7670b5915de1de85fa87fb15dc1fe49ef89a227ba132c0e711ad098e13182650f0d05e61908323045e05e2503c3a707560eb42dd4a038dc61cea4f6c54709d210324eec53b0a96304a176c2ed0705272e38389ca93b3078462649d7982223424e9c6e7005a2b024e8ca21069a227462c889e939719bc58349c786922c0a286c2ff0a1a0cb205fc0fb017d271623784dd17a9236e1dc85850cb1216e17f870310b6236a0d3c1a70c1927062f28173017126fe6848492936719b45a449ad832e02c408e46b580721ad24d4c3b917be11cc3ba425b801e096a129cbcb0c5e08a42df87011756285412949a18a921832138c22b04e22c0232bc9950ed106b60d6860c848309040588452811f19ac0f08c93011e03544b08657043d267e1a589c8906b1d9c1808cd306c620d4110857d1616225a0b8c1710235222e1dc84eb1396222a286c0a10a1926762ec85d703ca077451a49958896134c1f4498d8dda2e3a47ac46f11e907ee17781fa911b0d8c392876716161d744468acc8907120c18c81d7167d22960b58a5a911b15f444c488383661f4a0ccc9bb09aa066238ac71511491f9e1be80a88ed70d3c3e782fa8e331d14582460d8ed6220a11dc58118560d941758384843318343778699127616dc1478219008e27d4172823b0cba19a438c8bff0c791f063e98307162119660f9888c8b93252c37388b28b3b0c1445940f381e6037c08b425d9a12125a05bc5250e0e159457189e30b2202dc5d1834d0f81067e2a4819f0b3908d611a825c84f3172413c86588f1318841d384cd0f11121e0b387e681c711a40718486931710f4189478d82ca16f42f545db96f2177c52b85db0cd21e342da878a9307199c4a9498190a2242c24b496d84062b3a485c75112160c5a12ac2550925242e1018d0889731c6c485424d897215ac0e14015802a093222fc45f0499223e447824c90bf217c12641fb83f609324b3cc8704990126024824c92c72efc126428385060932144c289170d21b6436824c92bb3194126495794c609324a8cb1d0499252e617824c917b22f4126493998c6093249ac9c7049902f605e824c814f0a24053493397060932497cc83049906060c0824c924b2fac126450b8512142a00bc289002d179e2f3824c92172f4c12648fd949e093247cc92504990d9e1b3824c91c7319c12648d595a20932463c9d30499230e639824c840b081412646a38d460932460ca65049922d6520824c904f209c12647bb8f760932459ca69049917de2fb824c9163260c126489994fe0932409c92f04992046598824c901b2bac12647d3938a09323cec28915491aae573824c8d1f1aac1264085810a0932041c08304990a6e14d824c84e309c4126429d853a0932175c2eb049909ee13d824c84f309e4126468d85121a3a14fc29f04991a06340824c8cff19fc126468985121a32044c089049909de13b824c85df0bbc126420f8512083a105c28904150236144808c85ef0a2417b4287850e0932153c2a70499022e045824c8d0f1a1c12646858d120932152c2a504990aae155824c8b7b1a1412641f983f209320f8c1f10499080e101824c840f081c12641f783ee0932179c2f30499160e24386cf16c10b7e37d8cfa851b014c16f424586ba2f6a0eac059080609140ea828d0e610ff627185a685a70b4c2c143678b922bda139c81304990886139824c829719d450040158e060c24521822115220d9c0378014826f119c2b0871107fa1bb43a5869d0fa630c44068b770f22204405b859100ae1f6c3ce80270296033c3b985bd026d20462698a828cf70fac408867a8d2f1c3c34b40338066219222fcb8308be20fe4c7883e912f093453f8388911f223c60588d6911f13b41dc85850bd632b44458c86911b2b7c126488b951e30d424a48738cb61a14439487f833231a23ffc2690ffd21ce5fd824c90bf2f4c658481985c2206242bcd0906161baa422cab707091bfe09086fe8c6b0b8c31a481d8cb619bc0b285ea82fb05f443f481b841218b451c4779975e21923a8c45f04991ad65cd824c84a711bc2398d0907b222341294613983e2f0c60045f3869a289a21cc5470e810ace35f82b30d71097e377843883f718cc0fd825e8b6f184c34c844b08a2112414784ff18361d443a582190d921b2c38787790be60ccc20b86b489ff184c34c844b08a211242b2856909fe16dc526856d196507ce0f9824c856b2f545f886e908e611c421582b48737006c0088019073512ce3b387230af212ca409c039133d1ebe0fd824c846b277411a4761845e02a2200c401080e15623a7c4330d710bc62db82f08dff287c44d46cd931a1c041148a1f0ec119963128aaa882f159c62043d38aca071414787510d9a1b2c1e9849c82d319a432e86270dda112c02c83e90baa2d0c359841705ca22dc3a881690f5d146626d854713c9144e28c80ad19ad07362948b168207217c4028bb08067135c26288d909a2235c26c88d10066151c549403389b2234426888d7098a236426b803311c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1643124083810610ac2108cd50555115e1038687127103260318457019123d6047872691ab0cb417f88e0918b231418c48bd86d21c941c5483f811205823dbc8e1001e22bc4e689650f6e269c41f489584420cfa449c275157a17045f74123860e08940918bbc911b268426d81ad191e0582426c80307e520f642688f88823104430d483b81de23d241cc7410e360a1a41ac4dd13ca2cdc20f481f9342116a401c3c902c1061627684e1100621f2084c0190736131437b84a5095e138c3aa818506d204223acc4c50dee1d6240dc4c50dee1e921fcc64107f1200e401895a903300441cd801b00320e7c303480f8f36133443748078df21d6a1b5c36d06d602a23fdc5bf12f11d9632083690eb9061e26e81868a571f5413281930239107e47a8765128501ee33b852b00f60e9420f47e7828608423cec5570e8510560f086210dda134414688b90cd62ce41708c930ca628dc4b0841508a60d6c3fd8b9d10f21dca3c8c6ed172e188433582e1171e04dc363476f810a0582010c02700421892230c1ab13490fe61b8875a87e7268424c434586e22d4c251406f87f20fcc0378460830309dc0c081430689128e26c837103a5013e251863d009e009c5a2443f91f234220c3c8f51286061c426843e8ecf1a442ae8758895712ac3b2c187087d1d8e04480368ebf1a443aa4745827e2352306c60d0dd5102e232840a8c1b30fc1a042d380ce04b2125c75905a61d720dbc3cf1922092a0a4c149036d156e0a4855a828b05240a2415982b218322a7c54f0c1915362a6860c8a7b14f4306419d833a1832042c0850c190226044860c835306a430645558aaa1832045c08b0c19154e2a9860c8aaf155c30641438286183209ec13d0c1904ee09d860c82af055c306413f827e18321bcc74506f110fe3a2843e8d5f1d1435746ad8e8a1ab20e9c76303a51d663ac81d28ebb1d740e9475b8eb6074a3aac75f03a515f62be81d28e4b1d9c0e946a18d42074a1b9c37303a50dd61ba81d286db0db40e9436b86d6074a2bfc57f03a51a9e35381d286c70d8c0e9436986d2074a391c75503a50dc61b881d28e431d940e946f98df2074a37ec72303a51bee39081d28def1bec0e946418dfa074a26cc72503a506660cc864088d730842354261868e09820d1c1a30fcd0936388824c82072e14081416989b205a2125c6f704951bd6367876e816f1bd405b478b84621e2a057cb67015d085618482148b6f1bcc2db44ff8de613fa05fc00d017d0e5e1cb880e8e53189c5fd45f18de617c2061c0c317a1067e01c819e82f31c040bc46258c4a265230dc3911219141630d85048ca7187432947278c3a206233cc6f3100d17ee233879083970d740e544598dd211622fac4bd1879171636e89968b731c1c3a645ad89b2292a265c4cb14f909c60f9827083030c340c045a38b7e206a2d0c65b117902f64dc80bc8b3f170467c44cf899e2c8a2a4c71b0a910a5e2e082968a1f14ec28745998402316a2bdc70315fd15e617f889a80a3136402845498cfa22522a1c9a31351150668484948a7315e40e945178aa22572161c2ff19460b0c191450f8ed220e2286c5b90be90fde4fc83f6882b104420a85de88eb11d412b44c58af6074a198c5251562253c4d9883d004e0cc225fc6e3151504de28b8136896714bc33c872e89231a54629445b89261e7c485440d95f218321f0c0ab153a1a5c54d41b189da06c20b0c1610c1906c603681b10259056e0ad860c83eb170c0fa89c2876b159425f81c2852f19fc4a54261852e0a4c03d826085bf13ac28642cd8a86183213ec4710e3a25e212bc3070e5106ae2a0860c833f224c341867d13d9031602f812d065a00bc546405180a2074c26b879b04fa152430681ab0a72301c28a819f126e043c49180c5033e24dc3cd810f04ae00ca13ec10f12461e6c25889e4835712c43cd810f124611bc26b85450925067e3cd810f1246135c28c417b8a8a286a0a3c22f0c0503162e28aa9133e03143938900818b0d2c0198901060232aa028c4d909ae12c43b381470af601443cd817b07b6067c06285390a8a301a062c767018a169c4ef8b0b0d4e1d7a0cfc7210d420b7a028c4d7028e15ec37d876709a212c42d684b30dc21c842528051073615142cc40518b4611542068050828f043c019810f124627bc26b8767098a12c40cf836b028e16842a3895a833f13144f784d70ece06ac29c85450a8e304c0cf895a835727bc25889a504fa043c49189ef03560ed213ec4c519ba256c25884d70ece043c49185a113de12443708257142506ae2628cdd12b6135c3b389ef033f095c56d4147898a051c483870d021e248c4f784d70962277c1b5845b033e18341a58257144224ac4ac414789ae1d9c26284b1021e0d8c3928add13de248c166814703560a0413e85a10a720f82166c7670e4a0d8c56e86e9061a0c3c41d881e8357051c0d587670a1e0b343ce888c87c3151400d4257898a136426884d70962043c5d7825703a61d9c2fd87050e1a0f841b183011776306456e88350db6248c456824717aa25621f0c9070b5a240212bc9270e0e131426c84d709622c341a98257113e23cc4758a1108de0c142498317183a14540eb8c4d11ed095e1f0898f0b3e124c37482568b3f14542cf87ad1161284647988eb105a11bc41d4927821e00cc46dc3030625) (q (ReplayFast.packedGroup 6 0x2264565420f82fa219a0a5c72100ba047611d88c881cb08dc018405d91ba017430e814b11e9023e1c181d3014e060c0ca815a8063069c1898ad706320c0c107802d006204940b081590a0e28f202ec05d11ba023c07288af0cea06e466640e5811e04740a5805d0182310c07288fa823b052c02e801f01cb0da42bc408f80ba1c84524868880bb23740a5805d01ca023c47040e58e42292433587290d22215c464405d900e030446e805d1362238202ec89d100e2334419814b0df2030446e87211492073c3358881006621940c989730e8e130c4688631023a017407788c906d22f3202ec1170236039406f805d133a1dfc2da8770823b064c29380e709962da40cd811d088627e45f648818d362272403c14b11ba201c4708881011f188433a808e9103201c470889d02da22044654389922e16341d7410d86c6136437c89a5021a1a4462982d7071222fe0ce890c811f023c394489789b226923abc8ab001e23c21c3c369070d124e1b5819d070d052e46e849302950e161c2889707191a26570873d0d121c841618757113d225e0d4836a8eaf26ac1898cff0ead052e06088dd100e23840a589b1194e0784465889d11032324406c36309b21904406427f8a4e039c071827e900f083446444938cd6124a1c3c721070d1a6e00788c88927279418c414d829a0ce2160ca1910a2330424b42af89e6124a133c5150b2901562648619074e112c2fd862507c601541ea89bb0fca1fbc159421b8bca1a6c10d8267055e0b020b3c1670ace1d4a3b3c3ab0335130e22588b70ece1ae201bc66719ae186426b8953122e198c014861b082211240cb818f09861afa01ac08903f200d401b475981123152325c68513bd0dc639e88810e7d050e1b881428b2f01645b584028823335c2ca86630822254a1d7c4d719ae245c2ef85d90a5216cc45f83ae8287050c1a044418dca11bc03541a58bbe245c1d0851510a103060d284410181160e392876511f222f2220c7250fc20dac220436d86422e9c18f410d8d4e201a060c1a514921c9446e8cdb08820da41b6836b143e06d439e873f0f460e3432d85150a9e0bcc3258759039e03043ea8af101ce282c2c140c18182263c086812488832924392838708821d542cb873e8e4f1c9439388f91449192e39e8ae10c951d7e392857d0b2e225a325c64b0d11160e2c188ac839f186446e41a58e4a073c0d2875f11f5225637b88f68ebf1d7c0e78725112a325c46e86190ebe073c392838b05ae2ad42be87550d22314a3afc36b039e1c943f0475b82da232a220c441070d1c9e39284d90eba1b744cb41cf839e1c9439382c311c11c9e47d81cf8e4a073c4ab889e839f23740e781e10cea1c9450086f903721c9c348875f0eb6136446589ef858623923afc67503720d8c1b488e4839f073c46e89ef0ebd255e161889c8ebf199c30c87250ebe28944ab8ce3114127be1b4889e92af1c944ab41cf91ba1884392866713de0da4161875f144a338c46584d90d1e073a3afc7250ebd27be46e866713de28ac464881f11ca1cb46304a2b91ba1884392875f144927be46e836311ca1cb463089ee944f039c543423381fa0bd41198309064528960d68388943f0da44644a1d8372232a50dc6f90df61a843ad45a58e4a06cc2d24a13800a232a3afc2d711321aec2be875e9423136463a49b98e4a06cc1b48386903f1c941b18301103e2c2c1c489b9132d27be0d687250b4927b634881d286eb0dd41b980a893cb075c500468b8a6632e2152c68b0549277e34088a892fb1a441fc47a986e21a8a385c53301ce134454343a994920ea230fc70b0e690ea61d48cda83cf25f40b04025874e187c5d985df0bae15d401285b507d61ea40f343f989b20fe24dac4d903011dae26c8181027e2082385c9530e5e198c1d5870b0e1a1daa426c00f06ba22c40918b0a834b002c085c3690e4a003c32081a5161608944da8321097e0c2c3b284c5021520361838bbd027a06a453945598c821c940d6836907162ad42be875d0eaa1b8c37d85ef113510060d6872506c60e1a13bc3710d55020e042816102b2050c09f8559101a020c13b84008b4b0e341c3836d11310fbe4d084e907e62134096812702b60fbc06b8a750b4921364d084e9109927363ae8389137315f444c48dd961223724d9c555152521fe04281a90aae0582326c353156e02ac43f8436861b19343258af283030c340c049a98a9e31ba4d2c3630eb514e629c87648abf153c39f43c38b020f0c44a419989ae10842258a7b0746163c0cb855f0331018617f80fd00c226f24cbc4d90eaa0cfc3ae82270df1207e18083729007207c4d0898109ce200a4cac55312f3022c0b040af815e2e7408b49658c1e1a646294121824215e209ecce5027a02a24aec36b070525665f4811a85870da432082c292732114493c34b153121162c0819d03522264422490d835202a244ac385070e0bac58547e1836a1f821bac4d906ea241a1b9c4d906e62252485c51502c1241e09e8340911f11c459e454191ae0ee44d18585111e07cc4b3894b0a811586361858f07aa158468041e9897a07a242bc3690c821d6a247c48f078a0af461146618b8207cc4a588570f7504c6098898d0f9a1b1c09c86710cc20cca222c6e716b60c1459a407b888a01ea47cc57d156923de262875c88570c3c18688208843) (ReplayFast.packedGroup 6 0xdc0e785f280bf12c401b807b11ba00d4624803303da232c4648701185233cc31f830711b208b411780fb065a12f44108b0b00bd01ee03d8b1900f600d401b870711ba052c510416b8e0e2c341a9838305ae259203dc89d006a00dc38388dd144200dc1a488cb00f63214464414b869233fc4c5414591ba00d45288036819f1c1c58387a280f700d401b870711ba28841458964806f237401b807b03c22ce40cd405b806a073c02d88dc806f00d40e788dd0cd6051406781e105c200dc3ea8247047e202401fc03f082900de46e80cf189208dc0a28037029624dc47d81b111a9052e01a8baf0191033e01b8b19028a00dc0a5893711f6048406788dd0b6200d434c81cf0cd628040ee893b0bae1aec35c8bc5043a0eac17187f2829700dc0a28bb918bd04ae3b487e1135606cc4c78cff135e04ac3fe4145806e00d446e807b189205140a58859125224dc4ad816b106a1e8a0a5cbaf028a237401a8c4911d620dc47388f302d6061c478407b806e025c58c405b8d3a2f1201bc8dd0296238401b805b113a078459c824680b7052c4708171006f233441983df006a073c37688dd0cd6134c22589490e8e194c15986bf0d72227416b86910d2a00dc46b88c9001e08a43808c850882232c5cb805b00f60e942aa83e3055e126c4dd405b949a315c4888592806f00d40e7844b11ba19ac35c86950ca61d1c26982a9026e00dc1d38bb303ba0794043878707d21e04070805a833718a4123414b91ba052c470819b048e20cc46688c911ba1da44688035082a0ddc43240cf806a23740e7866b0d3216c450086bb019e1ae20cdc89d11c2052c0b8cbb91191029e053838a829700d446e814b189220cc46688e111a205ac46b8145030e23620a2c8dd006a31240f081cf0dda19ac2b284bd146e33f434e89e3028a2fca0b5c2e111ba078401a81cf0cd6132409b80370f22258406a85df07fe1ca43a38653075a1efc34e882f149a09bc66482948297234401a81cf0dda23743358833119a227447088c902ee003c465886500661c4c5cb8b8f0e8e015c3d9814b03ba079410e893b095210d446c82991811052e01a800f10ca073c46e866b1402176431884a90e0216bc36783b511b105163a386cf093a105c21a40c995ae0322067c5d703ca0b8c65b40c98ed206cc164838d014e0b141bc40c195e60c3467a82d10d59025e67f80d280bb048c45f40378a4619dc3b3403591ba03040a58097019e135c31080350a5a064c0644035812e030406788dd0c42052c02e80350cce00dc44286210cce335c320836919460cbc18c82130a52075c5fe8caf16f2100c30d40378a4a00da068c5530782260204bc14b0182034402e803511ba14b404b81439266262a069c6a5062503460a5805d006a237406786210cce0a8418c81a703ae28dc0f38085053a2572067c05d0b8e00d201bc8090c3d00d646e814b018205140878033006a14b40c980370c420326256870b0cce210c20840378296030401a8145021e00cc419805d006e237204bc34b14d900de0c9852d1086289c01b40358182052c0a2810f0066233441988dd00ba18643338035046e10b466b88d7119219041b488df012e0f7c210844b0a0a13541d2863905661ae406787ed0192145433140cf88961864333818f01a606942cb40c98d220f3446688330fda1a4c4dd860109361b94157409791921864087803310662334333842d11ae234404b88cb09b20c1c0a1827704220dd459e876b05e602140d480c8812f199c30c8cd712c210b438681cd0e5e1454067818f075e078c04b85b30aea0e8451a82fd01e2045c06884990daa1374378409783c6025c4b083330f0e186c40a80f112fe10ea069c18f0d7e164c11e8170819f1864333870d0e5e073446f8cd712c210b40b581e3033605fc16e86470d761e1c15c82bf05fa0cec06780d28337065c2c682b302ff18f409c88710ae900d602e8145113a0bbc0878033119219041b4819b116206240ce81a90152305c11280ef06da262408d8035104105ae333861919ae0ebc1c48b79032e0acc31e415782ae0cf20a2c14b00ba030446e814510ca05ac11b8941119613644648641050505ae11b816b00eb069c28a85251216235c042808906d6056c1c1889902fe049c09284eb00e905ae3108c4d03ae078c0ed866719ae233441986630e5e29b44c1870d0742232c1a789b50f921f2c3b9835501960e94410875911a105160b5886502961cac02e889d05de090c4658363116230ac0d08373044210ac187833d03f20a940a2424382962504060416b80ba03040b58865034e227446b88b1197a0dac4ca845d010a090a0b5c8dd029601740608525039e199c466861e829701740a5816b08bd0e1630488ae83370da4521417d859a2d7a0b5c05d039e030446e816b14921c8402e873f09720b0c4f3416b870a1c84524873f0e7a2b8416185150cb616842ad84c909ee066c07183ad075605ac2ec883708fd052e0a5817d11c10a0e12287c08477022c2184217842e1434359823e806b012c01a417d80ba03043908a4909721cfc1418517102e14540088019003634241cc817d10be12542588b710aba1d944f3417d80ba1c8425c8a490e7e08ec4f3414b91c2235c249814b01822b5452487210a4e23240be87650aba2dc2249c8e100ba0e16390838505e6124c44c43038b22))) (q (q (ReplayFast.packedGroup 6 0x18e446882150f12032c0b08089104103c60d684ed05a60df45e4832c81d70bfc0b080850659035e03c8884817b008c0a78023006a23743de826b06a902be03c81ad004601ec3b4854f1a161a1407887b480f7008c22f88e080631da44d440298e3e1a3a012c07b006a00c401488dd0cce2b9428e852f113a237401886670c32202401a8079035a008c01488b1109a232c193802511a100c603c8023015e22bc3b48030815f00a403d8bb911c101ee4648029817a2374333802300f206b401a8ae50a2a00a43048319114a229c0ad880b09da33c2014c035017a1c1c46e8a21004601e430c866715ca14742978029069e035c17f88a5090602bc430882310de01ec09040af806a237430c86ed171e199c404870700f2008c2688b67172a02bc03d80b901de1c0462782510645035e03c801e805323744048023006a1f243e587ab06aa16cc5bc85750d2a192401481bc817b008c03c80bd0a9e05fa05ec023070901e602d807911ae01e402d87a280f3035c0c080eb0faa039c268815500f22a145058023017a03563b4850f078612e443683e516bd02f6011803511ba06144ad88fb167604d446240798a2a02f432d8d0b00f102f6298851f006a06041ef80eb0faa039c26888dd017a18845c2819116ce22e40a040798a2a00d407587d501ce134446e80bd0c42016c5c288b90046055432e88fb05fe0f0c0c580d500f20e0c2fb81cb05ae256c109823f0baa266206ac5310a3e1344073819116ce2c2c0da82ad02f218f433c80d483170d741bf8078830303ac3ea80e711ba008c0c0819b0315060649b81810ed2143c2a584b9180d066e07587d501ce134446e80bd0c422e145b388b90046145428f81810c4612240ed86d6830324dc28788bb1a1502f606b80bc82e300d459688dc817b03ac3ea80e70046055446e8181031602f40b887690a1e05fc25c854b14162774454839b09c2209c5dc85c48317134452a40bd926e229c3b4850f117602f20c0c02302aa14540b8817f8ed2143c68585ab104e192a0b8c023070a055205ec1f705de249405e838c82ab035c011814b91c21da41e188c88283258406a882f0d721aec22982dd0ffd04765dc889c81d7035c01180eb08be24cc0d987690ea21604089c98f105903c63b48d0b0b560e3414f831081d7035c01188e10ed20472072c0eb0281035e01a8ccf11b9035607384d10dda062c42e88790d2e1e1a031c191172a18f202dc02300c6016c0d989a109d2044c1f74063806a237401180d50cce2e7c03188dd0046016c06a8667006a13a422d88cb069627fa031c8dd004603543338035173e008c02d888309d2018c46440d581aa117c18987690a8e16aa031c02308b5016e072806311ba008c333805b09ce03c44d081ad02962324089815302aa056c58a80d714ea250a0aac1ad1342139c57e815b02c21e7c24c8089010a066c1cc415391ba188401a8699140208e449d40f187be237433380350e0e11f401189ff15ca0d2c28a85350a42054c078886482a725b43a889be81e32374310880912c205540a980350dda20cc0198985094212b40c8869d0d2a1e1c078817e80b703940318237004618e40b889a1035a052c02d8181111a056c0b083d9162a0f24044808517262144410819b956e04ee194813b0ec106060b8814b119105c6072806302e2237433380350e0e27fc572834b02a605543bc88dd0c4200d437682370046014408b85ad0d8203bc480898506ba072c34c822f102505c646e8667006a018c4ff8ae502a6055443385ad11d5039601180d5175e03920a5c023035a200a072c02311f61da407240fb81f607aa089c7d70302044a031c063006a008c0a588af11ba1c1c4e881ad100622720a5c7690a8e205c3258742828b1824464411382c212640ad8089027e0e62031c0630046182406a40e58a8e205c436874281ab23843b48547102e2c9c3a1406380c6033e0118608818f0884602836f162a0cf203dc8dd006a1bb430c86670e0e008c2d8869916fe27045bd406391ba00d43338ae50a2a1c1c510802300c6008c1a581ad119222c43b78ab680c7232c42688c880bf0d4c458405b91a22374333803515ca1454305858711b100fe55c84ab094900de5908a90806312e41b8871d0c961e74454402391ba01ec01f847d048e00fc23e80350dda237403d803100b600dc4ec81e1039e106465780d50cd625844048c4905c218a4289861b0666008c3d88112807f237403d81e1006e00d40e7866b00be033c031803f10ea0aa4063403f91ba19ac0e7803500f6202417081e1048e00fc11f40c780c600d446e866b039e00dc02f80cf00f6016c54489d903c210644b0880918920b8443a851d0a221ec43fc821f0481018e46e803700be01ec5ee834d01c9017e03d8037039e00d446e8a8913b2078420c866b10122f741a48c490e0e20cc46588d716520aa420a851d10ca144446487f9060e332c196403180f62374031847d048e018c46e803500f6312431484d7006225bc41a886e806301ec02f8037046e310c018406380be01ec01b803511ba19ac0678171018e21d457884cd0296018a063c4d1048d018e01a88dd0cd600dc02f80cf035a05c40a28349096201ec624886f10d20f5c1808867026a33cc1ae822d045e0e0c4188a6100c6031c18c8ba107e905c60a5805f01ca01ea0a5c8dd00f6) (ReplayFast.packedGroup 6 0x159414c846d093d024e01283d511b213544d988d0811700ec0658baf008e073c020802910661cac46e865d0cd200d4376802509ae26345cb87130046014c3dc87c706660a3c05686b309f613f44fe80930ee209b41a882fd067100ee06580470046044a014c0350dda23740208025008e008c0e7872b001200a4389898d172e00ec2d8869904be2dec2fc828f017219a432e856d149a14dc0cb8a7a807700d43768041004a135c0238023039e00a45cb898d0e26032c087803b093615945ae81c518420d4c348808b015202ac32584f70d8e17d439b40ab8e020bbc11480bc8153032c38080470aaa1d0436f86e311361c24174408b808e00d40148713004a1bb446e804109ae155401d81c50d2a1a445ae83530aca308424d80cb0e022e5c4c6872b0012196c33486b10e820dec2c986df0dc614dc0cb889b153e32d4174403b806a1bb401280470046073c0148b97131a0cac045865b007620ac32588ad017213dc4d986950d8e229c39b80b1007900ee023802300520cac04586810d0a196c0658701006a1bb4020802509ae073c5cb898d045202a44dd80ab0076213c4d98a31108102ae0128023006a02e439b86910d8e13dc40c40a98156065c0588ab712b1022e02385550196008c3a086e30e36022c177889b06ca02a455b408b808e008c2aa87410e3a1c6c37180cb115222b40458a3f0c72035c17982eb14c1035e3a0871b0dbe1c044a88147107101e601280350dda0d4c55b841d00f100a602380230052032e00488f1006a010406b86ed11ba00940758837172e18840728961008e1554011898d02a6237c09c88c90fea26045fe875107421dc421080cb11d60eec42340eb91ca008c023855501ca237406b86210e3e294c28b868105820e842ef81d714462322072c0470aaa010406b865b0e8220dc46e8035004a05a42aa870911d5035e01180e4817b0e0c0ce836c815302141434095906600d401284d70aba15942c580a9012a1f8c02c85ad17321dc2054c035004a15742b2858907aa1b0c04ac8d912862342048c1ab109101761ae805d1161016e00488dd08fe28d42eb4055833a06a444c8361015208840ab82a68083002444280470faa2ebc02088d6808f221401180ea8083155401181a702c220fc02083c91432125c370843e808315542758709107a095201ec0250896134c46e83e70c4a0f541d28d008013008c02d80d70012228c46188cc8013035c02d8047006a1bb446e80250992002401e8041012a20ac5568bb5127a12a402a88408013011c01a86ed11ba00942648619026e0024293819301ce29bc4cd87cd150a25cc36983ad18620484417874d0eee0aec15882b716ea1aec13f85d511d9002606b8baf006a1bb446e802509921864011805b01ae04640148b970e2604dc023800918d602f40908451032e26b42c981170fde17442b287970121048601a86ed11ba00942648619172e2e3c09b805b00461cdc5ba863c817b237401a86ed004a132430c8c6b172e2e3c3898137008e2de42888a57081e10cc3ca8197135a164c08b85cf0aca024604880f88013016c44e80350dda2374012802301ae04640148b970e26011c07480e1017a00240dd80931276119402a88d90952234205ec04701c203a401a8713004a132446e8619026e1bb405e402980522b5c64e41198046035c075c025006a1c6442240e5828a227a06bc78f00b703ac06b805b175e20ca06bc0eb119a24b42e5405b81d600d446e80250992186402388b9004604dc072805b01ae044e5d7802991960c1c1ae80290e3e1aac3f3813d10fe2cf202dc05b004a008c01a8719126a243a075c83711ce00d446e80250992186402388b9026e221406bc52701c6064c0738b6916e2035c08b85691805039601a86ed11ba00942648619008e086409b88b9171e2e5c029851101ae076c36b846901c20bf446f871518d6103a029c7b10272014c1728946808f008c030804701ca218c43040e5808e0184011800f00f7316444e40478faa018402380350dda237401284c9004601ec47e80cf01ca010401d8aad10662c3c42d884081cb00d437688dd004a132430c8b97171e039429387cd0462038c09b80d70271033e01180ce81af326c288407b80b601ea030c023119224cc3a88112808f22140118047001e218a023c8850ef222145d78833119a00d437688dd004a132430c8023110a211438c81a70fa6033c5cb8b8f0e26016c09b864d07060b5c179889905d62dd436382f500c210cc32d86690426011c17d893b0f9e1c04116832d06a2004c17c86e310421d04044851502b2163c09787490669033e0a188ca817b2de45628a070bb501e6055843680b7009401a870716522372018c8d91852232a012c031019e01e402d8025035a008c01a80bd12aa235c6508ae502a6145407588f0806301e402d8025035a00d40118119006225546508ae50a2a035c46b81f114450466067807900b600940d68035023225540018515100104660d6854f0005035e0b0815b011204fc41440cf80b6009446b805b004a033c45540bd80f2016c01280230ed2153c40840af84060c5a012c0af006a1c1c46e80250c4219cc03c81ad00b6199c5108ae51012258428a851d017a046446e80250c4200d4057866715ca1454404815304461c1c3398079035a008c11b86ed01ae1c04075883301e2)) (q (ReplayFast.packedGroup 6 0x1b3400441e192ce002208fc11f0011077660f800883b70b5400441cf88b200220e5c1ef001106f64b1800883770f7400441b593ee00220d2cbc3001106762638008807300e4004419b8b0a00220cbcabd0011063613a80088317257c00441878b3e00220c2ccf70011060e3178008830316fc004417f93aa00220bdcaa7001105e6316800882e3285c004416997e200220adca2d0011055e32c800882ab2b0c00441538b3200220a8c8e30011053e3c18008829330740044145988e00220a1c891001105065078008827722d4004413596260022090c9f3001104664e1800880d301a400440b381660022089cb6f0011041e01186d081f7008c21140f796c60022079c919001103ae535800881cb285400440d78cfe0022069c67d001103462f48008819f080400440cb84120022063c3bd0011031601183b0817f008c1d940bd8d0e002205cc683001102c61e28008815b178c00440ab8bd60022054c5ed0011024e2e1800881131704004408583fe002203cc3b7001101d61dc800880b718cc0044029937a1784004402591c2022c014802500b60da44dc80090cde024444e82e10e0219944688a1709d6310c00b8ca5034e0314410405b80b613a40d980fb018a20841168cf30eb5016e0048091113a275c1dc89f709d62fd46684025807e236404888e10e021f04465802506d201e446884c100b613a40d988bd00d72d2c44c405b913a112c4a081a700ea26541c1858f00f60b5c2ae89ed10490096004803f0f82232c47087010b7e016c27481b3004a03ec06283d9104207cc184822d04e20d9c356860680b71c3438c893880530024048889d0e0216fc313802900b60b840b68c5311961a4418384d907f2128c65587250306084202dc00900520da4048889d0e0216fc01d88cb00b61c9450d8063167a0efc45a8009015216fc0428ce30cb6252c12e40638e4a1bf429c405b8012219438085bf1282016c468842107420204030c0090356154c4b38b3d00f619842f5405b80120ee44fb896708e206ac24b403b80120c1c26c80950f5200ec375402980122194048889d0c4e1c042df870700c20b840b687ad18a6232c28a8691060e016c46881d51822084c014806a80c31bb4432809100662274313883300c2009446880590126232c0548085171e267c67182cb0a6a197c031833302a2014c5b9811a810b161c0d6815b02c22c540448085156e2424423830b027502a628a899f1341024e004802511a22194048889d0e0216fc1ae86ab01260f6406386ad0c0e084c20181d7012a259c64f409588e2095a049c00908de11d426d817b1679018601186ed0e0e21940488033113a189c419847d0a26073403088d10842112c5c8809311962e5c5c7804f0d2a197c35c409380122194048889d11a210841d087010b7e0d7435588d1012623642798bf50975024e2378475092e154c59e406180121bb431388330e0216fc4fb80610cb6259c46c88df08e2095c2b28a2911960d5c5c4409180121c0437f825a811723ec4648009007a0c4c18c82090cde06e421e407b8dfa1bec59e407980121be44fb84eb0cfe259c37e82b480c300242df89f70c5a030202dc0090b7e285c31681d7139d011e00489a702ca167445980470e1a2b6442383990a2a20743974047801222cc102859d134e23fc14b8bb701a2024201dc96708e6252c4104035988600f2018c89d11960d8c3934029801216fc26d8a7719550096004858513ee24ac4b340238b9a0026004804100c10026004802311e2002432a402380c200ec0118baf004a00d4018804711fa033c014805b0d52236202dc03511ba26441e6893c8053008c5d78031008e00a447e80cf10662374007807b0c42009401a86ed007e236425e805b031a2342018cbaf004a00d403c8031049e2362018cbaf004a00a424d8941006101e60148025006a1c1c0118baf0f82249c465405b804a00d43768b97021e00a41ef82df106623644c684bd0aca2f9401a80250aca10d402b8c0901ee127201fc00f09be0b6408080bf15fa215201ec93301a500ee004803d0caa00ec01e877900f22ebc01284d711ba00d40148193095a188428d86c112e60864380803f12c2016c45b80951085016e012802903261b04468805b01be03cc08b883b11b100fe46e8035004a00a40c984d70d8208644b986ed0cb605a4468803f0aca0f4c3588592807f009401a88d913f211bc26e841f007e245203cc025004600f43bc84d70052064c01a88dd0a361b0401d86ed18b222740bb81cf119625cc5cb898d00f222c4045893b0d32084c05c84bf0cb619743a0843304cd022e014802500461c04114889b14860c7c1858ca9020e20844608148807700f401d80478046238459789bc807b00244788867006a009446e878f008e00a40c984d70d82086401284d7006a1bb446e80290326146c3608621012601640c681690896022c01e4093804a135c01a86ed11ba00a40c9851b0d8212b400488eb12e6061c479856507a603cc2c9869508fe1e1c358861b03b61772045c6950d71011e47d803b804a00a42968170805300a401d8041975e233201dc8e7005300240148655019500a6020802509ae00d446e80cb175e00a4419821911ba032c5d78047039e00d43768041004a135c014883300762e5c0458961131a237c02982690fea1fa45fe87710126) (ReplayFast.packedGroup 6 0x227413284cf0c56016451d856315f6038c50280f913f60d0c3cc4027800e062c47087070dda002446b88650a662b9432d8afb0515001e01f818b004e03840d686ed0012235c466883311c200cc43288cb11a21c1c0f1889d0c56016400185150a7a153457280070fd6133c59e831d0c7626340ae816116861adc35982e50d861d2c3a68a9b06ae26ea0dfc30b043a02aa0b0c05903da06fc0e089fb0daa0b9423384810ac6103a0aec31d07d21e2c35b89fa81c3002464288d7101e0d74183832b0dda233441988e110ca227446887070c56016403c81d50966084c19480ef1476046c07080e9173a19bc17087ad130a18d44fd815c80f309741ae81ad0d562cf42a68978804f00fc0c581ad044601e413e817907be1bb43808009030220cc470803310ca227446587070006145429e854d0fd62b940038b3d0cb618ec14d829d169e11941268a0b158e009c2dd407984fa238412e835d060e06b4019886500f2196c3288ae5167a1454217816080f31bb4383835d04ba01e42598223113a05e41ef870103020a2c23281c30ade05ec0eb86270cde0b84146835b047d01e635581e1167a153403c84550475060e0488024807f0a5c01f82970316321413e88e100122b542928231030500fe13e88e100122b54292823104de00fc0c1c865113a234403b8182852f0a5c0c5429d82f2060446c89f915e62e4c348882106361d2a14dc0c7040e02a214bc27d11c205e4376870103021c1c58381fd0cb60a2e0bc818111b227e45798b930d221d2c2ae89031042031c056427d8012235a137c525000e232a12ec30706ba103212dc03901722f5a128c769184a31bc29d80f684931da401c855e837319bc4c788db063206e406588fe807f2b9432d803e840706b439285a703cf06b4392857d0ede22641b58a2483cb14f42a68b3c837b25dc48241b586be0bb20cfc5030ab5061e01c8741001206040bf8425029d05c62648525155e2c1a0afc03915c200e40d2873f059a2cf208ac7dd0189044e065831881ff122c08a865681630854432815f11a1013e14d825c805f00e439e8741001206040558429084a0f1c0de802f0702226407f8124807f002411482ef007e080a020c86511a2135444e403f88520aaa012c8d710ca2344506889c80130094020818b02e200fc0048769033d00fe01281710e020bfc0c3804e8013062c00480b100490026004818b02261454020803f11b212ec46841138316044c184830b04b62082089c02503161c040b88112830f00e40f341718e0200e4238853f19ce06ec185825b080d044e01c8741022602e464a40098082093c0048025008201d4275817902e206140c382490a15062e4648313060a051418c4009804a08540da818b0e0200e40208181047a00fc0fb84390a2a14fc2a88009015609bc60984bb180d062e012818104122322012c18b175e009204cc0bd01ae0262072c72509b20d8c4e64025919a0092020c04103ca03941d441e78172034c64a40e581ca01040f280b1816200e41288baf0e42227442b82e10c4e1a444128219036a23420f2c0e5004a21ac46683910726079448981e7052d067611681f306ce006a04ac3910726244c028829480830394020809482ab00e42aa8740812b00940aa80e5004a1c0405880390302067405c80d30516025417f827d1929025632d86ed106603dc170862709ee02544658b8f172e1b1a145c0d3017200e41288181113a09f4454419d81ca02c401c8251036a0a12027c03904a2067402742858faa06045d7889d11a20a641d087c503ae02aa058c181041200e4058813b061208b40f98367111e339a058c181042a080410487011a12208418581ba810302c4040418388962b94336865f0ac1039647380e482bf22740af8182847b1c841024209842a080414e823c83170a2c47d40e5804a03940aac0390509039601280e502aa062c0eb8209053e219a0c5c18102f20614464818b0289055643380e502e200940fa82090302227c475844b08420b841d08154853f227c3e288ea830707d414c88d1113a0e84170844b02ab2cac05540e581ca021446440e5919205540c1818101ca26ac4c78398841308240b288c88413085401c84390302085405583a1036a0824433889f084223aa14ec2530ea20e6214cc89d10ca1084468428b91ce0a2a14bc05111460a5631587a085171cac01242878156125442980d7181d07d6313873883cf1c040f341e5836a05c40bc81f503ca0594684804f084e193c346408b85fe310c0f8402581162ebc0124009891e0022141c48d001109fe222800884eb115c004427391260022138c5410011013e3fd80088047008c027426f8cc200220cfc19f001109b614b800884d7190c004426793a6002212fc577001109762a4800884b72edc004425780460cc20fac1f5001109562e4800884a71674004425184a60022127c5430011091e01183968487271400442419116002211ec78d001108e61388008840f081c00442298f5e0022111c6ff00110886675800883f707ec004421f9346002210ec7bb001108664398008842b16f4004416582ca0022104c8c70011081613980088407179c0044201929600220ffc0230cf507ce0f9800883f3207400441f78d6a00220f8c8b3001107be5ea800883db008c3d341eb8c2600220f3c25b001107962d1800883c7)))) (q (q (ReplayFast.packedGroup 6 0x1bb4389802b005e038c03e873b0a762cf431d809f11b2119425a8485074202ac0eb801708f606ec17c86d5048e071c0a6829080fb0b8441988cd0cb603dc10c86bf09ee1a54223826303be0a4a017cb8f1066233401c85150a62147c39d865b01ee086431a83fd0d2a20bc46c8a9b16e61d4a012c1f50072235c4668833113a234446582e1004a1c845a68856805b00640fb8515047a08540c380d50e02002446b88d10992112c25d88d9020200bc2c78afd040e157441089030bfe233a00cc00f02f2006401681b30ed206c43808181156e0e2c17b822f058e180a016c019030a006c00780390e0200240c088d7119a20cc44e88cb05c2189c012872110ae1a843b28691167a140428482191405009629384c9026e04c2006c0050316004400780090492069c00d8387004a003446b86ed03ea132401c88cd1066227446888cb05c204dc2258b8f172e1af435f86950ce22a5c31e80870a2a26dc3f284bb07a900360c58011000a00940d38387049207dc00682cd0aae07dc28a821511a22cf425d821d005e2362012c2490012235c0bc801b034e1c040c0815f11961c8438986ed03fa236414e80671565006e01c8701001206041838c2906ba1832008c18b000a1f54004803901220044132801b005a00941b4872114361d942ae807d00c6096c59e407d8f362dc4027c52711ad00960fa80090f36099446b802504a222740c888d111960b8402c8563131a32344fd87f4805b00140c580090e021f543cd8215047a03540fb8187032613d428a811701de16444c3855d080a247425386e90bfe0c9200dc011000a062c048818102f2061400c80c1009e0da43908a1b005a018c00d404f83160014008801907be00243ea8091005a235c128889d00971344376826516ce06445c288cb05c2189c3f8898d0e2e2e5407d80a303b21fdc1308c51191500b6008817900121f541328ad50a56012c46b899b0996149c09983a108860fda00cc18502f21c040048181042a03540fb817f04be067c15e81ba802300140c5802d00220924048818101620a12008c249012207dc1668557001a0044184819c801b07dc2ab82cd042a061c1028701001200341858019078e06ec0a180d901ba0c945fb81590bfa013a008c821040e00440a183a1053100b6004800504922b540c580910faa06040bc818500fa03040168721034a0774166801b80360044072402d8316001404880090e021f541248ad500fa03040168309045a056c4c940c18e020c2c00b81bb02f611e408f402d83160014048800904922b543ea807d02f2060407082e10c4e039406380ad01a2196c060802d0d7e13c41fd40e584160e6406840e18122227203ec18502f2092401c87010012060410a823d03ee05fc0bd825f0a2a0b341d081f317420af464a81bb0e8a118c23b8485129a241438983b4804f23a40f84005800a001e5d7818a800b001c0c5802711c2002446b8533000a232c65d87c0804f062c03e80270e4a1004422875b11c1009e0c5800700fa009c004870111ae2384047818b06d2069c380800907060bac1798899065a004c17a80fd16961b8c184882109de15fc09281d30bfa099a03ec6ed004e001c0d3818b001e002438088d7119a20cc470889d11a21c1c31584cd00fa2d3c04f88d901c20b84629816d0cde18d4248869d11962a6c55f863e81c3069c04f88d90e0e002446b86ed169e20cc46687c111962634070838306a60f8455b40e1908a069c38082eb05e62264196801316960c24410859b107d027e08084e3024d01f601388d111c2001c0c5800f113a1c646088844804f001c0c5807d11c205e401383690e02002446b809f011e03c2050c4e51865023e337800f113a0da40d38b07138e1ca438288cb0d2230a4047409f834e1c041c182f3065a004c1848821018e019c103876280fb05e400381a7031601f446a80a1013e0e3c4ad81a30012255438081810aca12dc0fe80ef0e26191203ec007031603c40c5800911ae1c1c38c8b0700a719bc4224007800e2382013c70103021a9c0a34007800e009c0c583690012235c432853304ca014c3928a0b11b2225426c8a1280a7002446b85330316060c43281930012099401988d714162dc408b88d90aba03bc03e89f0804f062c003802701220da4380886511a222740298c110c56002446b852500b220cc4668843031e02a4465870d160e197c0cc82dd0ba502a618384d904ba09dc1ba8211167a09d43b540278316001c1b48701044609f4013805380c61c9450d81ad0e4a002444e8b3d0c4e1534001810d01c9009e292800915aa088c0bc83df119a20cc432889d0c4e044401f802711961c345a78b070cb6197c07c80e901c21b14378848502b60e84062821301521f643ed81d707d608fc20982dd00a503e6466852502f20f7c4f48b7714160e8404388d901521f740ad81d7018a084c5a040e182f20a6c111889d0c4e1fac41983df0e0203a40708213045a208407c83a10902031405485bb0fb2075c2098c5d014503e60bc83690e020604205848511b227e42318af3020a12bc2ae857f0e460c0a070c83302f20f7c0c0815b0c0a23641e68465158e2a7c2dd402789b209740138210807f189c292866f0fe22a243978449083604540b8402783c20a6c3b54007800e062c01388e1012209f40048533101e2334419886511a2) (q (ReplayFast.packedGroup 6 0xd427288c901421c0c08081af059e2bb40338128802b00140048015002e00bc42c892910fa256c4b78193006222bc30b88fb05fe07c4013864106d20c841918213123e03bc508890f05c2045c06f82f1047e25c44b981de804f064c0134031805e005c02d808504fe0c52017c017002a0a84004808b0012064c296894111e6261c621825311ca13641b1892f0d4620b200fc08501b6007a00bc01711c1009e002892910b215942db8592802f0054004896f128223244328005128a2364465855d0aca0c1c26c864106890056002800907be126c00a892910fa1bbc26b819311c2009c45786170486255429380e7002d009e01788fa802b00545d78026805f0bfc02d8085006d009e00a80090486219c0028ad5005e25142ae80270dee0d8c26c8a11044e074a013c02f0602009a017c94111c9007e0428196802b126c00483df04860054002852d119a219401988d7113a1bbc07381930c2e005e25681170fd6121a00ac2431192002446b886501ce00341a68b1e801b016c1778229002a01a4590882106162a42004c009007a21ec56b81b880132384004800d003e005c200875a802f005c002802985c2259200fc009001a13b444288450e4a1c1c00288450e4a06b4586835300d60e0a00bc017003e05b4018401f802e06b40b58004802f07ec44e400d8012003443d8baf000a007c30b80170cde0b840b686bb0d221a6447287250602225c1b18889027e051418b401790ce007c01f801704a605940d683df0052207c02185150a9a14f43968b5f0e5e035c02a402982ca1c1c41b88e7144623c45a7800309a21454572865f005d007e014801e80ab07e412f88db0731010e39281ad03ce080c2d483f107da0342006c8e100120034021804d800a185c170866f119225946298a1d0e4a25f2021c3df007e06b4466883310ca00cc46b88c900f2000c46585150a9a0794386863b169e00bc32083690e4a01ec3af875c805f00143f5861716f62c3433c81730086040c074877b005e1e2a021c56b141603a43c3403f80ea139c1f9400d800a00244668833113a00fc00688d711921564383866f12ca2dec5868ae505c60b6c0b987770a3a14bc178863c801b2684006403f913a004c4644009801200465d7888480130024008803f00862382023c64109b20912021c4c9034e043c44280a11066236405b8641011d00fe4648005001207ec0d388450e3219041b4802d87060bac1198898802323840088005119200b411b81a711ae01d4275885312ea05a423082d3024e04b41228553147a01b40468158805b069c016875700ea13ac3ba897505a6049c09686e91a1203f4036804304562adc190402d834e19bc44e802d049e02cc0de402d800a183c337889d049e016c03881b51236212c11a82d7156a058c0164011834e235c03a84eb043e07bc4298975132a11843748473192a087414340098022002443d8baf007a271c443401784a61b9c04980af073d002647080110a4a005c00488cb0512272200bc8c900120044470801307be20cc432889d002e232a017c7df0189005e00286ef0e1a2c1c30b84c90a4a1fac1188111169e005c2fd8b77082603a406287d901461db410b81c10435005e0028617014a1494264823107d60ccc3ec87e3002e0314083804d031e1fb200bc0050c2e149426486ef046227a4563848501d20f443678a810de9004e02d82ef045209645908225156e22fc458400980120044464800b11c20f7c4668865007e2272005c35d101a048c45f871900150026002801108fa1324464835d04ba017400b88591252026445780550012185c009896a802f001437784c90a4a017419583df1066219444e80a915c61c1c6188077069e1f243f28b1b07a204446598776802300443d18016805b027400240178022235a009c7190d3216dc5a886bc802300445d788fb175e01d401684970a2a004c00b88e506922722016c473039d005e0098baf11b601d418083170196342424b8515002d00ae36c8018802f1eb41b184d9068204fc416401383e21b9c02340118026232447080170021009600285b713e9005e002889d004a19bc50e835d04ba0a0459e855315260b844b2864109b2005a012c00500ea04ec0ab847104ba06ac4658a9311b21aa4320807b03b5005e0028211162a0742008c01700ea227400884970a2a154c0d58b3d0f5a190403d80f3060e1d6a008c0050486236430b886510662334377801108c61b8433782e1143a335c04d8211031e03d420b8567025e05d200dc8a911420d743554017800a01d4121801711b2154c0d581e1167a022413681bf08121d1446586a90c82018200cc6df0dce022464a4017892e1b6c24b88510dca1b842388d09040209b405e8c94802700140e588c90dde004400988591252090c139800d12b6033c5f78d09081218ec0a0864f0616196c30780f30c8217c42b2869914121794551828f02de1d3a009c013001a14542a981ab167a050432d8a1d15ca2032009c1cb00b60bbc114806904b20464590839f044a1b64009400d839601d40064011848625ba006c18d092e033c684400986ba0c1c3478907027a2264041400583162ebc0c58011000a0034004800f0036006401680250ed2096c0d981f50072232c00b88570d42018c59e4017868e002446b88d1099a003c44e82e11066096c01c87010302) (ReplayFast.packedGroup 6 0x2e00488c9001e2484006836911c22344432844b1722002c465816d04520bbc1c18189035222fc53d89db0092145446b808100e5004e00288650012234422584d310662334307866f1a0e287435c874719ae0d8c26c86910d26074c2ae88b70b1e063c294863c8023053c21280ac801b003400980050de61a64264828f0c1e31ec004883311a2112c4a486bd003a219400f80111101007e00286990c1e0024468844b0d7a0b5c0fb85150b2a062446488fd16f90076002865b0012234422588330c1e132401c872b0996057c3a085150aae0b345418595003a2cf42b480ff0c760e8c31e82db03fd00360098009001a007c4e589370f6e23ea00fc0050de61a64307801318f600143798699051e183c26480091066238446887070a4a2d3c2dc80a5089630c419986bd13b61f0c15887ed016a0b9a006c01311921c64264800c803b1134022401391ae232400e8005001224844648013003e184401c88cd10662344432889d0d3210845e780110c6e08641d0870303ee02b428b802e803f00140bb80390012234446586150e26112c5e7846f04d62c6c4fa83530cb615ec41080cf0241004e46b88c900260076002800907b626445e740138026002400286110de6233441988e111a22194019889d05321c1c225851316f615a40e680251262197c01140138012232400789210e320036002800911c22344432844b12922e440294009800a00241ef800d002603543b484ed0366096c00e850f02260b24095898f06ee06941c688db073a03242f7810901860daa00ec013001a00243b483771191004e003800d001200e4464800f00261c8411e836910ae1d9400e801f032a077200fc10107960b4418f401d8342029a009c00d1192001400e800f0012233441988d7113a004c26480a10312069c29385b70b29007600482430027001446c84bd001e227441988cd0c1e00ec47e8011800a1a64021400d801200343b4825b0022143c0d28baf16bd0046004800d0faa092400882651192007400988d700721da429c80f711b2338439d401d801a1f54464800901aa092400888d707be0944025811c80370cdc34f401380121da401c84e1098a2254469836a80230074004400d800a002400680390dde0044390823d0e7a1cfc1618ae1034a196c28a801315aa1e8c118801b0ab613dc280824b0dba1bdc0758aad003e218443b82e102ce15ca00fcb6911e5006e39081a500722b84161817d0e7d004e0048721034a00e416189e70e7d00460068013175e219c56a801111e2149c04b80050dde1a643078c7b007e227a009c00d0022002400f801b175e227c1708867000a183c34c86ef0326135c63d86c10025006e10a820904a6095414140138b6e1af2006c009001a083c00d8009001a004c3908039032623243b2855d15aa013c2c8401b8012003439081eb0012003400980750e4200e446487650aba135c01c8b710a2a1cec05c80d30581004e390815e801b0014009800d004e1bcc56a88d90aca183c3548b7b0d921c3c3888aa30bf20e54504816f0bca1ddc2198be28027003401388c9000a1bcc56a86990c1e0e54147801311b2159435481c9184228240e28aa3057605bc1ac870f0e9e27ac3e84013800a2b543798009072a07dc0098515059a155c46c85650d5230840f485b70035003646487d5004e2b5402380050c1e00f4379869918f600240fb8515007e003444e403d807a011e00286f30d32183c63d8833008e010c44e4047800a20cc3798699051e183c381800902ee232c1938b97131a0bc42bd8a430e9e208432d8152808716dc17086bc807b00143818009007208540fb82cd0aae006412f803d10422cf418482390d5e09e201ec70300723052013c009004e090c002860f12de00f201fc00503262dc42ca86c109fd00f600286f3072a1a64419886511b222742db85650432164c0c98154804f002401388c902ee00ee00288d90d52232a017c53f0031009e110805b00ea2a4c26e853f0aa20e6c0374009804e002443d40278012238200ac10b0b050026013802f007600542d282410cde002434587a2807700bc0048c27007900be013802f002a00de4dc88c8805f009c00a81b3001200bc61388c90fa6284c46b402f88fa00542768009184e09c2013c027005e00dc3d180090a6600543928cbb133e207c4f74037805e009c00a8037001100d600285330e0e2c345bd8ae502e6197c3368034806f00143838b7f16f6309c0b98165137a23c42998b4f15ca197c433803581ce134457d8102805f005401780270012235c018c5330e4a267c43288cb15f60d8c26c889511b100be0138009006200bc01380150012126c002870716fe2b9432f866d16f605cc432803311ae0994081403190ca236457d88d6805f009c004853311ad009e00a84e7029200540cd8009005e009c28a8545167a01ec4cf8cbb119609b41b1842b04f60cfa013c015004d00be00a819b0012009c28a8545000a1c1c59e8733161a23243d6834b06a61aac465402789ce05a200ac01510f600544704017808e001200ac009006a005c00a800907be2324013802f069a0d2c46c88cb097a0c1c3e98189185625ec2b28372805f233446c88d7097a095c58f402780ea13ac10f8027069a0d2c46587d31856214c34740278a5a2aa43208a990e6a1c34337803b1195005e56480150012))) (q (q (ReplayFast.packedGroup 4 0x185c377883311a221941e7893f0d8632446598139088e0cca001c005001608dc3838b7b0aba002431b872b00020f6c46c800d11921c0c00987a5035a01e4001854d03ca022406b814e803b0254435400b8016001400488d100ca232200bc0050e0e1a6437785b916f625a44a788ef002d006e028880f10e9005e0b98b248017000444e800b002e1a6c00286990012234430a88d9119a00040198865001a094446587130a32235c1328b0d19fa05cc1788bb1171a006c402400d906600344704017800a000400588d9113a03544708707002606cc02f8b1a8027001400080d511c21c1c00483db10ca2dec01a855d11ae136c15188c8801720cc12488e100160036002866f0e0e25945868b7b15ca0b6c171817309f209a42b8400b8492238438381ad000a227402f8b0c80032324006820d1192003400580130001003e007800480270014320836900122384468889d1822005c4658941001f069c01640018012248400088e111a221942258b90800300140048921001618dc00688c90c820f6c41988e111a2219444e80410532004c2258931079e0e8405488d911961c340e68001001e11f42928b0709ea163c32d855d026a1292007c059017e1f7c3ee87850f2601fc05d8057031e16b408d80cd01d9000600080210b5a28ec5a3818f0ef9) (ReplayFast.packedGroup 3 0x113c22383a108d602b42ae86df0ec9003e1b4872505de042c1c5400d800a219400488d1119200040018559113a18dc026800506d21c9451282d711322d0c2be81d70eaa05442f7400b800a0f6c491881b0035000e00080030016001400483db11a22384464825111961c4c002806516f623642ae8ae880170014001800b000200a43838009119a23444648883119600341a5800500ca005a006c005046e232400488d1161a0d4c03289e1001d000e002800b0c2e08dc000800900061a6431b814b05c21aec32d88e100721da421c873b0022096c29d802a8007001400580090e0e00740018b7b0ad615bc002849b1246)) (q (ReplayFast.packedGroup 2 0x238401c825b01ee005400c84390c6e053a005c0050c1e002400080030dde0f6c46688d110ca0034005866f069a32ec345873111de235c365881b036e2362005c005001a000c00088c900c600240f0800f113a18dc002886500122344466860f00161bbc39283db0062235c40d88d9079e324465986c3052a) (ReplayFast.packedGroup 0 0xe000400180370006002c46480050002018c32087250012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2443280 : (runProg 6 (evenMask 217) (s2443280,get4 s2443280 0) p2443280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h32 h56 h58 h60 h64 h74 h92 h94 h96 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2443280 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R u1 Z5 1),(R u1 Z5 1)⟩,Z906,(R u101 Z1890 101),Z2641⟩,⟨⟨Z284,Z3960,Z284,Z284⟩,Z1067,Z2126,Z2788⟩,⟨⟨Z529,Z4053,Z529,Z529⟩,(R u121 Z1268 121),(R u101 Z2304 101),(R u121 Z3040 121)⟩,⟨(R u71 Z745 71),(R u96 Z1652 96),Z2430,Z3353⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,Z945,(R u101 Z1933 101),(R u60 Z2662 60)⟩,⟨⟨(R u71 Z321 71),Z3983,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1121,(R Z2194 u171 171),Z2843⟩,⟨⟨Z579,Z4088,Z579,Z579⟩,(R Z1389 u92 92),Z2339,(R u121 Z3142 121)⟩,⟨(R u96 Z790 96),Z1712,Z2478,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3915,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z993 u148 148),(R u101 (R u71 Z2000 71) 101),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z366 71),Z4008,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1151 u151 151),(R u60 Z2231 60),(R u57 Z2919 57)⟩,⟨⟨Z632,Z4120,Z632,Z632⟩,(R Z1496 u94 94),Z2362,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u1 Z821 1),Z1756,(R u121 Z2519 121),Z3545⟩⟩,⟨⟨⟨Z179,Z3940,Z179,Z179⟩,Z1025,(R Z2061 u120 120),(R u56 Z2757 56)⟩,⟨⟨Z444,(R Z4032 u26 26),Z444,Z444⟩,(R u56 Z1195 56),Z2254,(R u121 Z2940 121)⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4152,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,(R u96 Z1582 96),Z2385,Z3262⟩,⟨Z877,Z1831,Z2580,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3757,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z910,(R u101 Z1899 101),Z2647⟩,⟨⟨Z290,Z3967,Z290,Z290⟩,Z1076,(R (R Z2141 u58 58) u170 170),Z2799⟩,⟨⟨Z540,Z4058,Z540,Z540⟩,(R u121 Z1276 121),(R u101 Z2313 101),(R u57 Z3110 57)⟩,⟨Z758,(R u96 (R Z1656 u94 94) 96),Z2437,Z3384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3898,(R u1 Z45 1),(R u1 Z45 1)⟩,Z952,(R u101 Z1938 101),(R u56 Z2666 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3989,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1127 u94 94),Z2219,(R Z2853 u120 120)⟩,⟨⟨(R (R Z596 u74 74) u92 92),Z4099,(R (R Z596 u74 74) u92 92),(R (R Z596 u74 74) u92 92)⟩,Z1393,Z2343,(R u121 Z3150 121)⟩,⟨(R u96 Z798 96),Z1727,Z2485,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3920,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z997,(R u56 Z2025 56),(R Z2722 u181 181)⟩,⟨⟨Z386,(R (R Z4017 u26 26) u27 27),Z386,Z386⟩,(R u71 Z1167 71),(R u60 Z2235 60),(R u57 Z2923 57)⟩,⟨⟨Z652,Z4130,Z652,Z652⟩,Z1509,Z2368,Z3231⟩,⟨(R Z833 u145 145),Z1761,(R u121 Z2532 121),Z3601⟩⟩,⟨⟨⟨Z183,Z3944,Z183,Z183⟩,Z1041,(R u57 Z2074 57),(R u56 Z2765 56)⟩,⟨⟨Z455,(R Z4037 u27 27),Z455,Z455⟩,Z1209,Z2262,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z713 7),Z4161,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u96 Z1586 96),Z2392,(R u96 Z3306 96)⟩,⟨(R Z889 u26 26),(R Z1844 u164 164),(R Z2591 u122 122),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,Z916,(R u37 Z1906 37),(R u56 Z2653 56)⟩,⟨⟨(R u7 Z304 7),Z3972,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1097 u150 150),(R Z2164 u122 122),Z2806⟩,⟨⟨Z547,Z4064,Z547,Z547⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u101 Z2322 101),(R u57 Z3117 57)⟩,⟨Z769,(R u37 (R u1 Z1666 1) 37),(R (R Z2458 u64 64) u176 176),Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3902,(R u65 Z67 65),(R u65 Z67 65)⟩,Z964,Z1957,Z2683⟩,⟨⟨(R u7 Z340 7),(R Z3999 u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1137 7),Z2223,(R u56 Z2862 56)⟩,⟨⟨Z602,Z4103,Z602,Z602⟩,(R Z1468 u157 157),Z2347,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z802,Z1735,(R u57 Z2490 57),Z3500⟩⟩,⟨⟨⟨Z157,Z3924,Z157,Z157⟩,Z1008,(R u56 Z2031 56),(R u101 Z2736 101)⟩,⟨⟨(R u1 Z396 1),(R Z4022 u26 26),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1174 71),(R u60 Z2239 60),(R u57 Z2927 57)⟩,⟨⟨Z665,Z4134,Z665,Z665⟩,(R (R Z1526 u26 26) u32 32),Z2372,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u65 Z849 65),Z1787,Z2548,Z3608⟩⟩,⟨⟨⟨Z187,Z3949,Z187,Z187⟩,Z1050,(R u121 Z2096 121),(R u56 Z2769 56)⟩,⟨⟨Z494,(R Z4041 u27 27),Z494,Z494⟩,Z1220,(R Z2272 u124 124),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u7 Z723 7),Z1592,Z2404,Z3319⟩,⟨Z895,Z1861,Z2606,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,Z924,(R u37 Z1910 37),(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨(R u7 Z315 7),Z3979,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1105,(R (R Z2169 u74 74) u122 122),(R u56 Z2811 56)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4083,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R (R (R (R Z1340 u74 74) u92 92) u94 94) u122 122),Z2332,(R u121 Z3132 121)⟩,⟨(R Z779 u32 32),(R u101 (R u65 Z1692 65) 101),Z2472,Z3427⟩⟩,⟨⟨⟨Z88,(R Z3906 u27 27),Z88,Z88⟩,Z971,(R u37 (R u7 Z1974 7) 37),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u7 Z344 7),Z4004,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1145 7),Z2227,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R Z621 u5 5),Z4113,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1472 u157 157),Z2356,Z3192⟩,⟨Z811,Z1752,(R u57 Z2503 57),Z3519⟩⟩,⟨⟨⟨Z161,Z3935,Z161,Z161⟩,(R Z1018 u92 92),Z2052,Z2748⟩,⟨⟨(R u65 Z428 65),(R Z4026 u26 26),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1183,(R u60 Z2243 60),(R u121 Z2936 121)⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4141,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,(R (R Z1574 u27 27) u32 32),Z2376,Z3258⟩,⟨Z865,Z1813,(R (R Z2563 u58 58) u178 178),Z3632⟩⟩,⟨⟨⟨Z264,Z3953,Z264,Z264⟩,Z1056,(R u121 Z2109 121),Z2773⟩,⟨⟨(R Z519 u27 27),(R Z4045 u27 27),(R Z519 u27 27),(R Z519 u27 27)⟩,Z1235,(R u37 Z2278 37),(R u121 Z3036 121)⟩,⟨(R u71 Z736 71),Z1605,Z2411,Z3325⟩,⟨Z902,Z1868,(R Z2618 u179 179),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3752,(R u1 Z6 1),(R u1 Z6 1)⟩,Z907,(R u101 Z1891 101),Z2642⟩,⟨⟨Z285,(R Z3962 u26 26),Z285,Z285⟩,(R Z1072 u69 69),Z2135,Z2796⟩,⟨⟨Z531,Z4055,Z531,Z531⟩,(R u121 Z1270 121),(R u101 Z2307 101),(R u121 Z3041 121)⟩,⟨(R u71 Z746 71),(R u96 (R (R Z1653 u92 92) u94 94) 96),Z2432,Z3372⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3895,(R u1 Z39 1),(R u1 Z39 1)⟩,Z947,(R u101 Z1934 101),Z2663⟩,⟨⟨(R u71 Z327 71),Z3985,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1123 u94 94),(R Z2195 u171 171),Z2845⟩,⟨⟨Z581,Z4090,Z581,Z581⟩,(R Z1390 u92 92),Z2340,(R u121 Z3143 121)⟩,⟨Z791,Z1723,Z2482,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3916,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z994 u28 28) u148 148),Z2011,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z368 71),Z4011,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1161 71),Z2232,(R u57 Z2920 57)⟩,⟨⟨Z635,Z4121,Z635,Z635⟩,(R Z1497 u94 94),Z2365,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u1 Z823 1),Z1757,(R u121 Z2523 121),Z3546⟩⟩,⟨⟨⟨Z180,Z3941,Z180,Z180⟩,Z1028,Z2064,Z2758⟩,⟨⟨Z447,(R Z4033 u26 26),Z447,Z447⟩,(R u56 Z1198 56),Z2256,(R u121 Z2941 121)⟩,⟨⟨Z705,Z4153,Z705,Z705⟩,(R u96 Z1583 96),Z2386,Z3263⟩,⟨Z880,(R Z1839 u164 164),(R Z2588 u122 122),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R u65 Z19 65),(R u65 Z19 65)⟩,Z911,(R u101 Z1901 101),(R u56 Z2648 56)⟩,⟨⟨Z293,Z3968,Z293,Z293⟩,Z1087,(R (R Z2143 u58 58) u170 170),(R Z2800 u120 120)⟩,⟨⟨Z541,Z4059,Z541,Z541⟩,(R u121 Z1277 121),(R u101 Z2316 101),(R u57 Z3111 57)⟩,⟨Z759,(R u96 (R Z1657 u92 92) 96),Z2439,Z3385⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3899,(R Z61 u130 130),(R Z61 u130 130)⟩,Z954,(R u101 Z1939 101),(R u60 Z2667 60)⟩,⟨⟨Z334,Z3990,Z334,Z334⟩,(R Z1128 u94 94),Z2220,(R Z2855 u120 120)⟩,⟨⟨(R Z597 u92 92),Z4100,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1447,Z2344,Z3158⟩,⟨Z799,Z1729,Z2486,Z3491⟩⟩,⟨⟨⟨Z141,Z3921,Z141,Z141⟩,Z999,(R u56 Z2028 56),(R u101 Z2729 101)⟩,⟨⟨Z387,(R Z4018 u26 26),Z387,Z387⟩,(R u71 Z1169 71),Z2236,(R u57 Z2924 57)⟩,⟨⟨Z653,Z4131,Z653,Z653⟩,Z1510,Z2369,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u65 Z840 65),Z1763,Z2537,Z3602⟩⟩,⟨⟨⟨Z184,Z3946,Z184,Z184⟩,(R Z1044 u5 5),(R u57 Z2076 57),(R u56 Z2766 56)⟩,⟨⟨Z458,(R Z4038 u27 27),Z458,Z458⟩,(R u96 Z1210 96),Z2264,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z714 7),Z4167,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u96 Z1588 96),Z2394,(R (R Z3311 u120 120) u124 124)⟩,⟨Z891,Z1852,(R Z2592 u122 122),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R u37 Z1907 37),(R u56 Z2654 56)⟩,⟨⟨(R u7 Z305 7),Z3974,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1098 u150 150),(R (R Z2166 u74 74) u122 122),(R u56 Z2807 56)⟩,⟨⟨Z548,Z4079,Z548,Z548⟩,(R (R (R (R Z1337 u74 74) u92 92) u94 94) u122 122),Z2325,(R u57 Z3118 57)⟩,⟨Z771,(R u37 (R u1 Z1672 1) 37),(R (R Z2460 u64 64) u176 176),Z3420⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3903 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,Z966,(R u37 (R u7 Z1962 7) 37),Z2689⟩,⟨⟨(R u7 Z341 7),(R Z4000 u27 27),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1139 7),Z2224,(R u56 Z2863 56)⟩,⟨⟨Z609,Z4105,Z609,Z609⟩,(R Z1469 u157 157),Z2348,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u96 Z803 96),Z1737,(R u57 Z2493 57),Z3501⟩⟩,⟨⟨⟨Z158,Z3926,Z158,Z158⟩,Z1009,Z2033,(R u101 Z2740 101)⟩,⟨⟨(R u1 Z398 1),(R Z4023 u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1175 71),(R u60 Z2240 60),(R u57 Z2928 57)⟩,⟨⟨Z668,Z4135,Z668,Z668⟩,Z1553,Z2373,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u65 Z856 65),Z1788,Z2551,Z3610⟩⟩,⟨⟨⟨Z189,Z3950,Z189,Z189⟩,Z1051,(R u121 Z2100 121),Z2770⟩,⟨⟨Z497,(R Z4042 u27 27),Z497,Z497⟩,(R u96 Z1222 96),(R Z2274 u124 124),(R u57 Z3010 57)⟩,⟨(R u7 Z725 7),Z1594,Z2406,Z3321⟩,⟨Z897,Z1865,(R Z2615 u179 179),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3825,(R u65 Z33 65),(R u65 Z33 65)⟩,Z930,(R u37 Z1911 37),(R u56 Z2659 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3980,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1108,Z2170,(R u56 Z2813 56)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4085,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1379,Z2333,(R u121 Z3136 121)⟩,⟨(R Z782 u32 32),(R u101 (R u65 Z1698 65) 101),Z2473,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3908,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z976,(R u101 (R u71 Z1988 71) 101),Z2700⟩,⟨⟨(R Z360 u136 136),Z4005,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1146 7),Z2228,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z626,Z4114,Z626,Z626⟩,(R Z1473 u157 157),Z2358,(R Z3205 u122 122)⟩,⟨(R u1 Z814 1),Z1753,(R u57 Z2506 57),Z3521⟩⟩,⟨⟨⟨Z162,Z3936,Z162,Z162⟩,(R Z1020 u92 92),Z2055,Z2753⟩,⟨⟨(R u65 Z430 65),(R Z4027 u26 26),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u56 Z1186 56),Z2250,(R u121 Z2937 121)⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4145,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,(R (R Z1578 u27 27) u32 32),Z2377,Z3259⟩,⟨Z868,Z1814,(R (R Z2565 u58 58) u178 178),Z3633⟩⟩,⟨⟨⟨Z267,Z3954,Z267,Z267⟩,Z1058,Z2112,Z2778⟩,⟨⟨Z522,(R Z4048 u27 27),Z522,Z522⟩,(R u57 Z1253 57),(R u37 Z2281 37),(R u121 Z3037 121)⟩,⟨(R u71 Z739 71),(R u96 Z1640 96),Z2414,Z3327⟩,⟨Z903,Z1870,(R Z2619 u179 179),Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3754,(R u1 Z10 1),(R u1 Z10 1)⟩,Z908,(R u101 Z1892 101),Z2644⟩,⟨⟨Z287,(R Z3963 u27 27),Z287,Z287⟩,(R Z1074 u69 69),(R (R Z2138 u58 58) u170 170),Z2797⟩,⟨⟨Z535,Z4056,Z535,Z535⟩,(R u121 Z1271 121),(R u101 Z2310 101),Z3105⟩,⟨(R u71 Z748 71),(R u96 (R (R Z1654 u92 92) u94 94) 96),Z2434,Z3380⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3896,(R u1 Z43 1),(R u1 Z43 1)⟩,Z948,(R u101 Z1936 101),(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨(R u71 Z328 71),Z3986,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1124 u94 94),Z2217,Z2847⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z4091,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,(R Z1391 u92 92),Z2341,(R u121 Z3144 121)⟩,⟨(R u96 Z794 96),Z1724,Z2483,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3918,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z995 u28 28) u148 148),Z2022,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z369 71),Z4015,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1163 71),(R u60 Z2233 60),(R u57 Z2921 57)⟩,⟨⟨(R Z647 u69 69),Z4122,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1498 u94 94),Z2366,Z3211⟩,⟨(R u1 Z827 1),Z1758,(R u121 Z2525 121),Z3598⟩⟩,⟨⟨⟨Z181,(R Z3942 u26 26),Z181,Z181⟩,Z1032,(R u57 Z2067 57),Z2760⟩,⟨⟨Z451,(R Z4034 u27 27),Z451,Z451⟩,(R u56 Z1201 56),Z2258,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z707 7),Z4156,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u96 Z1584 96),Z2388,(R u96 Z3294 96)⟩,⟨Z883,(R Z1842 u164 164),(R Z2589 u122 122),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R u65 Z21 65),(R u65 Z21 65)⟩,Z912,(R u101 (R Z1904 u69 69) 101),(R u60 Z2649 60)⟩,⟨⟨(R Z296 u69 69),Z3970,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1089,Z2145,(R Z2802 u120 120)⟩,⟨⟨Z545,Z4060,Z545,Z545⟩,(R u121 Z1279 121),(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨Z762,(R u96 (R (R Z1658 u92 92) u94 94) 96),Z2450,Z3386⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3900,(R u65 Z64 65),(R u65 Z64 65)⟩,Z958,(R u101 Z1940 101),Z2676⟩,⟨⟨(R u7 Z338 7),Z3991,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1129,Z2221,(R Z2856 u120 120)⟩,⟨⟨(R (R Z598 u74 74) u92 92),Z4101,(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,Z1449,Z2345,Z3178⟩,⟨(R u96 Z800 96),Z1732,Z2487,Z3495⟩⟩,⟨⟨⟨Z155,Z3922,Z155,Z155⟩,Z1000,Z2029,(R u101 Z2732 101)⟩,⟨⟨(R u1 Z389 1),(R Z4020 u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1171 71),(R u60 Z2237 60),(R u57 Z2925 57)⟩,⟨⟨Z657,Z4132,Z657,Z657⟩,Z1520,Z2370,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u65 Z843 65),Z1765,Z2541,Z3603⟩⟩,⟨⟨⟨Z185,Z3947,Z185,Z185⟩,(R Z1046 u5 5),(R u57 Z2080 57),(R u56 Z2767 56)⟩,⟨⟨(R Z465 u26 26),(R Z4039 u27 27),(R Z465 u26 26),(R Z465 u26 26)⟩,(R u96 Z1213 96),Z2267,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z716 7),(R u96 Z1589 96),Z2398,Z3317⟩,⟨Z892,Z1855,(R Z2593 u122 122),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,Z918,(R u37 Z1908 37),(R u60 Z2655 60)⟩,⟨⟨(R u7 Z311 7),Z3975,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1099 u150 150),(R (R Z2167 u74 74) u122 122),(R u56 Z2808 56)⟩,⟨⟨Z557,Z4080,Z557,Z557⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2329,(R u57 Z3123 57)⟩,⟨Z773,(R u37 (R u1 Z1677 1) 37),(R (R Z2461 u64 64) u176 176),Z3424⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3904 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,(R u37 (R u7 Z1971 7) 37),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u7 Z342 7),Z4001,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1141 7),Z2225,(R u56 Z2869 56)⟩,⟨⟨Z615,Z4106,Z615,Z615⟩,(R Z1470 u157 157),Z2349,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u96 Z804 96),Z1749,(R u57 Z2497 57),Z3505⟩⟩,⟨⟨⟨Z159,Z3927,Z159,Z159⟩,Z1012,Z2048,(R u101 Z2742 101)⟩,⟨⟨(R Z410 u137 137),(R Z4024 u26 26),(R Z410 u137 137),(R Z410 u137 137)⟩,Z1177,Z2241,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z671,Z4138,Z671,Z671⟩,Z1568,Z2374,Z3245⟩,⟨Z859,Z1791,Z2560,Z3611⟩⟩,⟨⟨⟨Z190,Z3951,Z190,Z190⟩,Z1053,(R u121 Z2102 121),Z2771⟩,⟨⟨Z500,(R Z4043 u27 27),Z500,Z500⟩,(R u96 Z1225 96),(R Z2275 u124 124),(R u57 Z3011 57)⟩,⟨(R Z728 u143 143),Z1595,Z2408,Z3322⟩,⟨Z899,Z1866,(R Z2616 u179 179),Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3854,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z938 u27 27),(R u37 Z1913 37),(R u56 Z2660 56)⟩,⟨⟨(R u71 Z319 71),(R Z3981 u26 26),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1114,(R Z2191 u171 171),(R u56 Z2815 56)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4086,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1384,Z2335,(R u121 Z3137 121)⟩,⟨(R u96 Z787 96),(R u101 (R u65 Z1703 65) 101),Z2475,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3913,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z982,(R u101 (R u71 Z1997 71) 101),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z362 71),Z4006,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1148 7),(R u60 Z2229 60),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨Z628,Z4115,Z628,Z628⟩,(R Z1494 u94 94),Z2359,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u1 Z817 1),Z1754,Z2511,Z3522⟩⟩,⟨⟨⟨Z164,Z3937,Z164,Z164⟩,(R Z1021 u92 92),(R Z2058 u120 120),(R u56 Z2754 56)⟩,⟨⟨(R u65 Z431 65),(R Z4028 u26 26),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u56 Z1189 56),Z2251,(R u121 Z2938 121)⟩,⟨⟨(R Z702 u94 94),Z4146,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u96 Z1580 96),Z2382,Z3260⟩,⟨Z871,Z1817,(R (R Z2566 u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3958,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1060,Z2117,Z2784⟩,⟨⟨Z525,(R Z4049 u27 27),Z525,Z525⟩,(R u57 Z1254 57),(R u37 Z2285 37),(R u121 Z3038 121)⟩,⟨(R u71 Z740 71),(R u96 Z1641 96),Z2418,Z3328⟩,⟨Z904,(R u37 Z1875 37),Z2627,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,Z909,(R u101 Z1898 101),Z2646⟩,⟨⟨Z288,Z3966,Z288,Z288⟩,(R Z1075 u69 69),(R (R Z2140 u58 58) u170 170),Z2798⟩,⟨⟨Z538,Z4057,Z538,Z538⟩,(R u121 Z1274 121),(R u101 Z2311 101),(R u57 Z3106 57)⟩,⟨(R u71 Z749 71),(R u96 (R (R Z1655 u92 92) u94 94) 96),Z2435,Z3382⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3897,(R u1 Z44 1),(R u1 Z44 1)⟩,Z950,(R u101 Z1937 101),(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨(R u71 Z330 71),Z3987,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1126 u94 94),Z2218,Z2850⟩,⟨⟨(R (R Z595 u74 74) u92 92),Z4092,(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,(R Z1392 u92 92),Z2342,(R u121 Z3149 121)⟩,⟨(R u96 Z796 96),Z1726,Z2484,Z3475⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3919,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z996 u28 28) u148 148),(R u56 Z2023 56),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z370 71),Z4016,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1165 71),Z2234,(R u57 Z2922 57)⟩,⟨⟨(R Z651 u69 69),Z4129,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1508,Z2367,Z3226⟩,⟨(R u1 Z830 1),Z1760,(R u121 Z2529 121),Z3599⟩⟩,⟨⟨⟨Z182,(R Z3943 u27 27),Z182,Z182⟩,Z1034,(R u57 Z2070 57),(R u56 Z2764 56)⟩,⟨⟨Z453,(R Z4036 u27 27),Z453,Z453⟩,(R Z1203 u32 32),Z2260,(R u121 Z2943 121)⟩,⟨⟨(R u7 Z710 7),Z4157,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u96 Z1585 96),Z2389,(R u96 Z3300 96)⟩,⟨(R Z885 u26 26),(R Z1843 u164 164),Z2590,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R u65 Z22 65),(R u65 Z22 65)⟩,Z913,Z1905,(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨(R u7 Z303 7),Z3971,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1091,Z2148,(R Z2803 u120 120)⟩,⟨⟨Z546,Z4063,Z546,Z546⟩,(R u121 Z1280 121),(R u101 Z2320 101),(R u57 Z3116 57)⟩,⟨Z765,Z1659,(R (R Z2456 u64 64) u176 176),Z3388⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3901,(R u65 Z65 65),(R u65 Z65 65)⟩,Z961,(R u101 Z1941 101),Z2677⟩,⟨⟨(R u7 Z339 7),Z3997,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1135 7),Z2222,(R Z2857 u120 120)⟩,⟨⟨Z599,Z4102,Z599,Z599⟩,Z1450,Z2346,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u96 Z801 96),Z1734,Z2488,Z3496⟩⟩,⟨⟨⟨Z156,Z3923,Z156,Z156⟩,Z1002,(R u56 Z2030 56),(R u101 Z2734 101)⟩,⟨⟨(R u1 Z392 1),(R Z4021 u26 26),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1172 71),Z2238,(R u57 Z2926 57)⟩,⟨⟨Z664,Z4133,Z664,Z664⟩,(R (R Z1521 u26 26) u32 32),Z2371,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u65 Z845 65),Z1773,Z2547,Z3604⟩⟩,⟨⟨⟨Z186,Z3948,Z186,Z186⟩,(R Z1049 u5 5),(R u121 Z2093 121),(R u56 Z2768 56)⟩,⟨⟨Z493,(R Z4040 u27 27),Z493,Z493⟩,(R u96 Z1219 96),(R Z2270 u124 124),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z722 7),Z1590,Z2401,Z3318⟩,⟨Z894,Z1857,Z2594,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,Z921,(R u37 Z1909 37),(R u60 Z2656 60)⟩,⟨⟨(R u7 Z314 7),Z3978,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1102 u150 150),(R (R Z2168 u74 74) u122 122),(R u56 Z2810 56)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4082,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2330,(R u57 Z3124 57)⟩,⟨Z776,(R u37 (R u1 Z1678 1) 37),Z2465,Z3425⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z3905 u27 27),(R Z87 u74 74),(R Z87 u74 74)⟩,Z970,(R u37 (R u7 Z1973 7) 37),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u7 Z343 7),Z4003,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1143 7),(R u60 Z2226 60),(R u56 Z2875 56)⟩,⟨⟨(R Z620 u5 5),Z4112,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1471 u157 157),Z2354,Z3187⟩,⟨Z806,Z1750,(R u57 Z2499 57),Z3506⟩⟩,⟨⟨⟨Z160,Z3928,Z160,Z160⟩,(R Z1017 u92 92),Z2050,(R u101 Z2745 101)⟩,⟨⟨(R u65 Z424 65),(R Z4025 u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1182,(R u60 Z2242 60),(R u121 Z2935 121)⟩,⟨⟨Z680,Z4139,Z680,Z680⟩,Z1569,Z2375,Z3247⟩,⟨Z864,Z1799,(R (R Z2562 u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨Z247,Z3952,Z247,Z247⟩,Z1054,(R u121 Z2106 121),Z2772⟩,⟨⟨(R Z514 u27 27),(R Z4044 u27 27),(R Z514 u27 27),(R Z514 u27 27)⟩,(R Z1231 u120 120),Z2276,(R u57 Z3013 57)⟩,⟨(R u71 Z733 71),Z1597,Z2409,Z3324⟩,⟨Z901,Z1867,(R Z2617 u179 179),Z3689⟩⟩⟩,⟨⟨⟨⟨Z35,Z3866,Z35,Z35⟩,(R Z943 u27 27),(R Z1931 u166 166),(R u60 Z2661 60)⟩,⟨⟨(R u71 Z320 71),(R Z3982 u27 27),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1115,(R Z2193 u171 171),Z2832⟩,⟨⟨Z577,Z4087,Z577,Z577⟩,(R Z1388 u92 92),Z2336,(R u121 Z3138 121)⟩,⟨Z788,(R u101 (R u65 Z1704 65) 101),Z2477,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3914,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z365 71),Z4007,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1149 7),Z2230,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨Z631,Z4118,Z631,Z631⟩,(R Z1495 u94 94),Z2361,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u1 Z819 1),Z1755,(R u121 Z2516 121),Z3524⟩⟩,⟨⟨⟨Z178,Z3938,Z178,Z178⟩,(R Z1022 u92 92),(R Z2060 u120 120),(R u56 Z2755 56)⟩,⟨⟨Z441,(R Z4029 u26 26),Z441,Z441⟩,Z1194,Z2253,(R u121 Z2939 121)⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4147,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,(R u96 Z1581 96),Z2383,Z3261⟩,⟨Z876,Z1818,(R (R Z2567 u58 58) u178 178),Z3641⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3959,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1064,Z2124,Z2786⟩,⟨⟨Z526,Z4052,Z526,Z526⟩,(R u121 Z1265 121),(R Z2299 u173 173),(R u121 Z3039 121)⟩,⟨(R u71 Z742 71),(R u96 Z1642 96),Z2427,Z3352⟩,⟨Z905,(R u37 (R Z1888 u5 5) 37),Z2630,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2443280 ok2443280)
