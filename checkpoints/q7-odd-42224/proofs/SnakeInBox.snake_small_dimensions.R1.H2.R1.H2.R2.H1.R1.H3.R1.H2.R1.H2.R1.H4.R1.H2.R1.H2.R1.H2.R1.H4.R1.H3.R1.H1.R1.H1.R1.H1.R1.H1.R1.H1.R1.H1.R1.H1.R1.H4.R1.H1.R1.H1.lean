import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 13087604776) (lf 2113570) (lf 2113570)) (lf 1053937981860438178) (lf 1794253) (lf 68726792478765)) (node (node (lf 14026940557) (lf 138551351017536) (lf 14026940557) (lf 14026940557)) (lf 62126769446953) (lf 14698586323) (lf 62129789829200)) (node (node (lf 6375596059) (lf 139654083887216) (lf 6375596059) (lf 6375596059)) (lf 101717040758936) (lf 1008927827197329612) (lf 69826438225983)) (node (lf 125905424130181) (lf 4362584112) (lf 59380406452260) (lf 3260747))) (node (node (node (lf 13221798021) (lf 109962706092076) (lf 13221798021) (lf 13221798021)) (lf 130304812884139) (lf 7315496973) (lf 132507057873069)) (node (node (lf 152835740385303) (lf 117661166649416) (lf 152835740385303) (lf 152835740385303)) (lf 132504104607917) (lf 51682885648406) (lf 1085498367650955440)) (node (lf 1318945) (lf 106115557187757) (lf 105785658223678075989245982) (lf 3252619)) (node (lf 10847144912193109418018) (lf 1614019) (lf 60480052543526) (lf 3211631))) (node (node (node (lf 110511187435657) (lf 13893025846) (lf 110511187435657) (lf 110511187435657)) (lf 7449485359) (lf 909391) (lf 9298240007368015970476)) (node (node (lf 88520954929289) (lf 16107044943) (lf 88520954929289) (lf 88520954929289)) (lf 12550856883) (lf 15101141145) (lf 17114783975)) (node (lf 1008894837821472912) (lf 69823350956063) (lf 436900847076114464) (lf 3326223)) (node (lf 26391030841380) (lf 125908377182341) (lf 132506789404873) (lf 13422878792))) (node (node (node (lf 1695889) (lf 123157785346106) (lf 1695889) (lf 1695889)) (lf 16040583343) (lf 101553901350691461298487312) (lf 140203907735787)) (node (node (lf 119857371898002) (lf 131955757547606) (lf 119857371898002) (lf 119857371898002)) (lf 100617327796375) (lf 999920078253867162) (lf 114248139091603012690067514)) (node (lf 8338730055520019054755) (lf 106115691372719) (lf 13060772241828668530722) (lf 3244337)) (node (lf 8560118005452542083208) (lf 44535120453641) (lf 8255299691) (lf 1597592)))) (node (node (node (node (lf 1597573) (lf 14228455464) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 1794243) (lf 68727060930637)) (node (node (lf 11879587985) (lf 1695939) (lf 11879587985) (lf 11879587985)) (lf 91882494582086001678942224) (lf 14698569875) (lf 62129655382064)) (node (lf 3468267126628559306774) (lf 549473243359494186) (lf 1826911) (lf 69826371108926)) (node (lf 1026915284114751620) (lf 106115691421881) (lf 128108474179749) (lf 3211601))) (node (node (node (lf 1368199) (lf 117659287601196) (lf 1368199) (lf 1368199)) (lf 103915460010125) (lf 14027432077) (lf 139104396091621)) (node (node (lf 118207768879251) (lf 131954818023496) (lf 118207768879251) (lf 118207768879251)) (lf 132503030800529) (lf 14967038151) (lf 1007667)) (node (lf 4362346513) (lf 105565801365676) (lf 140202833862815) (lf 3326211)) (node (lf 100617059377319) (lf 1613893) (lf 135805726957799) (lf 3342703))) (node (node (node (lf 3020038157) (lf 125356540198966) (lf 3020038157) (lf 3020038157)) (lf 4228243495) (lf 1958095) (lf 62129856929895)) (node (node (lf 12416458905) (lf 17046683727) (lf 12416458905) (lf 12416458905)) (lf 12550824083) (lf 1794139) (lf 16577781943)) (node (lf 2885984291) (lf 69823216705583) (lf 123710025212113) (lf 3277079)) (node (lf 97318121824421) (lf 1630279) (lf 132506789388457) (lf 14362402902))) (node (node (node (lf 1695903) (lf 138550948364346) (lf 1695903) (lf 1695903)) (lf 35737416622125) (lf 123709085556881) (lf 140203907735727)) (node (node (lf 761883) (lf 126458870415456) (lf 761883) (lf 761883)) (lf 7010591510958326464662) (lf 8389369947) (lf 8389607516)) (node (lf 55528357404707) (lf 140200686117023) (lf 15772475619) (lf 3277119)) (node (lf 32438747504683) (lf 43985364615176) (lf 15906726115) (lf 1736856)))) (node (node (node (node (lf 1597587) (lf 126455112319016) (lf 1597587) (lf 1597587)) (lf 59926672416805) (lf 1679437) (lf 68726792429613)) (node (node (lf 10403111059) (lf 15302418532) (lf 10403111059) (lf 10403111059)) (lf 132503030849709) (lf 121510330785989) (lf 132507192074417)) (node (lf 14966595743) (lf 105016045559979) (lf 69825498701911) (lf 140204243140798)) (node (lf 56627600613411) (lf 106115557171361) (lf 8707908163813707907236) (lf 3277151))) (node (node (node (lf 145138219352073) (lf 131952938975276) (lf 145138219352073) (lf 145138219352073)) (lf 8707655931444491223180) (lf 15906611405) (lf 139104396091565)) (node (node (lf 100615985488019) (lf 1736911) (lf 100615985488019) (lf 100615985488019)) (lf 8855301943827497320592) (lf 15101255893) (lf 67076786634802)) (node (lf 106113677910169) (lf 35738356244535) (lf 140202699579551) (lf 3227913)) (node (lf 127005875364007) (lf 117111747322053) (lf 9076870068535266394278) (lf 3309947))) (node (node (node (lf 112159850864772) (lf 139650191573046) (lf 112159850864772) (lf 112159850864772)) (lf 11879702695) (lf 62128917192781) (lf 62129856897071)) (node (node (lf 3959676955) (lf 15302557796) (lf 3959676955) (lf 3959676955)) (lf 34638307680279) (lf 6241869851) (lf 8389615723)) (node (lf 3615787041520735256611) (lf 96111964126363120197550110) (lf 15101206689) (lf 3227941)) (node (lf 101716168335497) (lf 1468229559387799623) (lf 1049465172316979368) (lf 16107233392))) (node (node (node (lf 2214731785) (lf 12885549120) (lf 2214731785) (lf 2214731785)) (lf 62126769446959) (lf 132505178546321) (lf 8855513644349823500462)) (node (node (lf 50579682574348) (lf 126459138850916) (lf 50579682574348) (lf 50579682574348)) (lf 9076653869361651826838) (lf 8389369933) (lf 16980476124)) (node (lf 6778331173) (lf 140200551866543) (lf 1876069) (lf 3227973)) (node (lf 10994736881380318601250) (lf 13490512009) (lf 15772442795) (lf 15436284006)))) (node (node (node (node (lf 11074084997) (lf 100067101294636) (lf 11074084997) (lf 11074084997)) (lf 103915728511147) (lf 5436448781) (lf 110016824881924623630434348)) (node (node (lf 14161240211) (lf 17047249022) (lf 14161240211) (lf 14161240211)) (lf 106114751766697) (lf 52232641470487) (lf 1085498367919587536)) (node (lf 12819095703) (lf 855787295844221082) (lf 52232909938719) (lf 3187075)) (node (lf 56628540137507) (lf 869299194305118368) (lf 1892455) (lf 3195245))) (node (node (node (lf 92919001325701) (lf 105565330604086) (lf 92919001325701) (lf 92919001325701)) (lf 1433647) (lf 1695823) (lf 130307497500845)) (node (node (lf 6715326495144419672198) (lf 15034081376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 483379) (lf 14430052505) (lf 1859795)) (node (lf 123705863905425) (lf 35738356211759) (lf 9371950412022486253726) (lf 3211535)) (node (lf 1384489) (lf 117111478853765) (lf 9076870067985174806694) (lf 12214919222))) (node (node (node (lf 1216014783430770704) (lf 12482895930) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 12819226795) (lf 53331750363153) (lf 110620845065368920025317422)) (node (node (lf 120407194820755) (lf 17047388286) (lf 120407194820755) (lf 120407194820755)) (lf 34088551858198) (lf 14832853147) (lf 8523833435)) (node (lf 11476983971) (lf 106115691405495) (lf 7181475939) (lf 3326247)) (node (lf 128104984289417) (lf 8486466157489704943750) (lf 7315742819) (lf 11543969836))) (node (node (node (lf 5436088337) (lf 123158187999296) (lf 5436088337) (lf 5436088337)) (lf 35737416605713) (lf 1728595) (lf 1974385)) (node (node (lf 4228128799) (lf 131956831289446) (lf 4228128799) (lf 4228128799)) (lf 101717107875993) (lf 123709890928845) (lf 139104060407996)) (node (lf 125905424130211) (lf 7084410014100092207262) (lf 59930162274341) (lf 3342663)) (node (lf 129204227498147) (lf 876635) (lf 68727060930667) (lf 94569274638376))))) (node (node (node (node (node (lf 1106053) (lf 109962437656616) (lf 1106053) (lf 1106053)) (lf 1053944579064430763) (lf 1925325) (lf 68727060930661)) (node (node (lf 10805715081) (lf 139650862661696) (lf 10805715081) (lf 10805715081)) (lf 62125695639569) (lf 14295916691) (lf 62129789829168)) (node (node (lf 4228112407) (lf 139654889193596) (lf 4228112407) (lf 4228112407)) (lf 105565532782744) (lf 1135030266232520916) (lf 69827176546398)) (node (lf 125905692565637) (lf 4362584096) (lf 130307497681093) (lf 3293515))) (node (node (node (lf 882795696314450053) (lf 11543371820) (lf 882795696314450053) (lf 882795696314450053)) (lf 130303739125901) (lf 14027432133) (lf 139104127639781)) (node (node (lf 152837887868951) (lf 123158724870216) (lf 152837887868951) (lf 152837887868951)) (lf 132503030833297) (lf 47834259308566) (lf 1085497268139327664)) (node (lf 4362346527) (lf 139101174472891) (lf 140202833862875) (lf 3260675)) (node (lf 96218610196643) (lf 1630403) (lf 56631426072614) (lf 3244399))) (node (node (node (lf 110512261177481) (lf 14228570166) (lf 110512261177481) (lf 110512261177481)) (lf 3154468903) (lf 1712335) (lf 9298226494919463764140)) (node (node (lf 10805780631) (lf 16107823216) (lf 10805780631) (lf 10805780631)) (lf 12282388643) (lf 123159665344712) (lf 17114783959)) (node (lf 1008911880453079184) (lf 34638576148527) (lf 53332622835744) (lf 3162391)) (node (lf 22542538801160) (lf 7822338331541218279556) (lf 132506789404841) (lf 1105999))) (node (node (node (lf 1302663) (lf 125356808634426) (lf 1302663) (lf 1302663)) (lf 8781505959783715651750) (lf 123709085556937) (lf 132507192090799)) (node (node (lf 119859250970779) (lf 138552827412566) (lf 119859250970779) (lf 119859250970779)) (lf 105015642742935) (lf 1810525) (lf 2072701)) (node (lf 1351717) (lf 106115691372703) (lf 15504023779) (lf 3309873)) (node (lf 8560118009301034123400) (lf 43985364631620) (lf 7449960491) (lf 13423018056)))) (node (node (node (node (lf 1204359) (lf 117659019165736) (lf 1204359) (lf 1204359)) (lf 26941055131685) (lf 1925315) (lf 68727060930605)) (node (node (lf 14027071633) (lf 1736899) (lf 14027071633) (lf 14027071633)) (lf 91882494649641645491159056) (lf 8043744303020015894674) (lf 132507192107241)) (node (lf 10805829787) (lf 549473243359494170) (lf 53332690034775) (lf 140203773386943)) (node (lf 1026915284316102788) (lf 106115691421873) (lf 130307497435301) (lf 3277139))) (node (node (node (lf 1630343) (lf 123156845821996) (lf 1630343) (lf 1630343)) (lf 130304812884109) (lf 14832738501) (lf 132507057823949)) (node (node (lf 100615985504407) (lf 138551887888456) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607889) (lf 14967038103) (lf 811091)) (node (lf 6509830161) (lf 138551150198956) (lf 140202699612375) (lf 3350935)) (node (lf 127005338443943) (lf 55530505183301) (lf 131407143526567) (lf 3252619))) (node (node (node (lf 1207006484530069517) (lf 126456051843126) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 7449468967) (lf 1712209) (lf 69826572574827)) (node (node (lf 12416393353) (lf 17047347326) (lf 12416393353) (lf 12416393353)) (lf 837769598262853778) (lf 6376104027) (lf 16577650871)) (node (lf 6644080675) (lf 69823216705567) (lf 123710025212065) (lf 3326231)) (node (lf 92919941079177) (lf 56630687899719) (lf 128108474212521) (lf 15033491552))) (node (node (node (lf 1695919) (lf 139650460008506) (lf 1695919) (lf 1695919)) (lf 62125695688749) (lf 132505178579089) (lf 140203773485287)) (node (node (lf 270349) (lf 131956428636256) (lf 270349) (lf 270349)) (lf 9076653869361651925158) (lf 68725987057741) (lf 68727664902236)) (node (lf 6778298403) (lf 105015911309487) (lf 15504007331) (lf 3326271)) (node (lf 32438613270563) (lf 114912455614661) (lf 15906726059) (lf 14362542166)))) (node (node (node (node (lf 1597603) (lf 131952670539816) (lf 1597603) (lf 1597603)) (lf 216197523944275980) (lf 5436448837) (lf 59930162339885)) (node (node (lf 12013723795) (lf 15436636262) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 14832804037) (lf 132507191877809)) (node (lf 10671579287) (lf 105016045559963) (lf 53332690001951) (lf 140203706269886)) (node (lf 30239724216359) (lf 106115557105825) (lf 1044961022799544484) (lf 3318163))) (node (node (node (lf 145140366835721) (lf 138550008840236) (lf 145140366835721) (lf 145140366835721)) (lf 8707709976289488486540) (lf 14832738445) (lf 132507057627309)) (node (node (lf 118208171532435) (lf 14362001487) (lf 118208171532435) (lf 118208171532435)) (lf 8855301943827497287824) (lf 14430150857) (lf 2023651)) (node (lf 123705863954585) (lf 35738356244527) (lf 8265145767599913156766) (lf 3326217)) (node (lf 6715398561535624495238) (lf 125907840344261) (lf 8781695141208057757862) (lf 1245319))) (node (node (node (lf 112161729937549) (lf 105565599039546) (lf 112161729937549) (lf 112161729937549)) (lf 12819243183) (lf 53331750395921) (lf 69826572574767)) (node (node (lf 6107389979) (lf 15436775526) (lf 6107389979) (lf 6107389979)) (lf 30239992635415) (lf 8255168603) (lf 8389615707)) (node (lf 11208532131) (lf 96114251527134608856825886) (lf 1013431976714698912) (lf 3211559)) (node (lf 97318121808009) (lf 127008023060679) (lf 1080992019110232232) (lf 16912539772))) (node (node (node (lf 3288473609) (lf 13893107776) (lf 3288473609) (lf 3288473609)) (lf 35737416605737) (lf 132506252353681) (lf 9372026984762365821102)) (node (node (lf 1302559) (lf 131956697071716) (lf 1302559) (lf 1302559)) (lf 9076653868811560468630) (lf 123709890978005) (lf 16980476092)) (node (lf 6778363941) (lf 140200551866527) (lf 59930162520133) (lf 3342661)) (node (lf 102816082665643) (lf 8560226109437932765320) (lf 1071986469458690218) (lf 16107372656)))) (node (node (node (node (lf 13221568645) (lf 102266124582956) (lf 13221568645) (lf 13221568645)) (lf 130304007577771) (lf 6241755205) (lf 110016824868412175078228012)) (node (node (lf 945853788618670227) (lf 13422420040) (lf 945853788618670227) (lf 945853788618670227)) (lf 97318390276241) (lf 47834326425623) (lf 1085498367919587504)) (node (lf 14966579351) (lf 855787295844155546) (lf 69825364418591) (lf 3195139)) (node (lf 56628540203047) (lf 869299194305052832) (lf 61029808365639) (lf 3244397))) (node (node (node (lf 110511187370117) (lf 13087719478) (lf 110511187370117) (lf 110511187370117)) (lf 3288719403) (lf 663631) (lf 139104127393965)) (node (node (lf 7895918115861830975622) (lf 15302516836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 417827) (lf 15101239497) (lf 1859763)) (node (lf 123708011454617) (lf 35738356211743) (lf 1843297) (lf 3244303)) (node (lf 26940786663461) (lf 125907571875973) (lf 132506789404901) (lf 12483354682))) (node (node (node (lf 1187975) (lf 13893058618) (lf 1187975) (lf 1187975)) (lf 16040452267) (lf 62127843385361) (lf 110621361578709332567638062)) (node (node (lf 120409073901723) (lf 123159664394326) (lf 120409073901723) (lf 120409073901723)) (lf 30239925518358) (lf 14967070931) (lf 8523833403)) (node (lf 12013854883) (lf 106115691405487) (lf 6778806307) (lf 3244331)) (node (lf 6789194545579406164104) (lf 1646665) (lf 8255283307) (lf 12215058486))) (node (node (node (lf 5436219409) (lf 125357211287616) (lf 5436219409) (lf 5436219409)) (lf 62126769446957) (lf 6107619411) (lf 62129856946225)) (node (node (lf 6375612447) (lf 138553901154406) (lf 6375612447) (lf 6375612447)) (lf 106115288604825) (lf 139103322218709) (lf 2089087)) (node (lf 125905692565667) (lf 9371810785588751483038) (lf 59380406698052) (lf 3162443)) (node (lf 129205167038635) (lf 1486246157188972620) (lf 62129722712109) (lf 100066832859176))))) (node (node (node (node (node (lf 1204357) (lf 11274936360) (lf 1204357) (lf 1204357)) (lf 1053944578930204834) (lf 1794255) (lf 62129722662989)) (node (node (lf 11879456905) (lf 13423370312) (lf 11879456905) (lf 11879456905)) (lf 62126769446929) (lf 14698602707) (lf 508967238280806448)) (node (lf 6375596055) (lf 1531963) (lf 1135030266232520908) (lf 69827176546366)) (node (lf 774711505958748292) (lf 35738289045536) (lf 130307766132933) (lf 3342667))) (node (node (node (lf 1122439) (lf 13892943916) (lf 1122439) (lf 1122439)) (lf 103915728511117) (lf 14832771277) (lf 130307900350637)) (node (node (lf 87421443301523) (lf 125357748158536) (lf 87421443301523) (lf 87421443301523)) (lf 106114751733905) (lf 51682885550102) (lf 1007715)) (node (lf 6509830175) (lf 139100906021037) (lf 123710025195679) (lf 3285391)) (node (lf 100616656707747) (lf 1728707) (lf 60480052314150) (lf 3285391))) (node (node (node (lf 110512261243017) (lf 117659958689846) (lf 110512261243017) (lf 110512261243017)) (lf 4228243499) (lf 1695943) (lf 9298240007367613317292)) (node (node (lf 10268893321) (lf 16912449615) (lf 10268893321) (lf 10268893321)) (lf 12282388627) (lf 123159665344664) (lf 17114783927)) (node (lf 1335331) (lf 34638576148511) (lf 53332488618016) (lf 3211543)) (node (lf 26391030841352) (lf 8412634141899923931268) (lf 128108608430249) (lf 1695879))) (node (node (node (lf 1433735) (lf 126456320278586) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 132505178579145) (lf 140203907735783)) (node (node (lf 270363) (lf 139652339056726) (lf 270363) (lf 270363)) (lf 135802505322647) (lf 68725987057755) (lf 68727664902236)) (node (lf 2751766563) (lf 140200686117047) (lf 15772459235) (lf 3326257)) (node (lf 8560118009301034107016) (lf 40136872591368) (lf 4501501009324950700074) (lf 1245263)))) (node (node (node (node (lf 1335431) (lf 123156577386536) (lf 1335431) (lf 1335431)) (lf 59926403964965) (lf 1925339) (lf 62129722466349)) (node (node (lf 14027202705) (lf 14362894422) (lf 14027202705) (lf 14027202705)) (lf 97318524526761) (lf 14832804051) (lf 132507192107217)) (node (lf 10805829783) (lf 549473243359428634) (lf 69825498701915) (lf 140204243271902)) (node (lf 1368103) (lf 106115691421857) (lf 1062977070778040516) (lf 3211615))) (node (node (node (lf 1122313) (lf 125355869110316) (lf 1122313) (lf 1122313)) (lf 6936768500368374268044) (lf 15906480325) (lf 132507057823917)) (node (node (lf 118208171548823) (lf 139651399532616) (lf 118208171548823) (lf 118208171548823)) (lf 7084346957107568115856) (lf 122609976631495) (lf 811059)) (node (lf 6510092321) (lf 138551351550124) (lf 122610245099679) (lf 3178761)) (node (lf 127005875314855) (lf 178125984563269) (lf 131407143297191) (lf 3187075))) (node (node (node (lf 95117487743109) (lf 131953610063926) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 53331750395977) (lf 62129856929839)) (node (node (lf 828750302635278472) (lf 14363033686) (lf 828750302635278472) (lf 828750302635278472)) (lf 409636) (lf 6241869907) (lf 1144050110474928310)) (node (lf 2886000675) (lf 69823216672815) (lf 15101321377) (lf 3277083)) (node (lf 128104447402149) (lf 1468220762757857351) (lf 132506789159081) (lf 15301927012))) (node (node (node (lf 927837191354318982) (lf 13087801408) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416622121) (lf 132506252353737) (lf 140203773485231)) (node (node (lf 761889) (lf 138553498501216) (lf 761889) (lf 761889)) (lf 9076653869361651925142) (lf 6510321741) (lf 8389492828)) (node (lf 3020234789) (lf 105015911309471) (lf 15772442787) (lf 3350935)) (node (lf 58827831877675) (lf 13490512069) (lf 16040943843) (lf 15033630816)))) (node (node (node (node (lf 873787397950718084) (lf 138549740404776) (lf 873787397950718084) (lf 873787397950718084)) (lf 486415151055323172) (lf 6241787981) (lf 68726792233005)) (node (node (lf 14161207443) (lf 16107724912) (lf 14161207443) (lf 14161207443)) (lf 132503030849705) (lf 120960574963908) (lf 132507057856721)) (node (lf 12819095707) (lf 103916399648939) (lf 69825498701855) (lf 1148553160883421374)) (node (lf 56628003282983) (lf 7121298999747529801888) (lf 1062975421309026468) (lf 3342687))) (node (node (node (lf 84122371432581) (lf 139649520484396) (lf 84122371432581) (lf 84122371432581)) (lf 8707709974640019669132) (lf 15906480269) (lf 139104127590605)) (node (node (lf 118209782145171) (lf 14362992726) (lf 118209782145171) (lf 118209782145171)) (lf 1466419) (lf 14430150809) (lf 2023635)) (node (lf 123708011454623) (lf 35738356244511) (lf 9371954918371161129118) (lf 3178765)) (node (lf 8486285992611741450374) (lf 112713432342661) (lf 9076843046387410583718) (lf 11275395112))) (node (node (node (lf 112161729912964) (lf 13087752250) (lf 112161729912964) (lf 112161729912964)) (lf 16040468655) (lf 62127843418129) (lf 69826438324327)) (node (node (lf 1270064576834289691) (lf 16107864176) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 34638307581975) (lf 14967087323) (lf 8389615675)) (node (lf 11476967587) (lf 96114251527134608588390430) (lf 1859683) (lf 3227943)) (node (lf 128104984289445) (lf 7896134315035445444742) (lf 1925227) (lf 17046757502))) (node (node (node (lf 5435957257) (lf 14228652096) (lf 5435957257) (lf 5435957257)) (lf 26941055115281) (lf 8855446076609906966728) (lf 9372026984762097385646)) (node (node (lf 2214846491) (lf 138553766936676) (lf 2214846491) (lf 2214846491)) (lf 106115288719529) (lf 139103322218715) (lf 16980345020)) (node (lf 10773348923201055662114) (lf 140200551833775) (lf 59930162520101) (lf 3211591)) (node (lf 129204361732267) (lf 745549) (lf 1941613) (lf 16912679036)))) (node (node (node (node (lf 11074117765) (lf 105564659515436) (lf 11074117765) (lf 11074117765)) (lf 103915460059301) (lf 7315497029) (lf 132507057873125)) (node (node (lf 1237015) (lf 13893173320) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 52232641372183) (lf 8892402629997261095088)) (node (lf 14966841503) (lf 846779546229620890) (lf 105784551419033653416149022) (lf 3219847)) (node (lf 10846928735012546469922) (lf 869299194036617376) (lf 61029808136231) (lf 3309933))) (node (node (node (lf 110512261111941) (lf 109963377180726) (lf 110512261111941) (lf 110512261111941)) (lf 3288719399) (lf 647239) (lf 9298240007368016167084)) (node (node (lf 7896026205551489900678) (lf 15435874383) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3959873587) (lf 15101239449) (lf 1728691)) (node (lf 123708011454609) (lf 69823350956087) (lf 53332622934096) (lf 3260687)) (node (lf 22542605918217) (lf 125908377247941) (lf 128108608659657) (lf 12886007872))) (node (node (node (lf 1302673) (lf 14228602938) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 62128917192721) (lf 110621361574202983892762670)) (node (node (lf 120409073868947) (lf 125358687682646) (lf 120409073868947) (lf 120409073868947)) (lf 101717107957927) (lf 14967070875) (lf 8255266875)) (node (lf 12013887651) (lf 106115691405471) (lf 7181492323) (lf 3309867)) (node (lf 8560118009301034123428) (lf 44535120453701) (lf 7315742763) (lf 12483493946))) (node (node (node (lf 9731940489) (lf 126456722931776) (lf 9731940489) (lf 9731940489)) (lf 62125695672337) (lf 185823505596499) (lf 62129856716849)) (node (node (lf 2080595991) (lf 139653412798566) (lf 2080595991) (lf 2080595991)) (lf 105565532897448) (lf 139103322218701) (lf 69827243663455)) (node (lf 95119098552453) (lf 1581121) (lf 59380406698020) (lf 3195211)) (node (lf 102816082649251) (lf 1695949) (lf 68726792478821) (lf 102265856147496))))) (node (node (node (node (node (lf 1335429) (lf 13892911144) (lf 1335429) (lf 1335429)) (lf 1053944579064422562) (lf 1925327) (lf 62129722662957)) (node (node (lf 14026940553) (lf 1597519) (lf 14026940553) (lf 14026940553)) (lf 91880723694654925561987088) (lf 14430134419) (lf 62129789599792)) (node (lf 6375858207) (lf 279255615845777434) (lf 1135030266232471756) (lf 69827176415294)) (node (lf 1026915284316102818) (lf 4362469408) (lf 130307766132901) (lf 3178833))) (node (node (node (lf 1237127) (lf 14228488236) (lf 1237127) (lf 1237127)) (lf 130304007577741) (lf 15906513101) (lf 139104127639725)) (node (node (lf 100615582834835) (lf 126457259802696) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607913) (lf 14430134471) (lf 1007699)) (node (lf 53330676293663) (lf 139101174472877) (lf 140202833862871) (lf 3293443)) (node (lf 127004935774371) (lf 1859779) (lf 131407277777123) (lf 3309935))) (node (node (node (lf 7379382255801213173892) (lf 123157516910646) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449468971) (lf 1827023) (lf 1957999)) (node (node (lf 10805780617) (lf 16913129596) (lf 10805780617) (lf 10805780617)) (lf 12550824099) (lf 123159665246360) (lf 16577781975)) (node (lf 2617548835) (lf 69823216705591) (lf 15101321437) (lf 3227927)) (node (lf 26391030824968) (lf 8412670172895966150788) (lf 132506789388489) (lf 1736839))) (node (node (node (lf 1433759) (lf 131953878499386) (lf 1433759) (lf 1433759)) (lf 26941189365801) (lf 132506252353741) (lf 132507192058031)) (node (node (lf 6241394715) (lf 125359358771296) (lf 6241394715) (lf 6241394715)) (lf 135801968320663) (lf 6510321755) (lf 8389607532)) (node (lf 3020202019) (lf 140200686117039) (lf 15369789603) (lf 3244351)) (node (lf 1400875) (lf 43985364631560) (lf 16040960235) (lf 1695896)))) (node (node (node (node (lf 1335443) (lf 125355600674856) (lf 1335443) (lf 1335443)) (lf 26941055082509) (lf 1053962173398220994) (lf 68726792429645)) (node (node (lf 7674638256168252833928) (lf 15033983072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783085) (lf 14295916741) (lf 132507192107185)) (node (lf 12819112095) (lf 549471593488007194) (lf 53332690034719) (lf 140204243271870)) (node (lf 30239321546787) (lf 106115691323553) (lf 1062977070778040484) (lf 3244383))) (node (node (node (lf 40134926016521) (lf 126455380754476) (lf 40134926016521) (lf 40134926016521)) (lf 8707709976289488486564) (lf 13758931085) (lf 139104396091597)) (node (node (lf 118209782161559) (lf 1736783) (lf 118209782161559) (lf 118209782161559)) (lf 8855234388183685070992) (lf 9076798001593970114710) (lf 679987)) (node (lf 53330676293649) (lf 1564735) (lf 140202699612319) (lf 3211529)) (node (lf 127005875298467) (lf 178127595208773) (lf 9076870068535266394310) (lf 3219847))) (node (node (node (lf 112711552868493) (lf 138550679928886) (lf 112711552868493) (lf 112711552868493)) (lf 11879702699) (lf 62127843418185) (lf 69826572574823)) (node (node (lf 1269787) (lf 15034122336) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 8255152219) (lf 8523849851)) (node (lf 3422871587) (lf 69823216672799) (lf 15101305041) (lf 3178789)) (node (lf 97318121824393) (lf 1468229558850879559) (lf 1080992019110461640) (lf 15436144742))) (node (node (node (lf 1187857) (lf 109964048269376) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 123709085524113) (lf 140203773452463)) (node (node (lf 761869) (lf 139653010145376) (lf 761869) (lf 761869)) (lf 9076626847213796245654) (lf 8389402717) (lf 139104127525053)) (node (lf 55528357437477) (lf 140200551866551) (lf 8634112179769926238370) (lf 3178821)) (node (lf 10994736874783114616866) (lf 14027399367) (lf 16040943787) (lf 15302066276)))) (node (node (node (node (lf 9463472261) (lf 139649252048936) (lf 9463472261) (lf 9463472261)) (lf 486415151055273996) (lf 7315529805) (lf 110016382146554406048989228)) (node (node (lf 12013756563) (lf 16913031292) (lf 12013756563) (lf 12013756563)) (lf 132504104607919) (lf 1761367) (lf 132506789224625)) (node (lf 14966579355) (lf 855787295844221098) (lf 69825364451415) (lf 3162371)) (node (lf 56628540153895) (lf 869299194305118384) (lf 1062977070777794724) (lf 3342691))) (node (node (node (lf 92918464454789) (lf 102266795671606) (lf 92918464454789) (lf 92918464454789)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 139104127590573)) (node (node (lf 118209782210711) (lf 15033172047) (lf 118209782210711) (lf 118209782210711)) (lf 450611) (lf 15101255833) (lf 2023603)) (node (lf 106113677861009) (lf 69823350956091) (lf 9371954918370892693662) (lf 3162383)) (node (lf 8486322024707295297670) (lf 125908377215173) (lf 9076870068535266164902) (lf 11543830572))) (node (node (node (lf 385041) (lf 109963645616186) (lf 385041) (lf 385041)) (lf 11745452199) (lf 62128917192777) (lf 69826438291503)) (node (node (lf 102815008776339) (lf 16913170556) (lf 102815008776339) (lf 102815008776339)) (lf 34088551858214) (lf 14832853203) (lf 8523833451)) (node (lf 12013838499) (lf 96114251522628260181950494) (lf 6913040483) (lf 3309863)) (node (lf 128104447385737) (lf 8486430125394151096454) (lf 7449976939) (lf 11275534376))) (node (node (node (lf 3288604689) (lf 117660629778496) (lf 3288604689) (lf 3288604689)) (lf 62125695672361) (lf 8265082710607389065360) (lf 9372022478413690945710)) (node (node (lf 2214846487) (lf 139653278580836) (lf 2214846487) (lf 2214846487)) (lf 106115288719513) (lf 139103053766869) (lf 139104060407996)) (node (lf 95119098552483) (lf 140200551833759) (lf 55531981545509) (lf 3227975)) (node (lf 102815948431523) (lf 876621) (lf 62129722712165) (lf 17046896766)))) (node (node (node (node (lf 13221601413) (lf 13087637548) (lf 13221601413) (lf 13221601413)) (lf 130303739125925) (lf 7315628109) (lf 139104396091627)) (node (node (lf 47832447049751) (lf 14228717640) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766673) (lf 51682885648454) (lf 1085498367919390896)) (node (lf 8191210140627843104918) (lf 855786745484361882) (lf 105785658228184424664121374) (lf 3227907)) (node (lf 10847144907794660253730) (lf 869298094524989600) (lf 60480052543558) (lf 3162479))) (node (node (node (lf 92919001391241) (lf 12214460470) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 778319) (lf 8855504637150434525356)) (node (node (lf 7896026205551422750854) (lf 15436734566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959840803) (lf 14295834777) (lf 135255098540210)) (node (lf 864779649745617040) (lf 69823350956079) (lf 53332622934048) (lf 3293455)) (node (lf 26940786647049) (lf 117111747289221) (lf 128108608659625) (lf 1597575))) (node (node (node (lf 1433745) (lf 117660227125306) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 101553901283135817486237712) (lf 132507192090855)) (node (node (lf 102265185853586) (lf 126458199326806) (lf 102265185853586) (lf 102265185853586)) (lf 105015642841239) (lf 14698569883) (lf 8255135803)) (node (lf 15235113123) (lf 140200686117051) (lf 6913024035) (lf 3178801)) (node (lf 8560081976655523119240) (lf 40136939708425) (lf 7449960547) (lf 12886147136))) (node (node (node (lf 11879456909) (lf 131954281152576) (lf 11879456909) (lf 11879456909)) (lf 35737416572945) (lf 14430150867) (lf 62129722499121)) (node (node (lf 4228112411) (lf 138554572243056) (lf 4228112411) (lf 4228112411)) (lf 105565532897432) (lf 139103053717709) (lf 69827243663423)) (node (lf 125905692598437) (lf 35738356162593) (lf 55531914428452) (lf 3244363)) (node (lf 837765199746654370) (lf 1679555) (lf 59930565189677) (lf 105564391079976))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x127a577c62d02fe165a576c6470d352bae335870e95d3063416b4ae78e321dba572c3530ed31da402c473d8f4a1cf2571c45d05061a1a570c17110592b7e15b8a2095bb136418c4adb90c221ac288885e878f0e841e34ad9865e0e6a56bc32106be0e6a56ac5c10cca1a82569c6610c421a7a568c2fb073d2b3e15b89408b2305fc2b1859093670bb417580ab13652b3605380cc95970cbc564c6470e092b1e1b1836100d92b1622484471082201c45f8713065e2882561c17302da203a560c2b7129126061528980957f1b143884abd86ea0ddc0364abb807e023a55cc1730fdd2ade22484430d412ad6308860b11e52ace22b8688956327444a445078b8e1632281c5070802140a505c03d14152abe36786e8955b158c5454aab854e0e72554c7bb00d92a9e2f78200954b06042c74aa383ee0582550c2a9153f010c0f14a9d88f6142c24f4a9b8d9e1c1a54cc3ad0ede2a5e3d6871700012a56355849e8ee31eac3b84a938e220cbc16b4a91847a1a0a547c1210a892a3602281e28e631eac3984a8b8d8219942d74a898d8215ac35f4a13874a1bd437984d714252a1e31786f0930b0bd44c24a8585320e5a541c43300a12a0624a847f098d29fe36a8a7d89de1ba23c2c78507f529ee0b881c694f317d437b4a77856e0b6a0e8c2ed03a20bca38fc7ab12721c7c0b2800094eb13dc2704a7388b20f9a538c6b90b7129be0b181da94db1aa43754a6b8aba157c4904a698bea1652533c3cb0b45299614f828f00d9246e143891b00b1298e323869e8e731ce402c4a618572251a52fc3cb14bb155c2cf4a5b84e60e1a52cc4bf11b1295e197839c94ab05c449c4a5388be01643c387ad0e6d02a6054809a94a3093c1014a4f835a0baa526c12d070d292e2178594949316ec2c74a4788ae1512522c0b505dd1dfe3bf83fa94870a041c34a41815e0bb251fc32f05d528f605782f905d928ee2df858e94730a9c3514a378182076a51ac5cd0d4528ce0d282ea8f030ef42ca472587f61c943c04a3183260d0c16b4a2f84ae05641034a2d8776164a515c6a50af908d619281fb046928a615c8948944f280c0c081e10b1e164c216801b0785289605782ee9447158c36383d30b7a16d2510c19705ad287e2df81dc943b15f435286e69437065c0e04a198226038250bc1970385285627b8a0683170b041ac8318830f061c003818a942710c42f5840e942313640704a0f826e0a9417d839c86af01641ab87698e7a1e943b44a0d8c061b9a505c18103c12826044806c940f120424a4a058ac60edc2de8592940706041e08592940319844fe49ff8c3e197c34c49fd8c3e1a624fdc65f0ad216ba4fcc0ab00d927de0908382852b0a5403649f58c3a27ce2b2858c93e319940d685b093df0aac14b806c8ef7022412a806c8e331c643bd83fa93db193c288870893d7155c2be491992320b5a38dc7af0e3527a622e868893cf0f642e283d493cb0c6426e871493c71b3c37349e18bae177c2bd4535822e137429a49df87ca01d41f149dd8db60c224edc6a90e0d276633482950d41275e1a382d893ab04ec1cf49d38caa1c0a4e8c6a90dd1270e0f989c2939f138c24a49cd84ba078a4e5c3b70b1927263278680938f0f4c25749c58efa0fea4e1c36b062d27061b8837300d9263643d862910fd1cae3a583fb0e561e121adc35b131926fe2888706937b0dbc17649bb83520dac17441f18426085c2ee81f093730d9c1b4806c936f078c0a981e4936b0d6417649b3835201b24d8c29d02fe07924d7c17903c126b62b1858c935718dc2c749a98c52163a4d3c4e30de1269614e86310d45268e216842b0de126860d681e0933f1994387499d8d9e1844373499b865e0c7a4ccc6d50dd1265e1db8592932b06940ed49938aae15fa4c8c365131f1b14387498d86ba01b24c2c1a9130a0d844c5c6b705e126260d282c305d1261e129810f00d926161b082e893070a4c0d481e293030a4c036497f83ca078c0a9818892fb0d7c18c497b87a616d24bcc97905320a7443f4979903a0a9c41849778c6e1bca4bac17f0b96077a445c88b002925ce3e388b100d925c6241809a90ab21543dd801492df200c45285c911511d0e3d6874292db045c070496b868e1c1a4b4c6510c92259e02c83fb0e721ebc3be49658d72123c2c94963867a0e024b0c12d0a7d257e2b185bf0b61257608980910171256e08a84e092b3065c2d049578bea1b9a492c3651249255615381310739254e2d086ad05b5254604381de929f1de43a0c0590e561d024a6c4ef0a7d252e0b182cc929305b4166494782e60b324a2c159036d249617d8369054e01b401f892492870adc16b494182e20b3249fc2370466055410340e786161ba40738382927b122435f493b8b920aa40f280870d451c8600087210e3d24e615c82cc926f0adc1664935890a12ba499c36506de0ca2498c32f125f04b41c1492d80ba017c1bc492b8aae05cc2be492989f61bc2493c2fb026e00fc066492583c607940a981b69247106c490c3fb0f0a1ca6000872b0e51247e36a86e6923b0164144891b8e6e1eb43af49198336066448bc0590e721c7638e871b000124562e181ad03c5102e20580149227065c2d089118d5a0b5a487c19b0ca21682486c09f0a260cec485c4a10d5e0b62484c45109da1512483c4e70a1614fa482c27b0701) (ReplayFast.packedGroup 6 0x2f0e0c685a0978320c4314882c977f09dc140881c977b0d3c1a68738977704ac2a24b758d122dd422e873897730ae41854bb7887611043434bb58c6e23ca5d9c3a5074e1afa5d8c43b087e150a5d7c26d06660e025d6c6370ded03ee07c80fb0e0d2eae220843f0e052e6636d851517312dd6344868308a22dd25d4c6db0692194c3824ba5900e2e925d3c6050efd2e96004801300221e625d1c33716fd2e3e1938b8e9743193c3814b9f8896150a5cec5f70ab215f25cdc64b0bee1a0a5ccc34b0e0d141e1d98506972f0ecc2de858c972b033c28484e09727188c37b4889801222225c8c683065e191c3874b8f873e0e641b18a6496b321cc5ac4ae182da2b825c6c3c90c8e16ba5c5c33f06821c9a38cc45f0e321e1a5c4c6db066e26fa5c3c16f0af92e162f3867097072104009800900221ec204ac0950d7d2e0636d89be96ff1b6c5b74b7d937e21125bdc5af0b6a097c3394b7984aa19c25bbc459089a2d7a5bac64b0f052dce2b186890d0e17d4323858d0b5e0ea45b8c3c907c52dbe327870496db1c9c3bb83ce96d7065c5b4c5570b452d360048b4c96cf0c9c37a4b65822a04742704b63864e2d8631886f896bf143428a896694e329c4257421784ea012410b4b5d904a20c43178b5180122d425adc0110f492d66009801100121eba5abc02f122d2d562f180590f4e19625a9c45112cd1d762f181ef80021d740f74b518022004c3cb4b4f84e60e025a6c01300222152444c01311111e463c8851c83d307a448b4b4b84ee1a225a4c43d129e0f425a3c27b0d112d162c9858f085a0f0a157c05d055d2d0e360866b0b5d2d06473816b167f22dc48b4b3d84e217e44b34b3b8cd615a42f9476d8eda245a59cc29b051a2c2a59bc2c103ee05dc0d281610d660bbc17580ab06d601b401f829b03b52c1e05380a5019a26ec01f806c93cf0d6419082f7138a0e541478a65015625124e2c29905f60e524a2c2c105d20bb4364831703ee06d2492c2c9160e004227cc5650d7d118e160836f063d10de16482c7081101060208471011d088e1d8846309f210da10fc223043e008a44cc2bb0e41225e160836f062d225601b808e91271adc18c447d8a1a14443c2872508fa1ca42ad86b0814b0b2424180a501ae026a448c6ed0dce13a427886d10efd223e06684b5017d223635e84948b6f0adc16c45b38b661acc2db488b81ba1022444c0110f8d221e35e82c7110b0e8424a486d803e01423a7ca970e421d3c3bf860f02e920ee1b38924802b1f4400a481f8f96207a400c7d310011f863d987e08f631ee43d847af8f7a1eba3e3c7c711151eb63e487ac8f571f3c3d547a58f9a1e923cfc7d50f3d1e663da87988f2f1edc3cb47938f821e4a3e2c44513cd103e3e2840e8edb1f0c3b643a380560e8a3dfc02912890f6622283d887ab11141ea43d7888a0f5a3c5c7c50f150f4621e83d0879f10f41e743cd887a0f32207c7bf081d004e009840e8013002420740118022103a00ac8950029207e44780149003225c00a47e18fc200523d8c83b00291ebe43680148f5b223400a47ab912600523d2c89100291e7e44c80148f33200400a4797903e00523c9c88500291e2e44480148edb221c00a4409881200521d1c3a300290e961d2801487ff0ffc00a43a1874200521d3c3a700291dae3b6876a8ecb1db43b247598eda1d623a5c76d0e951cce3b6873287f71e4c1fd40598f260162000c79300011c8e3d287228eab1eac3aa47518f561d423a3c7ab0e8d1dde3d587768f071ebc4e2473f8f5e1e6239bc7ad0e6d1cee3d6879e8dc31ec437045618f2e158223ec78b08f90fee3c183fa80b31cfc02c47378e6e0162393c73b00b1000639380008e471c8c00049b385f226ca513c009144d1df6220877c966b0b0418c495585f62552550c5cd154116462df859094eb120453a42358c4e08d24f3c3a313cd270e16089c293770b044dd49d7857a275a4d8c5c91361260e17a89828cb7110432d445f8876117a32cc4410cb11976220865c8a4310fc290451d887e147228fc43f0a3d118621d846096670dbc593477b88921dea1e1c3a10785011e012804688ef110c23b4475888611d205dc027017502fe01380be8173009c05c40bd804e02f24a2c257128906d601481b48ce3112433841b3805206ca0dbc029036d122e1d2848a878b0e841e24673889219ca33ac4490ce915be1d3856e8a73111c29c4533888e14ca29bc4470a6d0f661d183d887ab0e8c1ea4677889219da1ebc3a307ad2a9e12d8aa68a6b111c29a495d804e2572598c64f165f155c2d04b2d895e22d2595c36507392ca636383d30b5d1cf639e80588e37000438d8744964f1b1438a47698e0a1a0c13787030d06041c14183518ed20d42592c6b30b292c8e01b81da9643191c2d049878a121c52044c089130d2c7e2b38160963b1ab42be4b1b8d9e1baa58cc0b505d91c5e00081750e2e1eb43a74b1785460a440364b1583ee0c5a0fcc1f902c11df61fd86590efa1ebc3d04b138d9602dc1764b1189aa1c42587c431086608ca586c027004a0332585caa900da0b04013802905d12aa642d8aa896130b04583c1fb062d2c16330870e96071f5c0b887ee96031094218869e95ff05c44794afd8c5a165a57dc15b0d7d2be6070831895ef0d7c3894af58a36145c4b34af38a1214f2578c53d07ba)) (q (ReplayFast.packedGroup 6 0x19844c84cef82e20f6c2b982cd0afa15fc676c2bb19d7107454c4ce989de3392673c60313c533964e882cc99c719bc1b3870e8447217411184bf0fb9268617c89a095db2bb42d049a585f224524cfc41d0759088e4d2899f04460b342be82bb0e4221743ee85f510b212f4430812d0706316c27184ef0de221a262dc23f0a8a14fc03d81070e4d267e42b899f10ba316c5268861097a1f72670c7550e4d316e42e816b00021c743ee876318b601ec03983e70796334625a885e98b7088c5fa885d02d6216439c8cd70246316c0838c611929316e1c181230252245c5fac241047a16824cfc1710ffa05ac0b1885910ca269413287210e3a1f744cf8383024604a439c8271047a219c4a185c3106e06b417c81dc933f21943fe899f0d821b24668886a933f08fc19787dd04ca058c42c8855106e0cf419d886b0e4e0a144cf886690ab06b417c82f105d6076c05382c3007221524d2ca4d10c215de3ee84bd10b9156e2fa86f0844b0ad415b8837035a1b2417c82ea84471ab42ad89a50446215c2b982cd0aee1c7439783e9006204a403983868447155c43282230b8a15cc3fe42238aae2194356822510ce088c430812d0ae61ff41c18387059a0cbc13281630fba01140f282f9106e0cf443589ff8d82267a2b9c6ad1281088e112886708da088a112c9a50aae21942ac86ad0aaa21645fa82cd0f46058c0b885750fba1ff43408689008a191c1208265050a2ca4393865d03be217c28d8c5a844715cc434855710ca216c670822313fe2d32111c57310d20df431784fd0d461be41948225044533862b9886906fa13d467086310de1338627a83290de9269642e87dd134a12fc42b49a590ba1f744d28457192b12f443045738d4a1b9c2b98c94934b219c22589a4992b1ab41668575192926962ab88650d4a1ab4166817102e615d43fe881b0b862694373886899bf05ac38e4cdd859a1ab42bf4cd782e2335a66dc2cd19b305ac3904cd782e60a2266ac5bb1359334e0e583f299a30cf441b4ccf8ac618b40bf858e999b01cc03a868899970d943628399072e32443bd4aad8b762ab264acc950dcd332633286c10e1a04743874cc787961c840a585a2998b01d403885428447088c42e4cc397f2127a59ec29d0d351d7e19c833b0e821cdc3af8b3d09ca13ac64387850512330636886010dcd2cf639b875f0dd21bb436886d3167a259c30a8288997f04841ce4cbd8caa259a65dc285167b182459e4cb9879612923c6c78d0a3d32de27284eb0f0532d60c9818f122d32ce150862d0b1a163c351818308460f0a651c2b719460e02658c5630ace06da657c6cf14f932b62728cab8da61ba2654c4eb194f18243764ca58dd21b9c20f84e50efd328e16b81bb059932860908394993f0e041c38c2b067204bc4b34c9d84fe326e09783869933046c05f4c978a26142c4b34c958d4a15ea649cb1d059932460888710991f1a943724c8d8bfa1dfa645c5171741322619f834112cd32162fc8c84990f09c459e8967190b1b443734c838ca6192c4b34c8188ae31da63fc457139131f60c685a498f722645c54c6598ca206a63cc6510d0d31de1e583e698eb1d1c0504c7382e20702638c64f14b931be3278a5e98db138c3744c6b8e7a1d240504c698a22144c1ab4c67875215ea632c17b03062152631c5670b26163c31a83c298c3115c2a14c5f96de1a942cf4b75870a1c244df8127025e194c32586d912ce2dd45a9841f0a7931762848542989331242c64c578dae315a62dc18d035a20dc19e89db05ad2e9e2fb8ba698b3193c5b787090dae2d7a62bc6d912cd31561d583e298a700b41f34c518ad21afa627c6d90e052d4e22e8b52989b1aac2cf4c4b82e227aa590cb210e1d312601083c2988f0f2c2cf4c4588ae1a1a621c4f70de93106288853c987f1bcc30f8c2f0de930f63538c0e9877206c193885d18731bcc37a8627185f216c27b8c2e986f18a43794c358856165a619c17b0306102a618c5630b6930be27f8b4c8b1712542c586f6935317244d44c2d81c20c7a615c33b1853049c1c14c2785b60b5c39181030e92028a612c25d04be1c3a611c7750799308612b8c20962b0b1c58a4c2182b2080214ac2a90529307e15b833d05b126d616089b4983b0f343bb877e929f16842cf8195129e0f3260dc093017d3066354870493f30bdc56382eb05da06c44fc4c058bfe301260bc47b1241305616182c50741304e3bf85190e4d3046336870e981f14443814b8d893e2e343814c0d84be06ca605c5df0d6125a6344868308ba11444b44c09868a0d0c3934c07865e1c4a602c559170d300e07b81050a7d03d619a80f5070530061258241038103d607a830a97ff19743434bfd84821df25fdc5590af528c615e8a3097f31aac2d14bf78efe2fd62ad872097e709b419f838097e317045f7c6c90ad606bc2d84bed849a259a5f5c73917d3059438e4be7857a28825f2c3470e091e7630b83fb0f392f8e0a586b097c3158c2de858e97bf121435f49c78d8e271a5eec5670b292f6e0e3814703892f6620e868897af0d1416c4bd58f4219725e9c8c700260024008880097a30cdc5e7c281070122264588888979b18a43784b5b978e2d6a5e5cb590c5e21fa5e4c6310c762f125e3c6290c6a2f1646180130012004400a4b5b91e622ec317801300122d6a5dac6311769) (ReplayFast.packedGroup 6 0x98433a4dcf9a82356c0364dcd88ae1a026e5c17111e1372612a86729b8f00cc54b872c8e371c6c0504aa3834e2a8a6e2c233045a17d40b1857c95ff2bfc409478182f618e43c04dc3901a0a044754dc18d9e26fa5becb7d108d36fe37984310de929ce0178a729b7b0d1c16b4dbb89ee13fc5c14c7b870e0e0c166827f18f536e61af83169b6f0f044464db58d42109c34d4db385720c3c166820d0dcd36c639086150efd36be30f86f89b5b1c1c12687029b5701643d34da9873e0e6415589b89b4f18742c74da58bd60c5a6d1c61f1705368630f86f29b3f3504175816104b20dea6cec1650e41366e315861d17a536662ab8b869b2f0bdc1764d958c7216526c9c9db14412a8e163856b02ee2a8a6c8c0af0fe9363e334869a9b1b18cc3108bd29b1707ec310865f0be536262f5831e9b0f1ae42c64d0189ee1bc2583c00b160d289e0068a2699231b146484645888a11242d9463d8c7a100c322447d887e11f25bac51116e91da65d58768990f0a146434bb7887634024b4cbb712d1142e23d850a9a1734346854c5b9762316a5bbc43f16ed31a621f8c68990711046414b5388762d4a64bc43f192d304e21f8c1295eb10fc57a4b0785f22c1a5afc43f16bd25ee17a897a983b10fc60e4d078016341a667c5bb199d318e0038c6299171b646454b379192259a513c2f9166d282e5058a26931716fc4c5404785ea011a6afc26f18f132461bb8c90910f0b244434d178536345a6a6c6b71abd00f62e5803c9a4f172c6934a498ac629225cbc563172d141e31585068153121c0544b5d978e2d72522c6cb148933563658d4c979318a466a4bc78c4e2f225e0c623178d2ed65da8bc0968715a45a14b51904a2d425a6c85b16990fc601583f090db10bc43647c580561f121ecc02b07b10f5e01583d69b0b0e041c38333025e1c9a6bcc8cb001235e26c1c1590369360631386f29aff0f2c6bec45707c5108621080f097d32fa41664d7b82ca09fc48b4d799196004c008879e9a0319fc6804d77863e044c6164d758796313662684a29ae71acc2c74d7186460c6450886f69adf06b43648c309adb0a946814d6b8c6e08da591c2a5164535a61ac82c105d5345e0be8b22962717d4633497b8b8a1b240d683d312f616d41528293162525ee0d685c51a2e25ea60ec5110a1a3072505c5cb1415345e35d86b3035a171468b4d678b9616324f9c3b70b9627ca6b2c3c10b2a1bdc2b284f709fe0022618c5bf1861358e31186f29ac30cbc5c04d5f8d7a0b842574b138d762c4a023c98303520a4c023801903b90f5601583d4808f017c023898296272b1c589806c9abb021402381e09ab70b040d4836b05d535662888c6097872f0c1754d5782e6355630389ea950b0c9c5424d53854a00dc0f24d518c9e2f7a6a7c56b034e16c26a6c487016a12ba6a5c459025e15126a4c4590a85351e2ab8a669a8b0eac4904d438a2226fc353849e9a830bbc08c82ea9a7f1b3c3814d3d86de1c3a2f2c64903da179269dc01b03b534e6387870d023a14ca69bc02700520bba158c1dd010a0ac269ac1dd0032078a699c29b006e34c60be81e494670b0c5194d2f8d721252696cbf9094500f601e83bb07e534ae0b3872099ff024467f4d179a2e0bac0f18043158d34a619f86570e09349e01e8d2583020792342c6470d09348e27186f49a4310b41e34d1f90ee09ec4144d1d90ea09ec4134d1b90fa09ec4174d1985860b143d74d17804a00a40f14d1586b20e5a689c3671a2319a43874d0f8c0627aa683c2c5158e341c0364d0d8892111c3864d0b80da26e4648839c9a13179c33b4d0781620bb2682c04503c9340e02181e49a032d4c33e85e486ff04bc1bf8309029208ec48b4cff822602ea67ec5690cbe16e267dc2c3035e0bba67cc2c3074502160ee808503c1325604880e0948b0b14522498b8ac606040bc83a30b690fc61f883d485d3262c1744bdf879614442cf86a50e0528260858a0894971b0c5ef4435886a292a61cc013187130ee0b687fa98730044004840f05962eca5fbc6d10bfa1b9a578c1731925216615b894690ab139c286853e8f7706340ed457788ae14f2112c55917ed088e67c8869044a138c11188530f7615dc16647bb99f221a411284e30d5a1eec2ad857c8f7733e443484e30446214c2bbc17316ce206a112c7dd192a088c429885b0f7630ec41b885910ca06b436482f10aee00fc5638225129621522bbc7bb10b6088c4298c95187620dc42c8865035a1b24178857710c20bec42e84bf10ae24540ed886702c6115c52382cd0a7a04841128cfb06ca2b6a178c2fb054a0a4c563806d01560bc242cc22310a6217467c886910b230e440d48598aee218442e885902e627ac4c982cd083a17fc35782bb15321c84578877e9877088c4298cf910d20adc1668173187530e61938c3899f702bc0664cf9992a15dc43084ef0372216437686e913a21b4c2fe8611059a33de0b5874e99c71b046714cab89d232aa646c2cd0d520aec4e887210dce13a42788c8c99eb05cc679c61119d30b34668c6a90dcd275617d83270532275264ac7dd0ffa05c442e8cd110d233a464a4cef89ce143429e4cd18ae633bc42b885d02e2088c4298859097a2184166857d0afe1abc15d85f507561c843798327103630143bf84e715e33344285c50b15e127e636489f899e3))) (q (q (ReplayFast.packedGroup 6 0x375445c4ac5958a21cc4638323064e389442d4945958a21cc463894510b6388c1938e2594522092701c445088e380a711ce230fce1b1446586c9117e1b2c45a894510b62b1443982f704ce193c36d8b7f181e0cbc45c813b0731388e3f38d0d1196251442d8dd51172099c21c82b9059a22c40b284b50e3a22d45d48b990e721444710c45d1c3b04ac2a14945958a21cc463840500d601a4203835906460b0418c8317128a386e100800f01c125165628873118e0d6416083230632101403480e1158a21cc46382c106b20c8c18c81b900d602444a282f70fcd2b1656288411c3a386a70fc4450892057c0ac85b89c3b0cbc70b88cb04ce0a041c3812906820cfc21c8b8b0e7222645f44ce199c2068270dcbcf04cd38661408a4c9c2f111c2248b269c2b0af416b4ac5859e06e415b8e15158a232a70ac2670502258a709c6a7174138466558e099b3a1dfa6fdc44500d6112435d82c7036616e26fac159036537b60b2860909a224826edc09d0949375625e88b096af111c2248dfa9187029c177426796ae099c461844308921a62520c6cb14812d5e5ab88c71baa099c6fa4dd59bb62d5c4638dd51bda210445c8e09064a216c706c331125d38265ab88c704ce1bca6f6c8c71bda248c3f34ded880e10141fe88b91bda232c7048b4d1c1a0c9413384e30ded383645c88b50a222582705c07b12cd382621c837f85722e6449c83370db60e041bf83829bab376c4618dd5104937ce01987310e4d375645c8439080a101c22383fd089237544208df3117605cc16689390d522c745a686130bfe2ccc46588990efe14343838b8b193709e464d4df388721724403816d129209cc52d8381038204bc09382491be5375615b8937129205cc7084b579bb6375441288c30872382467a88cb117617242e38807113a2fcc0b6894904e60aec1c081c706822d5a6eacddb1c1a382c6ea4e11917617244034e0b9162382446589e30a760824655841f0d9e230c21c8e11059a22643c7877f0bae382c382870306821472708c41f118610e43f384b5116a382c707cdef0f3937566ed8dd51c1b382455788ca958b37645624e0b8bb2175c2fe88bb0b8e16ec44e8c47117d382613388c30886111c224869f0e2637861328de09c0f04bc3a04ddb84ce230c221844910e6376c40382a70d3d380e05784ae9beb24a44584ddb9bb6210443982671186110c224869f1bea065c45f85bb159e22ea6dec2bd1b7937fe24d85a29bef05c46464df5854220941328deb82da07026f3c445088e112451082d705b222fc0c6809d14e1376e43987e70886111c6ed813b1bce154c46584e31bd62abc4634ddb9bd6376c4634deb9186110c13384490d3e0a844128405080e0ff45148b4d1bcb0c8c3794ddb9bce232c602ccaf1171248e25a88b084eb0d641cc4267918610142fa892303723794133862d178216ec41288c704ea21cc4f186e7119637f46ed427584e637d2133cde51246230c45d826710e63014412816f04e9301649188bb118617d42028bc71b1a2ade0b88a1c84eb22ec2fa8445089209cc4f588bf03822e1c0c685550b721b043648dea84cf22ec4618de5124617d42028407156e2d746ff8de71196366445f85c1116237dc0b7889d11621b242228449117230145c385810aaa1aac1d585b9031a07040e1826704ea0f7c5af87e7093e12d445a4dff917606e44208dff119637ac7018e059bee22c2701c16f088a111c22488b913d622fc2e08b870b0222742aa86ad0d4a1aac2dc8e031162063445a82db08fe02742574deb919621040b78deb0b821b1c44e88b5170e160435286ab116237dc45c8e038a2226fc250849f05aa0f7c0e14deb82de37aa6ffcd0d0d82376a55bc5f51246231c55b8e011bb2232a6fbc4bd0fcd2ade55b88ba9bb721046ed8ac5057a216a6f3c447089237da6f2c923118637946f388bb0bea110c22486a104ca0a84412816f1c0637fc45f4e03917620940b78645031a07026ffc9eb1175379e4918de5117606e42fa88c3088a10140358de7178e363470188cb189622fc54586450ad637fc0d94e03918610144918de7178e3634700c5f513c5379e0dc8de69bcb248c0dc85f51186101403580610c5a2f044638de513c6232c6ed891f10b537ce15d89169bc705c40e14ab7989622fa491c8c3156e18b445d8405178e363440385f51be6378c45f8557087227ac373816b0da61b442bd89230dd937ce4618ab7080a2f1c6c685f51be637fe3738dfd8d9e37b44654df786ca1c4a6f9c449031a111c4208df3128537be3c2816b0e512ade55b88069bd727ac45f4ddd84f2259a55bc8251186110c2248ab710e60a9c6ee86a11176170c6f54ab7918637bc2fa8405080e37f445d8b5b1b3617246fb8ab69bfb20942fa8dfd119634343608dea9bfb05cc4f588bf0b8606b455b884104ca258a6f5cdeb117d37e615b833d05ad37be41288c31bde37e26fdc32f0e2937e620383fd0c86231c2e485f51bba2adc4398df784ca37d62238449070237ce4f1832f1be31c4c4654def9186378c45f8405080e37ac5ad4ded8d8a34326f5c5f5125537a649b88409bcf01ac0308de58886112415686a09bc7170c3224de1865e0e026efc44708921c4a6eec5c9054e2ada6edc44708922bda6ecc6c11a1929c63638a709baf154c6eac4ef1171374e0c68d689ba3) (ReplayFast.packedGroup 6 0x1aec35e82c70b7212bc10088bf180a22d222ac061118e0c8c202806908aa099c03088c70646201c0358407173622d464086450b8a387c44e8201138a27540908d591171320603088c7064610140358069080e22fc70d8c0584ce193c03088c7100e27144ea8121117227b42888c0f10aa0d3c1a685430dae2d4a5cdc445080a01a422384af090e03825abc40500d2325403088c70646201c035840706320c6c1638201018627124bac7e700c2231c1fe88411be20af440382670b6e02745cd8327059a20940b98975117622c4016804516ae227445f84bd096a22e464088b49737027440382fb12ea031c1cc4975900e0bec6f884470892033409d88b9116212d445a87131702232a159c3fd10820634159844310b50ace1fe87e712ea21040c6894312460aca4bac061118e0c8c20280690636115618b82c901c10ace45a8061118e11242238af7119621041a6834f04ce0c8c1be8807056610e420387bf18422d5c10489c513aa22ec09088b90a2221542a1845d16a6246c5cd4443857a37c416b43fd84ce385c465880705ea0ff445f864f088606342d085a50d4a2e843f3880705ea0ff445f8e171196115445a8511079622e4260889c88ab111422380af1a9a365a221c2671c2e232c40382f507fa22fc3278a33088a01ac20384431ad20ba41758207013a1af4162878b002e22ec01e889d0fce380c6ba88b4802f0184463880704ce155c6ab8825053205f41938dc5002e076a1fec807088a11240d682eb0d7616e2030ce05117222c44ba88cb04ce115443986e3100e1014030844707fa112428284ef14fe216c7158b330d6a210449b86ed02c617d43058495104a21b414c8321046d2d5e40384450892158c2df85ae92eb22c44ba88b5096230124bac6cf04ce329c45f8b570d9e201c22284490ac616fc2d789751082331c4ab8d72998f058c49b4ca7994e2274133864f0d9e303c25d88b8994f099c32786cf08aa21cc40383cb1aea16945b7809d031a0b54197884105ea0ba2403c2b3100d301e185838101ea1ba42688c8692eb0acc40381ad0c891156133845510b61b544ba8b57941a22ea596c16b122d25d64ba88bf0566201c22284490b7e158c32285af031a06b436088411bf2232a4bac97508aa216c36a844708921b9c3748c0716592d361e5849e965b115442d82b90daa099c07a843906160e042688cba92eb115442d82671746232a22ac45511962cb419e8341067e21044658b4d117e278c46582670c1217e44ba86cf04ce10e45d083870dd2132c65d4975919610e40908975117204bc4b384e5155d2cb622a88cb0d9e099c159880716de22fc5a6884113c6250c301818d165a22ea5a6c2670566201c22281ad0d9230c467388ba965b16fc32249759196110c223855312c7138c557445584ce11242238b331082115413d882504e20a1413282b7087224dc4a2833b16ae1ce439386c10d8622d44b182db028e1c724b1c8bf10820acc403806b05aa331c38e87e7113a05140b58045036e25d445d494588720e0c2db894301ee15860a3891688ab0e041c38339067604a41338c8508721d0465580ed194e1e12159c26700d206e41598b4d10821154439828105fa2f3c1c389630242232c5ab87e70d821b0c45f80bf032e38b40664455928a099c5a68841056e115464282cd12920594412832110b637a4278899888ab251422a885b0daa37b222acb4d10820adc4a28267165a0cbc1af8a2105ae379c2db88cb116a027c36787070e0a145c24c864b0d622d34420818f128a099c21c87210e5232d43bf82830ac2183c22a8688965b0c144a28267169a210471181b9088a111c18c88930d7a37ec71588bf1196065c32786cf05b61c0c2d2809d093a2cb25a6c267169a21cc14089451bfa110c22383870dd204842718dd6969b25146fe8e23169a062c42d8ded8572099c4a286e70c1217e416681651bd3251421c8cab12412d365a6882504ce251421c832110b60ae46f486090bf238441664de98dce25125a6c2671c4e2512159ce231bd237b416482b3065e0c62159c94504ce37a46f682b310e6388c164897d11962abc3678b4d0c12321421c8707099638de3bf8e299b3a382644c82cc9bdb25141338b4d0c12321421c885b0daa1ba415c8e29059a134470442b3928a099c5a6860b104a17d46f4800f037219e40358061080e0df41598ded10b6081c1178e3182c624e26f6c26705020e041978de91c460b2418c4b4d928a099c6f48e23080a101c1fe86e713c61b544658b4d05920c644be832f179e21ca6f4c267128a101420383fd190a37b45a68de9104a0c844398cab05022f3c1c380f9025238c471ac6091c6713c43764e3188721dfc4b38d9d049207026f6c267128a321421c86d5057238a44cc86e71bda0b32715c407080a0ff45a6844708920d7c38a4e23880a0ff42038e2b169a1f9c13389450872111c2248c851956388c4658b3310820adc1668d9d1c5f2244304877e9c47251455784ef1c4538b601681c49bd32514133860b1bd138ae2028069060a038a714c9450daa099c15c8db3061e0c2c64282cd029209140f74de9928a111c224816d13c6232c5998de89c4f182c3734a71888a111c2248a709be3111c224832f068e37c2562c4bf116125164a28841118e0adc56286f3159e22ec31b89491049389645a85111c47)) (q (ReplayFast.packedGroup 6 0x24e45d78a4d066a35ea2c5ce85025a1014521822310ce218c5e4848f0b153a2619b892e96c31b241608b60885710ac7404b619d12205c09688d914b6290c745883516c22402744ce890dea3a2e27b84ff091a314435f840f0012004c00883a69047208c0968c7b1486058c0b88a0910622ed45244e89915e20240968c7b14b605c4413897711a13a1e4718b8910d13a16457837f10b933ee3648cfa9d07063413281c09d032f2431483c30042292272fc45704e2397a73fc2f9035a1b242e185b50d760bbc6a080c5122939f66d6877d0e0533563148a48890f121c05a809b0a6a33522c5cbc90c52124c2c58a489c5b15ac7164019803200841f94e7b8e6200c273cc3e513be00c272ece5d0e21376635d81ad1c36376273bc4b5101139d627f8e469ce731b424a4e71864e25da737c36505ee2c1c5854e478012004c7234e6d896a21d2735c7ed1cd312d44674e179c2e0b32733cb4907c53996271853e9c9b112c1f14cf98c523932044c2f9035a02246188cf905dd398e25a88d89cc30be40d682e89cbf2d241f34ad588e22b52178c1ad05e13976298806c9cb70aac3514e59835a0bc40f14e578782060c2ca4e55826e04c40364e53815e26d259ec5c316793946295870c9c9f059c38e4e4d8ac616ec5e48b290d321a6c4d18e4b811a11da724c32f070526ae0bf89aa9c8f00443f04e45867209c41c047a58012004400987a49c8707ec59d4e4180021e9a71fc82b0c4e362a48ac295122938f633787c49c771a645ddc08d0d350fae556862917920f541f58bba9c7318dc2ca4e2d835e16d2715cd37117222724d7c1a5135d389627c8d4c9c4734dc45c82eb05da06c4055806c9c3f0a04622408980720be40d682e905de37f404480cc9c3716fc5054bfd8bae2ff270bc17111a11f162dc87c50b6138462e186650b65381633585690b71380e31185949bfb1aec0d685b51a6a33e26fdc6471a7937c61f684949bdb16fc2b18a031bb21afa6f4c4ff1b15379e2718a469bbf0dbc16082f29bb306b467c8c309baf06a40364dd59a9a164a6e7c4ff1b8b13dc6bc4cf9858a33e206fc09701bd36a6004801100261eb26c5c0110012004c40f49cf939e26626b2c00903093566511802907a616f42b18485090e0e9444483bb172e109c2c9801907e535361e083bd081e343600880130741341e33289909997004400980090f55329e27f8c818c6a1bc261cc66b132130162b386be97970ef431c8596937b0b044de4b9b9736234a5ddc6650b821a625cdc8cd11aa0f4c5564b8f80261e4a5bfc2c10d7d2d5e43f861f17952ce631784650d312c5e45c87110e1e14c4334806c9617332c4c84b07804e00a41744af7858a1f1a563c56302fe164a562c18d157b0cbc1744a718a5624d2532c09709c128f60a981b2944f19942d84a1389fe2d62504cac315c21fe24fcc6b9092216524f7c2c9103d279e62d8382802f005c6e7497b802e25ea4c0c0171301275e00b8da893ab005c50449c1802e3592178c01705e126e600b8c389367005c6834975802e27e214ac0170529251600b8b8e8013005c0044011802e0042492c0171249248e00b8b069233005c53248cb802e2ce2463c017144d004e00b8012917f005c4f348bb802e2b1a044c017011122e600b8abc916b005c4e048b1802e26e244ec017136521ce00b8b0a90b7005c58b4841802e284a41dc01713dd0d6e00b835a904b005c41d406d802e01b2403c5630c5a272a3f3c2c715111e2e00b8add002200242078bb28c8b262c50f458780360f1222ac5bf0ac6262c5058d5c8893021c04681e2888f15a46c54445976a20cc31688fe8887237431b8828887314fc20a8542880b0cdc1c143fd813a099e16082ee81c70c9437b4061864a1bca00bc01700c222c2034c3250de9018625f87e6802f01a442d801710e6018446388b1113a038c37a826700c2231c192882504f629341fe40e380c2231c13384e309f622e40968a4680d31014197801710e601a419b80e31081101e1d48d7e880b22c400b8873070604b41fec7e7097a22e21c7c6cb058228f2159c12f050a0e1a071ce17119501ae0a4830680d3005c439893904ce0cc41c0828504e2251200bc2b3065e0ff446583651a1a210436188b50b6e250c04e809f031a0d94420832f00c2231c224844715ee216c68687e71bb222fc6ea88b90d6a1adc359840500d601a42038017071e0c9c49b820301c6058c0b0809b0f150e3e13382bd00c2231c21c86f509c62464103c45d1775005e40382fb00c2231c6ec88bf0892111c57b806b080e001c01c8207019a005c1c6838f11761bcc69a858703b50ff61fe87e7124622d21fece0504ce0acc1978061118e201c45c8b81137e14444f6885b0d4a1a9c36b86d90e1222fc19183590942194c420809f16a614f42718943031a19142df85c51176227453c84390afa15ec0b58d4485671f9c6ef88cb0566201c17d83fd0d961b2445a88bf1baa099c32788b90a22303c35286a70b4212840c6809d05d10ff642082b304ce0ff442d8df108861b6c4eb8b7f031a1c1c04e88bf14e238921fec6b700c2231c202806b00d2101c19183170632386c133880700c2231c4e289d5024222e449188b50a223184562889c85670184463844500d6101c223844907fa2104159897510b638ac19188cb0fce2d5c22a83190636) (q (ReplayFast.packedGroup 6 0x4845d88543070e01ec5c542e793a633547438b6d13c62abc3678d3f0142107c2728bab0caa1caa0a1c38505f20ff40a1809d004e02bc05380ab018603141df84bf119a234c28884a117121a9c42e870717420b0419788d50b9a0a540f281e3136e0b9c3e3889d003a01021dfc1b915b60c14144843f0a22237c0968a4d04ca0e0c1978701077e2e2c037827910e620a419289c2877f38240b181db031a16842af872085130efc45e88a711be04b41c384a116da0e0c6a48c610d5e0cfc5c58059059a1d8c6958288877f0efc25084a50d4e11ec21e87070e0634a409683410caa0e1c2a184391c150efe450812d1a920efa56dc9d315b610fc1bf49d399aa274c383833710ae32e442f49d38d4e1b6c250885e82870ff40a184b9097e233446988af0a2204b442a83870706150c21c8b6d067e01ec62b89d312cd050e1c283fd0286117e288850d087e0be46eb88df114204b41c1832f067e1c04174818d0b4215745bb854509da29aa0a1c38505f20ff40a188bd114e3354160812d1a920e1c6308b6d07062e2c47c832f067e3824176805902c61acc3b189a919ae23c20a1c3851bae130c0a1892f16da04b442a8337067e2ec42a1843910ae217c22c8cbd17bd050e17c89bb028602960058923014a0484036806f077f0e0c1a0833f08722ec462b874110aa1c0c32a878482870b0417c82cf1a860cbc1a0833f13122c1c17686b512c200e40668121176214fc2a1843909c612541d483c1077e2cb422f81430222042c53a8387001201ec2ea873d0e821e143a4847b0142128222fc1b900de1cdc62b872d0f0e2e840188d8308bd2cb645088dd08b22cb44c94961910a138c4b04d4385f2350c4fbc9f70199350e17c89bb004a00e401f806d06da26243c98d430f59375e25a8405825a10141c1885d065e0e3a6a1c3cb1a85360e1e583e4910b0e944424cfb960e375c17446fd8d4a1bf42d04cd590ca1b6c19b870697db18b442d823696eb0b0418b82eb1137095c6c14385870a226c441887913cf32bc440489b870a0ff444d88ef11d222dc40688ed0d9e34a4746489b870a0ff4167889b102e240c462c12d09de22ce5268e2913cd226e4628a3f097e12d44598b750882226c45e4b7596da32bc2888cfb115528fe65788d691372f7c44d4487998a071a1c2c3fd059e0e14438888310f221f473688770a2221d425f886f07962f7c6a484a5093e195c35389bf020631aa1c2ce93090e02bc04e83fd070a232440b88fd11ca293446c827f04da12fc4568e2907961c9c402c51309490e1624380af013a0ff41c288111016202428884bf1972200a1c2c2cf090e02bc1c244879d260ff424388c9102e23f40968e29070e0e0c46c827f04da12d425f872711ca22b42898103197114d629a8a3e890f121c1fe8b75102220144058809025a144425f88031a922f7c5b68383120e10e432a8bec96eb121c1678385916614441c28341025a29345d8827f1d290e1628889bf1a861c2436b86d9087a2dd40968384916722cc0968a4d070638a466a4cfb9a923a521c2c43d070a10e467d826d07961df267dc3850872150c13f871896eb0a045ba4a6f8c52171c2c74487896a121c1608e84890f12d440484b5090e3a145378325025a296c4134a6f8d9624c429a49358c6e2f7229ac2f302b20c5a243c3fd097212d474283d7090e1b2c497832f05e606d40338257063e14d449a80e0947f0bcc18b82570369162e6558cc114b61e1409181290e810ff62c582f9147e220c43c8e6d10ee14440d686c91cbe1a9c36d84a107fa214a51fc58b035a1b2453788ef116e1f2c51f8e6907aa39fc4758cfb10c23a5e15c86db066e1014072830a99f70be4160826705d6031419783830702099413881db18f6058c7044a6f8b160be40d686c919f628fc1ea8c311d2e1f5447288ad11ee39fc0968901070e0e0c4848c61056609c4132832f192e39845ce80c514dd3a5e36481ad19f628fc1ea8c3105f204b42028383065e0bac160822310c533ee0578cfb1cc2049c7244e5f8a2206b436489bf0e060cbc32382eb0d761f1251fc2f9035a1b2402285c51342078c0b18265059a0e0415a8a3e99f70be40d686c90b32125c05784b9148a39841778cfb065e0e041c18265024204bc6fe80cd0b8600b401c80151cbe1e4a2c5c6c9059e162c43888830ffe21e47148875096a12fc43b886f0a22352474a81251732215421c854310a61dfc16086d7181e26fc08184a1094a11e41ee86bf13c2158c43d4e959c523a546d687269a9304ac6a44e958d521a9c5f484a10e8a02822c5c58b1d2723bc748c8b7101a3a3e5f98e8d9c5231ec1c3838319ab09fc5c54c7b824604a43934a53864a2eb22c5c58b097e12e41ed88d916da20245f988cd115e14440968387148610e42a1827f14a52db61a08c28904710f45b6458b859e162c41188c9102e22b4481812d129a13bc5268383020e352c1368a7f06ad208e41188c5995e2052411ccaf025a23145218c7b14b623fc0b1817111ea1114524458b8b16208c194820919aa2324746881699ab04b45d88405070e1ff4111828118f6218c5da886702c62922411c3251046205c5b088349047208c40287f9025a0e1c1c1827904f62e2c4098e0902c63354561482390462d860968a5a8b172d842c588171d121ff22c5c58b11923a364358d7b925e) (ReplayFast.packedGroup 6 0x100c1074d378d9237b258bc6c5162d02262df8088802f34dc00b45e58dba17925f6c00317d9258600689609c570be471542f18d920bc2711c6c91c4537f635b8dfc9c37158c70d4c6b864a31aa1bfc56306fd376635b8dd89ca70bdc7294eb18d8a2dfa563c5bf158d201e2dd88068f03159c3c04d9389f6364a728c6c31ca1377e3628dde937b1b144de4aeb8d822baa702c6c11c0938b63648e2c888b15c42224d8d8c6236326cdc6291b3537d612b8df49d5f158c4d54ead807e076a05bc027016e01b2755c2851d3f04a41c34c1f983e0e0c74f89369d530a340364ea78d920baa512c6cb14493a963188060907f0e041c1828504e220fa751c75503393a8631a8b50971f00440048b8e829b0c240a6819e8edb00243b64e9f81ee158274ec6a10d46187c33b4e7f8b9a0a5468181a903b9340e2e682951a0601b2731c4b707aa39fa72fc5f513d5393e03d8e0b80e60f9a57cc40d15f1293e3648a4e9c07007c1e14bed83062fb2587c62d0d452c061fe869e927f2c3c2198b0104b624fa6fcc25b0ced377612485a09a47191c34e4cf79982377266fc17102da1e7264dc771075910ae5e6842b179131ae31381fb045d317e2b2858e919318ec37b4419814a1fa2078c6d90a1a1c1a052c0f11106029442888ef0832240c27788c911dd2fe66558cf696fb30ac6608ddd193d23264648c2b126e266437486d30ac20ce4096804b070d2a960178cb4883303c444180a510a22364552833110d60ce419d88ef025a232425a838711ca24dc48389690096106441a4aa5925e23ba4f3c561126d25a60b3871d19361ce22b0c3810706250c03b823d0ac121c61c38e2912d120fe09180d48e9b193c62f40f181e221e40528847067a24dc6fc83810706051c11e812300ee2cfa39ac5651c0508d62b28623154903c6078823513cd10662718068846b382c25f80f110de03c40528839046a21dc28882b710e2382c1668419068e0d3c1a688530e6a352439c8e630e3a059c37a832510391cd61e584a5093e0b545fc44198a22250c2db8709028e027c125871d1a921ce21bfc5bf0b2508d625a8e0a841f189c19281fb046a08bc14d805081e302940788e5f195e213a078ce5f06fd035639c872719be3822025c54518b601ec704873d0e6e1d3439a80d501e21064107804a86ff029441f8e0b096a12fc422883d06fe144441b8b6d16fa0cfc635812d1a4614fa635c83f064a20646a487390e4e393c7044b7d96da2114288883f16fa1c241c086a704822b1463584a09d3709941c04e998c0e115c5a34e95828e067a749c17d03bd1ec60be81770f613a460bf8d7299870f2c6614e858a2215da3bec3171d0a0c72229cb530cb21df43d484530e81392e725869a9d1b13dc6a64e878776165a6cfc64f1b3d3a1608a80e0927b0b2449e4e138c3e22226f4c197165d328e11e82411833306416b4b2d99462cb26c9c4f71bd1328e70984b5097e0294651887110721ffc43b886f0a2235246c9834f069a38a43934e6390e21d043d4851109c613dc27f853d0aee2d6422685d518ae19646074d938a22352448589bf13b61c246c9809f05ae092c2768c56994702940968ca30ff60cf41c14ca3814a398c19e8ca29cc720fc7474e13919e382e70988749b271c1c6c989db0e1214f42bb86d70db20b5c2268e0a9c0f049c7034e139c26397e19e892e9c2702944214ac580ee2b12705c1930ef9376e35886ff0b4132de65b87389baf09ec1c34beb975e2faa6cfc5a10d4a2e826c1c1a51466159c6cf831102c135f670984a085130f2c14449a1835a1b242df898b1341350e1e5889e9a7f15942f942899bb60a2266bc829104235444184a1389ee284a66ac32512ed32f608184a0975733140e24b9f89be122a5c4c8af1d1d2cb6748887895cf10e4483896695b714442504ac580f6150a4b4c27f0e4d14d6160853487fb112c2a243858f42196a052c0a5110623bc1fe83851cc6239447e88d9097e22b456288fd11b212fc45683cb153a0be404e80ab018a12942518c4d0a261abc35585a3031a252c47e88ad07961f5446481db03c2099414a89010b9e25a46be86490ae2107457383ae958b0f2c17c82cf025a0e0c19782e9031a168c355855f093e128c289871a93a7051c2d1496182ee076c146829b00d921ce57a8ba088bf06a40ed443d8db61c12052c0a510f20ff4474838505f20b3c22f809d015e02ac062872b11b621e43e581b911460f2c2518c4d0d56193c2d188eb031a0a540ed81630879117e4748e6908be1cae25f88ce88bf236c45b82f903720b3c45183cb0512145c28d843d08be0e0c1c081210252033401683e707ca104c53585a317ea051c59f445f865e1c0463e82e8887b0b3435486ad057634a42d182e78e3a1d4c0ce40a5814a0b9c28883bf9cda21da173c0a507fa21f4173809d015e21dc43a84bf197221ba173c0a507fa21f41c282f91cda21dc43a84bf10de0f2c144c49f0d4e1aac3838ac50b45050e0c089a8814b0e140dc83fd02860b9c052809d015e0a242888caf11c50b9e25c84bf119a234c45788d70a221b3c55784eb09ca34fc5d08d2916da278c323865511aa17d44b385cd025e2e7c34c40a582860e141fe8dd70986117c0dc82cf05ce0a240528caf11f5029617c89bb059e02945b680a10e8e0be46a1832f13122c1c4b08039019a))))) (q (q (q (ReplayFast.packedGroup 6 0x1dfc56b8417151d3b061938c369ccb15bc43e86a9057229f443288fb0c5237925f5cc9d17d515be1be853b1eca23f43f88f7d10961b141be8679117a2934096892f065e08fc2b7886514fe0cd447d88711cca1c44194850904123b022b7ca4d125e08fc19788d3025a3df442586c50ade2044714827318b620bc27788fb064a39922b7c84b05820c1419786c50a7638ac25a82f900de017446f89bd146631a404e853f129a128427188fb08f22f342b787109ecb1bec7b24f7d9efa234c61582b70cf222f44978339066221945e3882f12d20b327becc2b117a23ec0738a4d025a24bc7bdc4ef1956012a7bcc5c713951b9636984e50dc927664458cca83270d340c9496b8db625aa412c2a7104a2554507839d00da04841fe89d89eef1b54367886506be23f27bac4590a893dce361870e9ee30e7c1cc836313013dbe40888f91c3223a27b6c2f9058606947568e2a9ed70cc461585609ed312d446940e78daa0cc415e80e693cf0af407a89e69ecf180c50e4f65814a1fc27b1ca1500113d8649b81670e3a0e041c38e4501f21ce27afc16f19e53d7615c86d50dce18246034cc38c0615ea48bc1970796330c53385a50a26157c488824d122d3d6e3608c5099d305b43058ce89bf71b146fd4f59808a17140f04a3b8ac628ea5fcc6ed0c221ba43688bf89d0f172c743442f803e10bc1e34d538302354a7abc5c31bfa293a7aac4ef1e71245e53989169ea70d940538d9693bb0e7c1cb813706b507a636d830b13ba03440f44f51826e0e7a7a7c5f518953d362fa8c1e9e970c9c37940a385b60b5c08180a283df3c7c4ee87050bc605240f74f279e3e0d1c6de89dd0e0a051c3ae4e9f9c8a38d4643833b1e4d321e6428cab1c6a259c6438e9e9e9313c44904d0d9dda0b321d8c3b9076234327a3c18d12853d160c381530f893a560de8e949e8719440ca85a49e8300bc14181c497cb1b6c5f24f3f8c7218945ac44a7894e0f5279ec6651a793cee25483d4940f0ea45034f398c161bb279bc6d10bfa1b9279ac4710d412ff63678a9b0e0a0e044f1867b17f93cce28884a49e6339d437a4ea785823a9a772c6c51dc93b1e37386e9083e3b1c3ce410186960c2c08087069e5f1f5c1938a290fb13cb610886869ceb13dc73a4f2b82da1f5a794ccc10dda13ac3bf4ec58c923b12793ccab07020e0c0918c869a5f34bc2ca4f258d8a0bac55088b89e472cec57581551e430c4412c81fe9e3f0d2418482470e09289e3608a269e3b18e431280109e37100420686429e33128424f809f10453c5e3818709047e315a4b0c1a512c12c3e2e48b0e93e31b142e189f09517170c5454885804a00e44424e3d835638f25f3c33117cd3b4e1398ed29e2b043405d456f8a6610342b74c078daa301a789c1050b6d36ae09c8e55014911062208dab0cb5057e007815f12da0c7a788c8ab140a23ea787c33904d20e02701c6c51c06118a786c62b0d453c2e27b8ba49ddf0c947774bc7864a018437a84f7178d3c260d68a4f0d7616d262fc62518bd3c1e2778a4696330b1458c4f0582921c8276fc17d1dbd3c0e2e6817f076e2bf2754c0851d520772780c09d0a121292764cd4d1d9138460d68e109dff05e40ee4efd8efe1b4c6524efb828e1c5a77cc15705953bde308892a96bb2f1c5ae861f1061344603688b51a213bd633285c3052a11243504a3588e228d2779c6c500da22e4337870e9de3187c59d4eef86de0b045884eed856e0ae441b4eeb9b16187c4754bc197822d6c30f88f29dd3010c1f94ee78a5e1c42772c36f05d53b8e4d1863513593b864308331108d399637a8e650e2115be2b786be96231c3c37a8b111b7e1bcc2f38eb28bdf17bc12d86709d67103c0088eb29dbf01341184edd822e13742994ed98bde17b423180991d61068e14a81a292db13744b64e03954e1c3a6f6c5ef18410afe30a86ec83d70afc0f589dc8347010c047416183460582624c42f1c05307e624858e961b1c8437ec89902ce0b3220cc7e91db210645c488d1115e3b7437e8c1f10851bf640482f9115e20fc46a8381070604840948123161a247411e82410e0a1c2437e8ded11a53b7646888af02e60e041c18e0904d231ea76dc00b00061f8276cc32f067a210c3f4833710ba234419f83410832130416088af0fd2227c747880905f20e3c06a8a4f119a04a446983870796393a20cc6fb06fa106276bc1710ae615fa76acd930de93b4e13d88129ccb14247324ed185920e8a767c1670e523b324aec4af12ba13825fec9e3155e107c2658bfc9d9b185430087849d971cdc3c384609d9318ac2c64ec78bae3b162ae859e9d8706345984ec1958a247275fc4cb1d7b11ec24f4da78aca369a13fc27f1d3d3aee327859e9d73158c2dd8a490b1a38b475bc0210741368e3178da29d6b0c943ee475989e21ba20a6c2bd1b7a2774382824b0bc6053432c87590f5136466c888e2973f17c40af856e813302645cf4eb38012004c5d94c1981ee03ec35482d8829b0af436d814d1b79064e329819318313abe08080fd13b60b62731c5bf1d5d33de1348cf69b0705e46c14d5988fe356272cc6c91cb136ce36a8db281131b2404440178582005a2f2c5fb0bc938ae3628e2a926b05ec49a4e538d96394a025c23f00952b9e5d88ae688a711042294d838586360a72cc2f51cb137b62608e62841f) (ReplayFast.packedGroup 6 0x23c40528eda91e3003447484bd1db523a6006800300161f1a469c7b900c6016c0328aa9160e009c0148ddf0faa1f0c006800300161ecc17b82f90f5e3a3c3da4037806e3a4a45ec1cf05d121f617d832313ba0e64152835a84eb0bdc13a486597ee32ac49b8bf902d63d22425ccab190a38ba417c70f0e2220bc553831706360b244b6482f801e0b1c4b683188fe31c8463d40418fe2010447484bd11a5204619486f285230a446c747ab8daa389a281c2610ced085e36283650e21010602088f90a06204410b8e1910f9085e02088f90a06204410b84e3117a1eac47d86ed190a1ba430486d31c6d1eae3d588f10a062044432884b056e2524738882e91bf1b6c79348658f5623c402088f90a0620443f882f71ce220bc13b8949145205b40e082b50d5e21940c683591ca60ba477288df013a2b6c47e4b1d864e22fc4e18e548f57010447c850310221fc43e78bd502e22b3c45388fb059a212c41782b910ca0c944e187ab159b395445f47ab8a06010429d8f6f10f9140e28188d283df0b3436d81ee8a071eac478850310fa04b402088f90fe2085c27188bd107e0acc526823f1ed2035446f85130a7d140e28188fb042e13dc27f8ccb0f5623c402088f9114e346c41748a7928e05cc3038b1c8f57010447c850311f6085c46984f709fe332c31189f3114e115c2b287f109c6291c090812d10fa0bec3d5802d07d20ea472e87348f5713dc27f8ccb09261cd40b18179030224dc3d58acd1095140e10b84e30a06266443245038a06085c271804111f23ce441745038dc61fc410b84e3008223e429d8d9510fa140c09684bf148e229a6cac04111f21b8c3f88d951b96058c0bf8f6711e1372e14c832105f6085c29d87cf046e08bc219850503e6136472a818b138a1efc756835a9b2b085c508c4e30bea1bb233ac40d0efa1aec2f98dd10cea0c6c0338a109b030d6416083169a370c9c6c04bd591f2180c2b888111b96287210bc21711a529b63938a6d12cd085e10b87f09503319c50a4217896a237c25f8217114d276622b8cef1d0a144427685431a9204946418f170d0d085e45e804111f2085c4788cb710fa276447d8bd50dea2bc45404cb7825a29341598c6104e2144c06a4bd58bea181c37b8a81864e20ba4ecc04111f2180c4bec4ef0dd9085e10b88fb12fa29fc432497d842e23ec54088d30f9e32dc24a83c1077a221c53e8bd50d9e3ddc41788fd064236e44be8b1503f6276265bc6b90d7a12042418bd5105e0c843be81f703f61eac6658d4d030636525eac4ef00823ce447c46e58dca32144f186ed09d61e0c5ea4a81842e23ec469804111f221f454083b7114e04b47834b47866a0ccc65b89989503234c43e80410a7623e424a86b90d6a120423f8e39114e2a045a38457014a34e43238e1f0d0220442fa817f0b29085e4698217102239f468d84950d72381c5a38e39897e1fc2703c17f1c71346e73e887d042e234c02088f9117a0ea41db88a708ae0fa45a38a5310ca24bc19a8333056639ec3934b47808223e443e88a708ae14ec45e882f1a3624145a38dd70d0e09343f885fb1c0e02943d486fb0cb926560bc89948187395406189849cfb0a2c43288d314f220bc10b8571008223e445e82b9059a1fc40b384bf0e521c8454b88a70ee61cb422b855b0d1209ac13e8727006204941f48909075d085e02088f91c3221f410b882f14f30c9c5d64217808223e4514827702da252443281c705760c8c54b8a790e5a1a2410b8457006539760eb858c973b011417d81e494db33645ce4825873e0e6414f835a8adf09bc622428b86461bd2020c825008220440b8828b12722192145c56f10fa0a2c191832111f620bc412861109de01044088a6d12910a2e73e8e5d0ade21f43e7883b06ba0a5c14583989cfb15bc43e87cf1cba27743f84e5d8fe2209402088110ade21f417b8acf1095342617d89dc96ab13dc5ae428b9caa1fc20a6c6c311623972020c28b11f60104425856f10fa0a9c41286790fe20534191832710ca2984417414d85f606e43e789dd072e0e7c4328137116223f436d814c8517010442582b70ade21f415388250f9e1fc44a382fb105e29fc432832113b905361a3814c808301043f8422988e2017c2e686a11a1228d2020c56f10fa01041b288fd06b2219436d82b90f9e22ec037832f0cf222f41848f1f02022d5438240418ade21f43e7876311fa0a2c3e7856f10fa0bd415388250ae201142e681e5136e260c72a83950452010473e4229845200740c44e7d8f9e395403680ab01991d8e17a82a716561b146898e5485172094453856f10fa0bd416782a70cf222f446984b511be14446a4828b10ca1d8c36788fb1ccb0c8c68a47638a2235244df8c0f1b5a0d4409281030a86241c21c8f331cfa0f744f0428b837220942b7887d0cf222f415c8a7f0db62e6478f88fb181e1d0402c8a850f521d8c4178659051605cc2eb81ed0429349601c8d2495af069477f4a8f85720c3a412c8f1151e20442e4856f10fa0a9c41288fb0c52379434d88650c8e2b5c36d88d30fe2303c25a88de95af2a3c40885c9104a23ec314856f10fa0a9c34d86a311fa2f3433084251996340446948258ade21f43e78caf09de23f43f882fb10492a3e2b7887d117a38a47328949105e0a8476088fb195e13bc53e8a7f0dda32ac47e86d110ca)) (q (ReplayFast.packedGroup 6 0x1c442f785d084b7000c43f835f08c6235412d81171a9e12f42a68399073626041804d4f90fe235412d8edd096a1fca12dc00306be224c18c870f058e096c553821b073639543f94d0790fe219c19188ff064220c42fa88c191822b36586889088c721fc1608acd08c6341c6c4446386421b146838463184235a417b87f29a0f1b146838d3792da1c42683c6c505823d4c3f94acd90fe1fcc00182c105ee3b946d288971842095c5664cfd879639e267cc8f311aa0ea41d78a150e6a10445e24ce38daa1b9c4cc8db309a23b3207dc51501f614fa667c7e106fa1bec05284bd0f8d332e13b8682999317342388ee8957b0f2c3278d75013a2af43a64c2d8cd20d9c389459980ce30b2281c5990a0519d62cc8674845316641144b798b322de2628c5991bf12e7e2cc8b9e8bdf16642f740419d4e010261ccf3d00812a2e5458040986338f40204bf99e8a010251dca3b00812fc67ad804097df3d640204beb9eae01024f8c9f100812f867918040944f289c0204b858b322e125eacef500812f267798040972f3c240204b8d9de201025bdce1100812dd67718040934b269402049fb93f601025b9c5991d392d0e75c8040967b353c0204a4f949e010259dcd6f00812ca6731804086ff0dfc020442b88560102583c59916e92bae74580409343268402045358b3214d256ace8100812b1e628804085e30bc40204aad9c4601024afc95f00812aa66ec8040954733e40204a899c860102524cdfd0081288e56a8040943f2cf40204915922a0102502ce61008127fe6ac8040938f2bac02049ad987201024c5ce05008125ee69b804087d70fac02049759a0e01024b9cac7008124a67168040921b396402040898112010247ece1b00811f163e280409137166444d46458c8a01023f3c7e70081201e403804088ab115402048fb92f60102223c447008123e64e3804091e32a8c02048e998620102469ccfd00811f564c580408fa7338c02047d1999e01023e7cb2900811f365bd80408f9726b402047c9949201023e1c9ff00811f065e480408f7f332402047bd955a01023dccb8d00811ede4ba80408f6b2e5c02047b397c20102366cbf100811b265f780408d8f2cec02046c19686010233bcb73008116462c880408ce32a24020466f940a0102335ca23008106c60d88040835706ac02045ad8b5a01020d3c1a7008106be0d7804087a70f4c02046678cce0102332c66f0081197e33580408ba7197c020456b8ad601020d6c1ad0081174636080408b9f1b1c02045c38b8601022dfc5bf008117162e280408b8316642e845bd8d9201022ddc5bd008116e62e080408b6b16643df41b58b3206d22d9c5990ce106de2cc81b68b6316e402045af8b6601022d5c5b1008116a62da80408b4f16bc02045698cca01022b1c5a90081103e2d3804087b316ac02043d78ad2010217ec563008101962cc83d880c7166433b405b8b32173a025c59907ad00ae2dd8040804b16642e9400d8b321b32005c2a70b921a8a001c00d0006002c01287c6805315842db802781ee0e0a012c025097a1eca012c00d0006002c3e387b9056e0b340b1802b0fa6012c47c84b50f9212fc3e0800d0006002c40f8029004a1f0c013805b0f6e25244a381670f6a1f3439482fb019a076c0f08121054e16fc48387d1008224241e58ec50f09016e19386f51b7e103a015c7b9056e0b340b1804b11f212d43e484bf0f820034001800b103e00a42778cab0dda1ba4352805b0f2e00ac0b2814702d61ed453387cd05f60a6450f87ce80571ee415b82cd195613bc376805b0dd21b440068003001632bc3cf802b0f861d3c4908917159e38d43e787cd155a1f4202dc7c31d9d012e3dc88f9096a1f2400680030016207c3d7890d05fa016c3e987c30f720adc1668f6b121a15840968a4d120e13bc025405b80c6016c03287c30f720adc1668f6b1552158419c832512d21eda17ec8f90f720294006800b00061ebc25a87c9097e1f0440f82cf0f861ef43da82fd122e1f3c3dc802b004a009c56787cd019a2ab40908a430fa11ef600680030016207c3dc88f9096a1f243d7890d056e12fc3e087c30f961f4c166856102c629340dc87b9005200943e182650ebe077c142845900e61f441f385c30f791f2e47c800d0016000c3d784b50f92207c37a87b9121a1f0c271812d125e2934483833100951ef61e58040881f13dc68d840e8f731ee4006800300161ef43ea88d30db61ef43dc800d11d225cc013802905d200943d984b50f9203341978bea8f7b003400580030f5e1ee401480270f7a0ba419788fd1db51ef6006800300161f1c006800300161ef447887cb11a624a447d82b914aa25243e686370f2d23ee00688fb0f7123c600687b911e223ee3da82f91db523c6006800300161ebc46987c31af51f563cf836512e62c1a3dec7d311f61ef447887b90052009c5ea82e9065e0d943ea87c9004a009c47c80cd001a000c005813b1b82207a5f5c9bf02761f2a5eac7b9001a25ce17b8eda91f7003447d8eda91fb009401389f691f71f4c01487b9004e234c36a8025001a000c00588fb103e24e40b188fd0f6a0be40ed8de105d123f615c80f50f862faa47dc05b00ca018c25e897291e30034001800b0f8e003425a8eda91a71ee4013802900c6016c0328aa91bbe0034469835911e123e60068eda91e3) (q (ReplayFast.packedGroup 6 0xe406680ab130214cc10b88ef18fa1edc0d68895003a2c8a5a0c2fb00aa207c12d88b914652b4e77586f095970adc49b894702c61cd447344a790f220ac2018a87092a1ae435e86b5090611fc56583ff007212fc45184a715a6211c49b816302e6008c21a88e695a723ac46d82fb018603340558533042e23bc63e87b7035a017c33985b095972b2c47388a711d52b2e31a817917b9086e01488ed119e21e410d8d9316cd2a8e2ab857a95230d343298a9112852a062b582458b7a0b0c35f421b9a3621e2014c8cf11da00a4406821b11d6370c122882b116e2f3c1c3832f01f22a04166816302e2239c31b8aa30e6a317c1db80251d1e2b2c4778baf15122182551c637116e364c0718861175e2b2a540c2b70572211c430832516123b52122c16d120a296c4a48dc1038e092407c82bb00e22cfa10dc21b0bea18c431488e71412324a10dc80d06fa0914540821b11de1f0c37886f31b260ca41888b8c950320341228a8110c20ae410d88ef0ba215a46808d39154625044734a8181c6111c6c94245916e3a3c47786f11a02364c3308a810d8a091469c4a81950201846834a8186fa20ac10d88ef0de21bcc6c983290cc20de4499cac1108d0de63628d3c84370df437d8e268053233c4768029043620ac1be87ed014a1bec1bc88e702e624cc6c986f1140317d4649493386fa029437d837911ce086c41581730c3e19843798a011266103a500c70f0d8a103e49b884686f323bc31485c9179a329c6c98a010cc227cc725421b8cf22f1c14e863106fa38b43788d011b2613fc56986610d36173423b805f00ba086c122c4b50fd9086e69c85330d8a0de4389406b8aae388c06a833317ea0e02014c8cf11da00a4475806b10c2086c594882b05723aac4828e23059a0ccc0b38b3e84370ae447588b711ce20fc7558e2316820b32035c02900d500de20785d10d7e279418c831707b2199406d821b006e01b2035c8eb06fa01ac2fa8e2f10561fb405285d1172101ae47580610de220ac6c9837d120a0cbc4e38e26805323ac54080290246388c1c3886104f60184415402986fa00a4030882b048a389a014c8eb1d56218415c89391c5a00a403586c5065e0ccc3878b3f1c6f191c0a3814b0b4101ae7118eab07020e0c13880e500d62cfa711c33502460e0a5a0c33316810916475827b120a0e1c122816701f222dc09487ed097e38dc7118333167d38de13d8f609c472184451832f0df622dc423835705f20e3c32889bd11b602746ba424581f222dc16682bb025203ac38e8739042709141094897912e2e7c7584a818bea23ac7168e2310c224e401486c5172220ac31b863b11ce38fc2ab8a80972309ec5c889049c4723ac71685f5116e388c4238e45126e38bc415827b02ce1fc41c34e2f8c4e0c9476a4e2d86fa389e05287ec9c471b147778d3d1056191c13d86829c371f0c3df88b1052a288a708c5690b86094e387870d0d3638ec08e88b104a622d41bc40b98172381e08c810d0735345617a82b5057221841918359062e062c0018d151c0b093c4ea4dfd854e22e401f82fb03c60b8c4934df99bb20e5c1b08d0a9be70c8c6844deb91720e726f1c2f7165537862fa8de49bb30bdc1cc839f055622e26e8c4e316c5372e31186f09b8309dc6f54db981560ba263ec64f079631f455e4be58c9e2f924f7c2c713dd072659482fb031a06b40d588471a1636f44a18861065e0c8c1ca8317039230843118a3a9b570cbc7a34d8f85f2293a5f7c2f9035a2fba014c8b7108e3b840144561815601b2013c0270ac1341e4238ee115bd2b2e4388e2918f528ae0d786c915960baa50dc1dd035601b24eec5ef170a3b7a4b1c197056e0b6c56f81031436378c11f80731be507f641289dd026222fa0b0c2c703fa058212dc2a5157508b612d822d1a0d1df600781f70ef908b612d8867045a363c57f89010bea10342f48da5065e341c5e08b5d12c605cc4f58d9511c228ac4df4d9588fe173c35f4aff858e0b2400a422d90fe36541168daa92c723ac27d86f4845b10341168b5d17820014206877d0c7b0ad44a3422d9b02213415b89630782008400f863d045a0a6457f82cc92c7240400288ff081a1df44b1888c9b57363c6834d959a0e17ac6c7c6f51b1313fc27b8bc49a0f240470088fe84b7219c683825a8007000c7b8487d800621f258ec0031639030e00180c2904b000c4124d09800634220a6c00302991d8e00187629af7000c6d543b180060ec26b7c0031e4935660018eb693bb000c4ee4d11800634425eac00317a9353e0018ea89793000c5e441a38006068a681c0031a052d0e0018b429a6f000c73f4b0b80062c2a178c00305e1342e0018e54922b000c48a4b1780062c5a486c00312190226001808891f7000c47d4981800626024ebc00313ad275600189d49867000c6854c15800630525d9c00318651ede00187b6852b000c14a494580062eca48cc0031289222e001888a886f000c21b48bf80062462443c003110d0e8600183a0874f000c1d3440980061022205c00308150e9600183a487ff000c1ff48bb800622fa45cc003117522d600188b89163000c45a489d800622c242dc003113920ee001885a8ef7000c3bd454d800620ea1adc00306b501b6001806c88c709440d9425b90fe0d7c12d8db906361adc1648d3684b721fc1af825b0e26) (ReplayFast.packedGroup 6 0x12d445188db07963aea07ac10b1669032e00f887909a20c8414c8d090fd9007e1be87ed014a00a400f88eb01ea0c1426888b71d3e211c16082f906de1b144de88c71dca356c4f381ad015638ac69e881f1196277200fc0cb09a2219431685c902fe2bf41be87ed014a0a7407a801f001e1f4459f85b5036e08c402f886c967f0be44f3401f89a221940bf85c915fa18b43f6829d01ea22dc66d89b105f2211c01383390676007c0fb881f0782233a00fc4d10462007c436881f00de051459f4cdb89a200e401f881f03ee21b411840cb89a221940bf85c90fda0a740ee80cb03bd009e15b8937004e0b62432c7ed11ce336c17c8865108d37e6720865a99b70df43f680a509a20a7407a8cdb1a0a228c432884705820dbc7728a411b1e37260c68d4711b5219601481b9116e219266dc37d0fda029407a84d102c605dc0be881f081e279e05389bc81eb00a443086d50fda22dc07a82f9108e3b844f340f599b623ac01488610daa22dc15c8f5d01ea0ccc6434db390c2211c7708e149a0b17346824cdb8052218436a87ed0dce17d46d984d11b86239c15c8cda9b870a744d885c91b4e00fc57e81dd10da28bc1184cdb90c200a465586d50dd21b9c20f88b717ee336c3bf4db39c622182461c2c5118534e60a48a8e99e70bf47bc4c9b8b7a35a25c8c6470b612a2e37386a50af638d464d8890945b172c5164a4b8af615542ab8a8a93af275c1cb8137113909461288a3c905713c415f47b9807e0792395c1370f6d1346415802909a223bc395899d11cd1cae4158a4b0fda13443958571108e23bc05287b917220bdc2de8089136a20345148860972323bc0528e691146211c17b8029116e236c1448b8d8a2e33044f186150efe1dc4766874b0a3602841e58c4d0cae2e3457a47b985ee00a445b809d015e236c3dc899d0e56228c1e582890a2e313432a865713c618543bf8af50ee22e361d789de8f7302bc3dc8b8d172224362e2890c9723239c0148f5f10192e360578b8d0f712436022890c971b16ec17e802913c617d44e588ce8f7316f446d80290d9e22dc1ea899d11ce0bf459d880d02da33a447582cd0dce00ac35782bb0c0218543dc8517124113463f68a4b108e00a44158b8d172213440538d39101a05b467488eb0e560f543de8cf311cd34e65c88db311ce2cec69c89a09b6733d40144db185f22dec48a8d39808a0f52268ca4b108e1fb4268882a972302bc268c029116e2e444de88611b66266449c8cc1123e13440b38db0971b2e3468ac72b0fd92e363f68a4b108e20ac5c68b91916e0bdc17c8879101a09cc0b68b4f1c52296c13f81c10492048c3934b8d9496211c3f6882b171a23ac0148ce9101a182c36286e70daa2184160836f172238ac5078878971b39a4451802911b60f2c77b88e7171a058c0b6880d0b9234542fa858f12761aec7154d1580521b9c48f86a510c234542d14b8d859a24e415a86ad10c22e342d14d15831a0b047724cd199a225225c6c18d1dc92a860d682f5054e2a8445c8bea96cf172430e856509f2369c2c6848302f23562525c82b16ce2e3468a8d3914961fb440688cf0b9215c433c8029096a236c25f88a3079624dc0b18167161a1c7454b87a30e5e1dbc73c83a9075e164c1fb84f10aaa2abc2cf8d93849a196a525cb8d1a2a203469c882b0052292c47786cf126e1b9c0b185f50f91292e17e85c9005222dc3de893702c6059c39488cf19c6280c33788611b4e164c4f783d51496353269cc82b10b2239a68acac110552e364758029171a20aa5b3c2b7005220ac45b82d916ce24dc0b18d3911d6345401388789a73182c5664d1592862164473818d054e17240ee8d0785f61fb2546c2fb15192e3630588b715992d9e4158ac11019289e01582fd144d2d06367870496470edc4b2849495470bf435f49d59bf224ce098854c91db1aec2d8421b8c521f220f5c5690e1907262e185ae805323b44678029043607240f547d38b8637f45f541c989ee1bc4499840d101a20ac4ea84010cf218fc2538aa30fda11d445184c9116e0b340b18167142a12d41d483c10b06161446d83d503920f2c76283e3089e24820e4c40d080221e40e488ef0ba21f4c02a8d0b04b61f3644e8ee700d9072617d86fb0f9a1adc0e481dd1b9216ba569cc150d7d2a8e43c82b71a2a211a4eac4f711d61bc45e685f515e2239a499c82b09ee21e4514828b10c1129e1db8a1483d707ac3f6442d85ea0c8c732835903160e6414989d483d7086c415802910f223b446781eb101a10b4514894910c20ad419183591bca1bd46d28d9281c3029c070442d843620ac47688cf005207ac499880c848b0f5c2e985f283d720ac43c81eb075209146c58d4d085a108c4738173154623ac15386a31326170a122c1eb10f20bec41584a707ae2b4c42382f1035a16f42478245158e0b1460a8d591a7519162de81ad12f6120c3224ad390f222f447583a9056e2a8c4738623129628ea551c1730c0e1602253c1eb0752124c37885f50c462a8c47341eb905621e40f584a69597188c4f941eb9b2607ac5658846917b170c153861f0ba61a6a0f5c2fb018607ac1ce8981015622f406641eb916e0cbc1b28359117223bc430806f057207a60f581e8894f21e441584a71b162b4c5658847097e125423f867908ea228c24186b50d7a030c5a088db05f6)))) (q (q (ReplayFast.packedGroup 6 0x1c662078718980f103c6434bd5881e301a5e8c40f1d9924862078920977b103c765483f881e20fa5d8c40f19112a962078aa481ab103c06a4969881e25a25c5c40f19ed2476207891c96fb103c66f4b6b881e2df2438c40f10e1162e207858a966b103c62b4b2d881e3a3a112c40f04490d462078350964b103c63d491b881e246a58dc40f1b092bbe2078d4495cb103c6464a8d881e3162545c40f194929ae2078cb4948b103c64f475f881e1d7a51bc40f182d28be2078ae4929f103c4a74a23881e302250bc40f171528362078bbc92cf103c4b3479d881e1e721fdc40f07f51c9620787248f07103c3c14785881e1e123a0c40f0e811cf6207873c8e73103c39c4059881e016239bc40f0e6d1dfe207877e8e4f103c393474f881e1d3a4fec40f19752246207889093df103c5354357881e0d5a0a9c15303690616002800f0309277e59d81ad148a0f524eec1ad12bd03f607e871a855f019c15749d790ba20245e888d493ab2d6400880130012333a4e5c0131ac91f963f28dd885a71ab416985a291df1ab41698a6691d7136c35f44df89be1afa473c65104d61a1a46dc13500d9233e2948712919711cc44e48b78b760bf44e548af88da1a8a451ca150a66104a43cc4fb0de921b6036854d0cce1a82432c6031515218636d8f1e82031b6c08048478daa283240fc0f91831203602e8bd48fdb1004764422b85f608aa3e9c2fb0fa51f9617b89d48f9b0dbc70141a380ba068a151c5cd054503d608780f484b704dc12d400385ea000a2a9c05f1af514ee2e48aee898714ec26144c58a7613120a0c53b0281141629d85048a0314ec28044c78a76131a23bc53b08ed11d629d84748a6714ec29945378a7614da00fc553003d04e609c801e827b04f400f41338266007a09ac135003d13d627a801e89e713cc00f413b8276007a258c4b1003d12de25b801e8983130400f454f8a9e007a2a8c551003d11a6234801e88e711cc00f446f88de007a236c46d003d152e2a5801e8a93152400f45298a52007a292c525003d148e291801e8a4f149c00f446788ce007a27ec4fd003d151e2a3801e89f713ec00f44bb8976007a348c431186915ce2e989fc8a3f188c4e544d182e21bc42fa84bd8ae615f221fc6350f6910ee19182a71a1110a62e783d30b5110560bf8a3a881f1f94457840f082712f400f440f887e10ec29e80ed17610fd6397803087cb05d4166437384ca2932151c2a7151907f668e88d4837b151429f807b192d020622684eb0a8900a66df86f50c4e371200fc8b70052007c40680811bee239a0c8c32103f902060c8842911d61344040862d0f92058c0c189ef127221820c8c8cf09a210a447580810c5a1f240bd802b0f963564241816305fa1afc2de840e814b212c4c94081810239ac46d40818f9a15c42688d1511460f2c3f6808102c6060c0bd881f127221840528a670d5a0b32052c01f101a00a421484d1041222dc0c68197108e029c6ef88ef0d9e32ac76340819a2a228c1e582a301020ea41f189df037902060c8801f101a0a8c0cb88470fda1f3468a88a30796134421488eb0c5a2bf42ca8b25014a155435d859f0c8e1a7c040823706e61abc1664373803e20340cb8847031a1fb468a88a307962d342518509013a1c3417982ef11de0e2459641bd803e20340cb8847032a1fb43e68d151146134421488eb0c5a00a445b844b037a191c34c80a50d3d06f61e5859f189a1aac5a681051d961d041fa8417082a1e5458d851e814b10a447584d1054220ec34880a506ee263a0c8c2a3003e20340de819085471fb43e68d1511460f2c268842911d618b453385a50aaa1aac3238595169a0ea428483e308961a7c15082a3107621e4052871306e622d46d941918f9a007c4068d1511460f2c268842911d618b42b883e707ca104c1d48595075e15543b78a6703222a5a3e6c7cd11cd212e50b83df16d51f3600f880d005222dc6fb4429803e203401488b71c52212a040c08108511a5614d828d00d908ae68581a9146e2612065c5571d8a2da42cf877f04963a8a00fc029003e23ac06588610daa06e42688209116e1b9c30186090bf21ba4655877f0ea21b5449c80e91a7205d200fc0cb10c238c400f4221946a397c511401f803e21e4683822110da219400f887909a21fb414c89d7026e00fc11581e50d2a023a110c86509a221b431086331b161f34473801f10f20a6444e87c30fda0bec4eb8d0512aa0884451806d185a19a42958dc904c50536689814c90db007c43c8d0709a2007c43c8865119621b436182990fda22741ce8d0512aa342c61686690a661a7c200847690db21b4465c01f10f2134414c88650fda0bec3b18a0f007e211c1978f4703b521b643685cd10ca007c43c84d1053222743f6895500da19a4608869f119610a621484769197219400f8879113a032c2688299046228bc3f682fb073a031c0ed486d90ca007c43c80cb09a20a64148869b0d461984436889d00da25543f647cd90ca007c43c80cb09a20a640bf862d0b922bf458782910d3635cc21186611b161f34436c081010e08c451781de90cb032c00f887909a2219443688e702fe18b43f682fb1b8521b601480cb10c222dc36a86e70c1e17f449c8cab1bdd219647788eb0052032c43084d1123e32ac71a8ce70bea239c0bf8a3b119e22dc3f68a6b097e) (ReplayFast.packedGroup 6 0x144402c87a70e3a2d9c24f86a70d56303c0a885e30cb12d9e288849b07c214f467784ed166a1e0c6058c08954b114c1a6834f0a22121c00682d5094a2a9441144878a2238542434aa588a60d3c55281c71c2a29aa57fc5bf0056204a006c4530a2200344edc1970b36276c168c6af05a212824edc9db05b5166e28886ab0b36127a4edcdff1bb5210621d8c370fdd19d643f8c3710f5166e352859b181d050e2298511028500361678453068e0cf41978511056e00340a1cd7d05aa367a006c511001a1ff43ee885310ce0bec153839d0242088c29f886309c62f32006c00d10121ffc40983231bca1bd46df861f1e15003637d8497001a144433a814310820c8c66b843b11aa08b425f86f7115236245a6847909f1210643a887f179a2d9c50941438d760b1c164884110fe050c3d748418646335c21d88d5045a2bfc0c089c08ceb1bec00689db1082335c21d867511e5335e19187e90fe6379437a861f1ce919d616483230df610ec46a822d0dee12fc6c4867503f6251c66b49db8b3a21ea420c323062e2e7c42086be8b3b21d45e389471039114e288890b137e1c244ed809f0d4e1b6436b82d7093e092c2ce84530a7a387439b8f19166a1cb420d83e9154a00c270ec511137e1b6438486d71216027c4ed82d704961a9c24f859d08a63872713c0790a792eae2888e151755385e09d839c9c2b14445624e13867a009a6e2c4e31a9613ea3c8c2f5054e37141cb47258e4a1e4250eca1d0bfa0b3444c840e9c1f09c463c4c9b85ea06b464d4a1f8c5a287a014c0290de536166c28a1d02d6370e37386a50da21b4c2bd86ed08362bbc54c4d8599ea322630185fd0c1e32245724cf78c1e17f43018c8999563222322c24b05cd0ac62e5899684ab16f40d6897b13ba16fc3228aa91a82120c12a82950d2a1f5415845d98da21b9c11dc5d90bae311a11accf70b9218a45e68dcf09f608d44fa8da713e6159411d849102c622b44bd86bf149a1b2c13282cd11ca1a6c3568d398c8e311a67bc90119ee21ac66a883504f62934684c4130fed33de15c8cf7106a2ca449c8e231d561fdc70984b5097e0ccc47288ad0e721c740a5814714cd33de13d8387070224e41998cdb82ce1fc257bc24b08810e163c18384959305cc66e4aad89f62362406c4fb0de1198e6158c9d0e4e09b419c838084770b0c162879e81cf217411d80e70cc6236440689d79012039c46a893905020e0419a8baf1d5626866ce8726901b17443f4880d065e0cc442181ad05f2363c5028a33058a2aa405587c711a22f2468b8a61104d20361c0893904ca058c0138843035a0be47b681db007e00e457b8e2a8cc721744eb86db066e1064013884315922772044c089014e2682073c0e70cc63a2446c4663962e210c3f4880d1012198c51488268cc70df415c86630c5a295446846638ba2370c0158e1681cf198c46b8cdb11b215a40738843155a34e429185690f7e1f0c5e4832f08e62d3c67b88270c661a7a556c8090fd220364f881ad05f21aec4068aac99b7198c46b86d506fa336c19b880901ce210c382864713ba1062331c37d05721b8c33188d919b6361440484fd09ea37642e18d7b07ae15cc20c846d183d198e2e885690cc61c34404852707d6385a58bc331004d08ee707885d1c460ae458b8381070601dc072823b11b21b6c185423b8fd224e415c80271086385411d8306962f1fa449c81631c460ae419b8331066623644218e1500de04a413f83871012099403d82f91a1234142e4889f162e234468e88cc9c2b058c06a873911a22fa438e880902ce1724413829d1a11383e42e82b911aa2e8c49c88d91c46384c7558e0e9c270e041c1827101ca2c9478283069c1f0cbc198833310861ce4362871d1c6e1c3a652cca507012f8631186f317c21eca701c1c10d06058c2fa87b29bfb163421186989bef0d6c18b4def8a4607aa671c7b900d9233e2a6838b119d198e2e187c303d61efc2918ce3052a198a6ecc4f509fa2222114c2a90451375627e86f09b9314441444dc5917204f400140d381a624826e1c56904a530a619a8c289b670ddc294871084b3043c12c4daf90761a7a6c5c135027a01b26c2c8d7179a10626bdc62f1c2535962808dae8cc7119c239806d1112198c30f869a9ab7018c6a2c05f08ed154623985511bd534f629188888c6718cc31088889a731b14386425984b201b268ec3cb1a8e314e0c68c5303b522be2e688ae9a2b1b0c29387109a131b147b682f903ca00e401f87c7116a0b1442d4d078086077a67bc83b052a209c5a7880899c714a43858ce1852a1a82412c321104a0e5c09e835a93bb16f44ee4cdf883e175c3ce4cdb971221d265dc4f509fa2752223c2fd0ba6369c4fa861d0be6111c0c281551ab121b609e813510d932de6d38dd483d717440f5451f876e147c50a801080fb01f40ed4cb58ee21dfa652c38701f2182c341824d180d327e3908726991b191c2d3440f881e3bf2644c40f1c1d321e2078df68197103c0654027881e009a432c40f10c92e362078b8c83d3103c0f4406b881e01aa4b1c40f12c5276620789d898f7103c74f47f1881e1fc2372c40f0dc931662078f7a98af103c6714a6d881e29b2566c40f159930d62078cb6968f103c5a34917881e245a60cc40f19c1305e2078f28974f103c5d34c11881e3b1a604c40f1e2d)) (q (ReplayFast.packedGroup 6 0x3320c7c0550866063a246c6a50b41000e001822b05f200fc0e78dea88d3000c0d48468800708ac00182f9110a26041c58db888d302ac1718a0f00d910f62888d9e84570b44115440b879634b2178c03f0f75075e26a8532802b0be40d682f1002a076c01f88b9018a281200ac2f105f2005401f81d714921eda00acc59026e017c04482f10fa606b42de82f90f72363c51282ef06ca029c00a81770ad62fe4339840d0bce102c21e8c9b0656000a21ec5bd158e1234378440b89162a0200ac1ad05f21ee45128d8f06ca16f417780a7065e316409b805f0112058c17887d3193624346ac840b003a05f444a844b002a191c339840308ea104c46a868108d223dc21e886288d3236430387050db6206a00ac08905e21f4c0d685bd121a1f142aa83d708d218fc23a84130a9e1bc4044801511a2235c301857c88d31ae42128469092a130a205c40b074e19cc3e247b998b204dc17c87b91355316645c89aa802b0bc43e9801493570bc417c899f81860e72442c2f903b608ac109c03f1bd5005664d88670426238400a8d8f065e0d944808b811b85005617882f9058a0b0c00a803901860e743dcc2df0199084e25a88d4841f1fcc6e18c5911fe23544cf87f304261ee4418820f109a04b4526892f065e08fc442881310e230a4433832514a62c246c448858372172c2df88a9096a238444283cb1c9e24723dcca4d0f7226ac49747b991aa1fcc3dc899f042616fc2e588a9110a09a4426896992d224da4d5c8d50fe61ee44cf82130b7e172c4548885108209e413482cf05f212d44708dc906ae34ac49c4885824e0e0c25a8103020e32e447047b990263b4c64e8a5b12922d3c0b681c1024e0aec1248c9e8427267c62c88ff025a2934497823f0f72204c1098e2910e220c462d8c2909c6294c43347b9925e0cbc5268265133e316447f8e1d110a20c41078445135621346b986bb05f21ee442d48859bfe22a47138e1d149a0994497812d11aa09e40b387211756210462d8a1710ce30ac2718901109a2cfc7b682f9110a0792713c1b9125e0cbc526823f126e24e4166884d10ce0ad435682bb071e363c1738a6711c13876526899f02c605fc0c08179126e24e47048831002a21344338841167e2db44804dff897e23524cfc8f31bfe2164426894705761ab415a8a6110ce05cc0968a4d125e084c52d823f065e1ca43f982e70ee60e3c6c78ac90afa23846a3899e9bff235462c88ff106237fc5e388669bff23cc4978a4d047e0994107884d11aa3a247118a5512721fcc480891d1026058c17c8f6d00de01ec71582c5002a12d425f803911c222a40ed8d1d0359287637484eb0dce17f450e8cd9151531665a984ef025a1ba41c3892f0daa3164083894c9bb7235425f87f29647172c5914dd183020f046974dc38826235220ec41d082e0f8a67bccab1241320e09c8c3d826601b229cc53915c90e9624183a48427204c7698b4f14b605b471480eb04262c92604c4e318b52eae49c8c2902ce1c844208b1a96cf08241944b5391aa2a9620987f2943713f427a8bc4908309e41348726841f235449b820f162e219a107c841041e204a4edc0ed0dd12106714802706720cec243cb2510e1083e0b184871062210447f844514a60c944e0820f1b112106243857103721c5c3f9859d097e22a441885f5082a052c0a38a670ceb12d4470459d8dda166e2778412890f0adc479848711fe0b3429cc16b19ee370a243cb1710ce20c45e388d4887315ac0d384288637027453b418f8802119c00f811d0a71054606d831a828732bc3d38675056e0034229834d069e0d1c19e8511110221a40a8814306420b3441981670e421c9c25f8d49115505460068453067a220433a82b7069a0d3c28881211a1614fc21c854309ce112c1668163031e23fc14b848702a2166c40a82fb1a0a22ac1e58a6705aa3cca243c8ff052e058c333859d102a05c40b688f5088a121a2cec29705f6170c0d581dc831f144422e818f166a303a0a1c00d08a60cf444087a70cea0adc1978143059a058c2ce839905f620540b888f513b23c422cec16311fe167440a817102da23d422287c882870034229833d1102050c33a47a7801a28fa0a1c32f0286054447f88150b3b0bec2ce4675995e00343fa46598eee1dfa2cec2a70729121e015869c85a30a4c685415188a614444ed40598a22127c5068577104500362298347067a14440a882d1090e00343ff87fd10262d4c166400d8a22114c19e8347001a0b44243805910a619642ce86748cb3214c192881d059a251c0b18aa480b31444229832f067a0d1c006815105a2121c420834d069e016443385c3198e286a02cc511064610ec5b3853d141a01643d388d5045a1bdc6c485d50cb2303c3538b35089a3c625b3c43b0646138c46a822d0ded21063ef87dd0fae1fcc42082cc890f0034229834d069e14442434a1b85f60a9c4aa8a0f14352d4e1918c371d4a2822552c87f10f626343e4484186462104153839b02e604843ec8dd10a7d28b60c08a2c941b389c29f45e385fa163a0a8c00d08a60d341a7851102a2121e710851113b2208c78c8a9d187a063e3258c8316a613b429e415182a214440068453090e2eac16a818f094a1c743ba8d49079d121e1a6834f13410546288845305a200341a6834f090e283439b872d154a0b6c0e181c10066) (q (ReplayFast.packedGroup 6 0x7941ab810718c214fc10784e30e1e1a2c37841d585f20ad435682b910be3b940c68dfb0b4104ce01c803f02661eb20e8c3cb1a5a3134251824b05ce1abc0a382cc822b0db403640c1802a0be416280a703a238ac0ea80c110d624e405382c500060be416781b911b212d44b888e503da06340a382e905ce045411c837a83db299c6a3855f0e2d030616280c083ab0b140e88e2b014e0be40ea886b018326ec060806d01360db435a82ec83ab0b140e88e2b14c224e447b81670e52315c481823511b1074605382f9007e07442a980cc83a3029c16282f90d8a07541764015802a000c43780a7058a0be444f81d1115a1b140f4ce2b05da00fc0eac32f13ed074616280a712e2033c001886f05f21bec0e888571246154c06041d18db60cdc5dc40c181ae26ec0364015802a227a03fc28d08bd014e2f78b26802b030445681d1002a22a403f805283a300e401f879302670b0c715407f82c601fc3c9817902ee22946aa882080ff06040be81331149014e06088ad000621bc00a82f900a606a40d2879300fe38ac0c7c06d05c23244066407f915201fc1e08023009a208413d8a4d082501fe454805b114a34cc453882080a7030445686c5002a0be40ed81e100b6014c3c982c3163e38ac772829b14a217ac27c848f17b9014e00a82f903c2016c0ed80c1115a0f04011807f1c561aec2ca8435044e014a060c00310de005445482f90df6193c44f84b5114203043c980391746215c0c7855303a2005c35981d5030205f44528d57104107560ed81e104ca016c34183c114d107460c681a9087a30f20c7c0cd013a104c2888d7c80f3193c03c40c1800621bc44f84b51142193c5d18857118e208403cc90504f60cfc1a08687070e1a0c20b80790bf62cd44394015800621bc0dc8679002a25bc06081d10f2607b445681d5031e07a445541ed85863db41548e2a83ab000c4378cf510420a744638f6d10ae075445641d18182000c4378679037200544b785c903a222b40c781e90a7222aa0f4c8211d4a215c0eac2b9066e07ba0e8c00310de0be401c81cd10420a740ed81a903a206342ab85a10c8e1b140dc889f03aa03340908383065e1c3a0eac8a10c8e20843628557013a02ac17082e300da013401183a919ba15ec4f0816b0bea08c45cf8b270a121284475847b0e9e14cc40688aa83a312d444f41cd928e0aec0b98c930c262a6456440c1802a19e40dc896f01821e4c0be8133831e2082060c163028a27ac6758992802b0be400a803f055207944db81e302c61e4c0c68181114a155c4f585f515d90056001886f05f200540e680ab0266033401c80c0839b0054001886f05f20a5403681a903c634d4060c0c10f260b0c71588ad0826106200ac00310de005445282f906e6063c41081cb0f2606940bb81dc839700e4698418f82e62b241668ced13d50056001886f05f200543c983731a49030600a82f9007200fc3c982c5014e03040b181cb05d2227c4b8811500da0dac06cc93910ad030601c80150f26227c05382c5007e0be44b880c103a233ec35980d9196d030601f82f9018204540ee81a900d9030605382c505f20a540e78d41022a1ad404d401585f20b0c0d28179163e2b5c1278295053a02ac174836d1b4e080a001c2f9002a08ac00181d30182084a00ac01513060be43dc80ab130201b40f182e3141d030e1b18db8802b030c25f80150006030c25c85cd0b96063c0e688cd11aa2344260800302c6005417c89eb1a1e181c46b8827163a05dc193885d0f8e39bc05388d91ac20ba20c7c17d097e23544688d57104d030e00181d5002a0be40f480c303da063c0c0801d00b61ee43b180af11b223346e4813b1c2e22e42a88aba831f000c0e681d5002a0be43e3815702ee05e4512805b119a1d8c46c8dc90276385c45c8473031e096a0f6c0a708d1030e0f48003039a075417c84b505be030c17281ed08121e7c1b282e901560d9417c8abf073a14cc09d41ed802a12d416f847d000605140bb817900b619e43b1883511ee0c240f6886a8613000c0ea82f906b2267a0f6c01506fa0b3c0dc82b90aae0f2c6a3859f049606743aa87670f46196c36e81ed06122a3c07f835488fb000c00a87ad11ca05e43b1805a85cb030c16f8015096a07a4001816305ca1eb40a2817702f220a402d88dd133a238c21d885f05721b6c20988611732264c4f583ab0bfe11f43908d490e4d0b96209801505f23722061c1e90f72104c00a809d0006060402d8763096a0b9447280c3002a1d8c001818111ee155c1e5817d106a00740ea82f903720e7419788b906b201bc44a886b08960ae43e98885121a1b740f68308921b0f2c3bf873100620f9a442c3ab0c2615ea3e9c47b09451eee6968af718990b9600a80030302016c0be84b503aa058c17c8dc911ba20a44ce8d91132627ac21d83ab0bfe217c15c86db08fa030c52b870683d3000c44f82df05ca1e4c0c081e885cb000c0bc81e885bf029c3dc41e98006075417c81e90f720b944cf41e9802a016c3b188ad096a228400181cd05f235a442b88c30f7207a43c98a33065e2e0420941e98006073417c8d6910ae0ae400a805b0ec622b40ea817d10420b7c175832f117201bc0f442df85f20b7c4cf47b985f2261468580cc88d3261468582f9019a08ae00182f9039600fc45c82e880070be411584690006) (ReplayFast.packedGroup 6 0xcb4680852b0a5e17d44148c4b188e1fe4649882105ea1d8a196cb5d16a2099e27f86f0810b209c250883104ce20b4042881d065a20cc2228bcd101a138c09688b2865b1b8c04282670942154c40e8b2d065a20d4362836f105d154e416881b0aa61b544cc891f195613c43ce85dd01d22a3a2a9c833088a2042250c085103a2efc2508bcf038a09245ed87f11485128640e8085165a20740428bbf179e290c03880f9059e12841ab8249038205946e38085103a2efc5e78a4300e203e416784a106ae09240e08165049a1a1c40d8267106a20b41f085a50e3a1d14050882705fa0b047588d9508f2128c41444a1903a02145218071179e03e45d789a112710ca6714872684cf021440e82cf02e229541338bbf14f631cc52182cd179e03e403888990492285c1ab4267810a05c4363808502e2209c76b8c93059a0ea41d585f511321e6c64388330c321bc450a85d50c79021604287d88407063459781ac82c3167c2d1824b033904563148ca71a022d42042c32905821fe417c8267105a02140d2811502c2080c41a89e71c561e5c1548d248407128408a87f9010a06a40d2818d0652099c416878d00fe0be46e48c8314ce1554413892314061e5a0b0c085031a1fe403f832904ce20b43c6883102c220d43278d9f104e169424e84bf040505863fc8085034a063403f84970652099c416878d00ca0be416089e71c5626f43cb809d007a080a08ac085031a1fe41948267105a1e3403f82f90b9617244108203106202744de8c7d106902163fc832904ce20b43c6807f05f20b047728835010a172c2e48821157a20c2042c267105a1fe417c8329010a1acc5058553022a02ac053806d0f2e05e40b041159376045417445538ff20be4133882d065202143598a0b05823b9401f8553135e1e5c4918826810b0be44618017007e02144d781810f2d1e3617c85bd0b7e06b446180170faa0212363c2cd19ba33b4649426784ce128641084bf104d099e3fc807f05f20ca416082cf0f261ab435782bb0e421e342de81ad0d8e099c00b8d411dca058c04e803f122a20d464984a11062145c5d347938ff201fc16782cd02c605ac36385570f1b351c322c645188d1b1e3fc82f906520b0440e85bd035a363c00b832f007e3a6c0ed4329904e206c15c87f90fb201fc24b832910661e3441684bf10420f5459d86c705991e3640d86d519121b9a3b1c1631a6d0ca63fc87d9103624e419487f900fe0be441684bf04aa2084363cefb03d90ca63ec8329097e2082194c7d900fe19c440e8329186a1582345c33301a919c620987d88c7b13fc5a845618dea2d5437944ad86de14d2245c511097510e62e284388563159c158447d85ee000c68581b51bc6030c2a644698c463a8222fca9d13de168a21ac8350c9e12d46078828880b000c3ec437b8dde10342e889c70cbe1b1c386811d1e420574007867102b2262c25681d709f6122a1b9cbcd16e613fc23b41a388e2068a1b6c6bd0d6a120c23f8f1505d90d561aa88db073901f60bf807d06d70c9c6b54355827a0e72186c11309c10c260108d3a860f0bd41b188b913022a7a172c3d70be50b8e080872685c3137c27042df853a341214dc6350c460042146c52309ea007a11ac3d50b6108ae0d685bd00fe125c17c8e2b116a1aec1748c310ac1089e1d48e4c840701fc2058014831f1e0c3c6410b9992008468140af860e1aa4186407f811a01fc197892f0215023625b808c80ff023425b807f0972023203fc10b011a02bc50284b500fe063a099c12118c1042e04680031cd903d6104818880a70dbc1608317063225b4029408d840603d447085c30b9a023207ac10b11ba04cc4148607125604cc414810b11ba03d417c81ad04563b94113422b8582089e530885e826703d436282f9044e06b446181330d760b0c61887ad1a2e22d403680ab140904ce07a82f90d8a230c0998e2b1a82345c4b087ac844f089c08586790406130402d42278cf2080c085805b000621dc08588dd05660f6c07a86c500d6219442f8eef11c5084e7aa88e28407080c113808d01ea38ac01f805d0216237417c81ad1b62078c10988e0844f0be416282c30f5a08ac6998227105108ae10183d501ea1b14001887705f222d403f8b96844f042c31e88dc84270a6c45388288217042c101c4bf1199042e1ea8b3b011b03d4001807f10ed00f6693808d007903d6001887711ca0be4466810b11ba104c74b8caf149a217c471826501ea335405380c51a3e265410787ad0b923492085c00310ee23944668413195e04b474b88e3070e217c4978b6d067e03541598279178e20a207ac413000621dc17c89bd11ca12fc5268caf125e238c197898901ea248c0668039199d03d617c82e9137a000c13282c10aa633ec08580f5063e0c946f68c211a3e100c2f5820f03ab11dc34f418f880a236203fc2f900fe12d405789bd01cd01fe0ea86fb018204cc36282f9119a0b340b18413149a24bc03f8265065e1a940ed818d164101fe37d80c1002a084c71588cd059a058c101885f02660be45268bab04ca20a40ed807f031d084e46682cd02c6080c42f813305f206e4037805d0826388c5d5806b149a04b44978a7d1052237411f88e312c218dc48e87ad1bce3742101c1330d8a1bec17c82cf060a0b041b78e2b00de104c526812d125e29f4132823f11c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11a604288190b3a1f4c234880d0b3a04b437884e3148e208427b84ff16a227cc52187f888d3167404288190f2e20843b187d9105a177427b84688fa720b43b1c83f1d56391419d80d48b3b021440c87630b3a20d23b1c08510321d8c378880d09c604b43cb8821149a009c11f833b10e2352c48e4797897e1f623b1c7631036158441885f5176a2d7437784d1065a12043fc88211c36155c63384948f270f043cb4763810a2c5c40c46e5832e29da2f6c0cd013a16da250c35f103511e62b382c70d7d0cb63ec8085103212d4414832d1062177441985ed0826050c22b883508f20ea41e0848f094111e623c85ed905a104c0428819096a20a419688310bba20cc2f6860308ae1a0455982410dc91cde22b868104820f9c66681bf00621cb439b809f100917b62ab8d470796330c0cc8ec508262a7457744a187c60f2c17e85d10d7e221c25044798bba20cc1968831190a12d4414849508261ae423c84570bda16542fa86ed15661a0427582410dca2d3463b8ccd192d17b60428cc71031177604288190bba20b42f68a15092a11a435c8cc70b2917b625a8829010a20642f685dd105a0ea4196883107b612d41ea88290826115c1f183cb0ba21bc42c1c5f50b0a160c64686808bbb0cb441883db096a02142b885dd106a1bd43c9881d06461bc42fa87630752268c2bd83c50c7e155c00280070596123c5f84763942a125420986b508ae1d8a3c9c32d106212d44148c3508251d8e2fa86810c8e1c34387811d0a6517c62bd8bfb0aae19722eec4b5105202142ee88188b3b0cf4042802710310cb619683db096a0f54414808510322f344168acf0ff216742f6c8350bbb0034209459d8cf21bc42fa8b5d142a0ea4525432d810a2064419832d105a0adc56782cd02d6104c50e8bf70da61d3c4be45998a122d32196c833096a0f6c1ea8679065a1ef441a843d995e104a196c571096a20a41e5832d1956176420e879c886b237c49c44058b6e027449342398da21b4c3bf41ef8d0617c434041bb8e8a0a0c0dd87390146027c16d4115831638146c04085822a08e4042835910360cbc41a82b903dd0c1e0d685c5060d08e60428405104e10d4418843d1066045441a82390b32021450487d90fca0c8c2f64599979a171c1db84ff09ee27d45a84239810a1e4c410859d1062021411c82650a9a1f6441087f9010a030c0c68413096a070441481631412372410d42398ff20214732839d1036048415c87d90276342c11c82cd141236740808bcd0e4e138c7ba443d810a101421e8115106a10d441387f90b32321c4164599906217d436786e30b3217743b185c7076e361c73947638ae220843b187b9905212d43ec4763879608ec20e879d0a2e3af22eec2fd19e61f240c28b431b2a0f5221ec11513c620d221ac115106a10d4419843d19ce20b221ec115106a10d441986cf104e166421e85bd0d96193c4148c0f0bb917c603d891a8bbb19c4413459990661af416282c305821e5c40d83c1139d10f641a843d0c9e17c40c68e010b4a16842aa86bf0906120423f8829079620841db8d670bba165444d881b0b32054a2f8c64f010a0df416782eb05ea1fe42f8860908f917c6367891f0ed110f641a80850f260bf46ca88290d7e11e4176809d15b619c221ac827022a20d43b185f102c619c421a86b9090211fc23488290b2a0edc4ec8820886b20d4338843d0be21ee4160843510351ee604286bf1546155432785a1031a1ee23e6c2c3180910d641a86db0572058c04282cf0fb2000c3fc8be902ca1d4c4308101086a1ce433781a11e82208221ec5bd0d96193c414843d0db6303c33845f18be216f43658939087b20a4042837d059e206c19186f509c613ec288843d13da14fc506824901f20d422f8c0851272206c1608323062e17c45c98c210f730bac3c9c2f70fb11d8e413882d0b3a28243b180851272206c160832303160c5c2f886f70bea36944f5857d1842155417582f31b2a0bdc67f45f1858202141918317031613fc27b8b510be21afc2418af90226365c3ec4763822a20d42de86cb0c9e155c4148c470d8d18665278ec305d517b649c881a822b167408a4553879620a208ac619022a20c4362808506ca209c3fc855310360b042f688330c7b38d423e45ed86462c422a9c8310ff2021431e85ed10661b5442386e7105a17d42b2855312720edc0b1858f004a26b22f6c2b9010a0d944c889c70bda179c166816314121cd42c783b7004918f641886c516a2120431e84f71a0218fc24a858307822b4a31ec4c910661b5437386090bf21c7c3bf4619810a10140428619103618f441981151062104423e87f88c7b0c8c6df4619904e100c200859d0ff2186441984ff194e13444164619927228246a685528b3b101404245538daa1b9c2fa85dc88fb32ac7148c850efd0cb62ce87d8822b209c196811482bf30b46c5801e822b02146788b51022a20cc2a9882d1a9a18ac0af85dd1035057e362808506ca1c4428487c30c56057c7bc8eb1104211e423f8b4d1051057e04282c10d8a344c1b287c30e22057c23e87d88bbb24e44cc816309c634ba2a9c085022a20cc3ec8c8700061fe2196c8270d8a02141b287110a46045441984dd09020cb4250ca7f10350cb636283650e220b04758815f0f990456042867906ca085c3e189910c8e198408a882d0aae) (ReplayFast.packedGroup 6 0x162a3a5c2cf0dfa1fd44f1899d0fde1b3c37487e909761f8c258844107aa2cec5c683cb1536129475f834101421d2c5e846fd8fd213ec48887ef179a1fcc37e808514a6225237ec9051bae0cfc3f886fd164924463f489110fe620342fa863115e20212488c8a7010a24341928894921b21e43f448ef8bea18c4495808491b72eb404248c7990a259a158c47f09060e941ea87d5056121f63f4887d11671bd46b18e7490fb21f474b8eb501090cde19b87f69137138c5804337825a0e1c5b68383067e0cdc3ee8325010a09e406a4899825a18a42e48bcd070e138c1fec26507fa1a8a44ace970fb9221e40687e8910b0f2c539462d8c5a02121a1c4370d7d090e1a18943048602ba43ec20f10e709ec526486d91ba2114567880a908f13ec37b47098d12090434046d78b923a422cfc5cb02fe2e7228ac5d115450d76327845708ba11440b0835d1b3e1c2438181950d4a1a9c36b8b350b3e1e0c3f38c2286bb193c22b845d08a2144428a894f0aba2d7c60e8f4282a30d740a8434f875e0f8a084c515069e300c757881f021120d62f386f290670a84190839a90631f045e68e8d085520be43686a3003e14942a6417b82f60212416c013001200441d148298ad60e9a413c17f010920863508db5089311dc224805f010e20764db81b690370f2c43b481989023cfc4fc48118c161a0a2f2c55d0bc91fe65548a4e8fcf144c65e4789870209e4660874119562f44719878489d732b415fcf0f16d613ac15f47878d562d323aacdad141a1ce239dcafd01091bfe48c808488ab277c0d684548db311ac3514645854202122bfc4ff150d14661908084893f17d4303806180c2021224cc2fb0932342c1b38293072d0f3e23488d880b31c0432586530c9e127c02c83cf09da139c32c4257954e07fc12b85aa8a1f1bcc269c327010912661cc839f06d2260223dc0030fed1186190832710d10b6665a83ae842311ec35884d3169905a62ab827304d211840b482110af6155c6a386450796167c287851905b2178447784a285b31abc24c872105b20cec393451987961294390809f0e4d143e1d58a370e42304c5a64461932611841348273079627ac1f380310bfe0eac397873107ba304c23d8b4c88c3053c13d83ab08c21e1c39d878904d20f2c2ab859f13d62ef42ff83dd0cb6146436c83410e0d133e4058e770fad11063f484b10fd50f762ff86130f05053e0a7892e85cf01fc25a880a829f2934134812d14b615fc1d58e990aae053c2678b6d1856041c2a183dd16d2167c17389eb0bfe1e0c3d08d9285cf05a4173414f8aae0fe40a78440899f15fc526826904f21c9c1d589670bfe27ac0b4872088830f742cf43f98ff215120b0c50d189d053e40883f90aae20643aa84cf08821c0437f833d0a7e150c26683dd0d622da40a78160899f155c28787e70a7e150c26784cd07ba1ac40a78b6890331e8c50b865a9023352c22c87f98996150a3f3c1070676150c1ee81608fb3049c09787388aff155c0b9857e8f7309346ee419d84920672129c7bf0ba215a434d854d04a51e9e3df85d10ad2170c70889810d351e4e5868c16894f129c3c98cc71426159424985948f2f2fa43a280a28f27129c37847339446250a253c6230c6a2d6425386ef0c4618d45ac8637010a15c44c685f510de1ccc20987de8e67120424a83a908ae24dc56081670e3a0fa43978ccd006119c65dd84768bbb04940958726846b15ac0d785bd0d9a08d22b0c2b90db60d1c185455384fa27a2282c1790561128632783cd0ef21ddc25089c90d0601ec2288741069e2a32250c5fb0c1a3074627877e88d323343d3884288b710445ac437b88b61a22168c2d110f902160428826865b0af41a386db06162e544b5411789ba045c299419b8cf225e42e6869a810b1e5c410832d0a0a20d41bd8833033602144188c6d08d2207436a84a10f8502162828835033617441bd8833010a206415b82cd02c620bc27189990dda206c2fa8603105a0bf44fc86bf0b2a1f9c164879283370dec41988210ac23214282883508d2207441784e30dd2266437686d31036180c30487850efe0d7c3998771075e066c23e8d150aa639e22b0c821065a19c4271808510320adc41082cd06f620cc37486d10ac21f621bdc8210a0a20d40428819056e0b343ec85dd09c613dc27d84ff16a217541bd819b0ac3158425a88288ac3058c234881d010a206448b81ed07961fe40a38a9d12f20bec38b8921089a34720cdc08510320adc166846908ae291c29e812b024a14242b086c31052245c0f681470336035438b45618e221c34197864712862b7c343819b12350dee27b84ff16a213ec27185d106f6197c2b0870d08ae2bca2edc12b024a246a282c671010a20640a187b888d3141441684690a7220ca282c7d9104e104c413884710420cb4042881908d220cc2718c2b0dda1ba428285db0da620c44fe86091489141633c84e308d220cc40885710dda1ba42ed86d30f3a104428248478f2e209a408c4691066211c413881110cb17d44be4811908e2044264857108d220cc4328821065a138c37486ed0da204b4040879c90cb204441880851032171c1db8cc70b2d211e41384f3065a12ec410482f865a2082408c4691066021463d88188bc317846054805921e066c19c89108fa700cc0e2446988d2209a2cec3a91119)) (q (ReplayFast.packedGroup 6 0x3c4459410194f20212078c3231e5e1f72025c0370fbe033c17a804b01e21f8c22a81010fe60a9c2e48bcd0bb2011c1b980831cea354c2488c1509f1040606780370fbe012c07887e3085a1f7417a817f0fee1b6c327810116de31fc23f832f0bea1f3458c87e1078206042ca85550d762f0a0bfc0cf08ae264410b8e710c8e1424042868118c2352429e88e70bca183409284e712cd03c63ef842d0fba0bd40678307076e172c04187f3159612cc3f5808b0fee26441b285b316f20e7402f80670281022e28886db1741020e5e689f51ce9012e01b87df085a1f7417a80cf01061fdc36d804b0fc6022c45c8a3302fe08840d489b30fc20ee407887f3054e17341ce8b7302420db4225849509c61512110c6db117205fc17a8a3305d60b143f0822101e21fca110c2a70b9a34d20bfc2f5035a23ec52787eb0d7614443e286470e05022e02587e3006e1f7c17a82a50086022c0d685c503c5022e01b87df0106012c3f1808b0fe610b43ee87f70db6033c078c64f0e06144425987ea811708a4550404b806e1f7c21687dd01061fdc36d80cf0fde0bd404587f3054e012c03780f1035a22f42e18e75149234d40ee8a2b16c60622078c0cf17321b6c0dc87df02fe0cbc07887070e0a195c32a8b770e4e259c39883ab040700c41f4417f819e2e64542839d010a048442a82b912560f74430873880970a9c1ed82f511720e745f5836d0282012c6e4810d022212bc3f5408b81061fdc06780370fbe10b43ee87ef17322ea4045808502fe18142fb822100de080c0c68b310359088622b8cef12cd080e14c832705ea22e41748395021a05020bfc45705ea06e463f81ef0d1206b4323891b00de333445c83e70c320f24476408b819e115c3038c7f0d021a24325827d13b233bc5a4874118aa1e12041c7ef006e1f7c17a80cf13222c2c3238327010a020c3f185d90fe6181c6e64083806e1f7c17a8b0b0fde0c9c04281731322191c1b280830fe6181c10189eb0d060bac2e282651491020e17a836514662c2c19382a719e2344c2e68b2b1cea30cc6b6836d0116020c0c480211be20fca01bc0cf066e1fdc22087dd06de0b0411087f302fe1fbc4538085064a0c645848b150fd239d407188c91c8e386424089e51116137c3eb8897006d05fe11087f308821f74067812d0fd20e1c132828104f61f5c042817f14a631ac73a4221866e1fdc22087dd06de1c3c33082210fde17f45e64221866e1fdc1b7870f0c8e1c4461c82c106fa094c2ab87e30b4206346ef8ee502360c0c14a8d110b9a08840b18d06888311043f4460f963609c43934441866e1fdc067812d08820e1c1c1832f047e0cd449c8bab010a183c3f986310e1e340413386611c8d183e04281b9019e04b419b87f7050a03543a087ef0e2e2ca42af81470b42191c33e86490e2a14242a084e709da1e12220c0cf025a1f5c1c3838304da0cd4438437b84920d5a183c3070ff104063f587e307aa31f459d40cf8c1e1bc4307868508821fcc4868323064e1f7404282b902021fdc1bd87ef0c6a188c7238523042e24e451487db02c6059c3f487d709622c8c50a8a750e3a1fac3f183a9019e1cbc3a98e7904860f2c2e8819f15250dee19387be820317d422087f3057221840808a61127228a43f7816302ce1fa43eb8b230e3a1f8c39c827d06f51a16307868508821fcc3788dcb0c4e21f2342c7df066e1fdc22087f30dfa1bc437a85f5110e391c2918685010a18dc19287ef0fba3aac41f868b9c461a2a342c27b1bae2414090832f003e1c4c2258684910f11043f986350c7621f63f787bf914e0212220c0db0fee11043ef860f16c602145e687ef02e624343d3c32312721f723cac5c9183d036e3078887179a1fbc33c80db0fb6094c3f184bb0fd11e1e1c382651135036e3f986290fde18c442c8084809b0c644f280db111616cc036804d17d907360a781cc8dfb13d437e45fd9cea1fa2129c25306de1e543ee42539b0a1fd43c382530bb21f7c0a780850c621b14388870f0c8e198452e83cb0fd614ac2fe8e468f2b36143fa82530bb21f7c45a806f00d51e2653f87dc8f0f1e1c6c287f48f0f221c47782528c1f13ec3f445d987b6085c67885d90c1e391c29584c68c1f18bc2fec2670fd1176610b8cf104a6142429385230a521fac723854d08ce17643f7862b0d3e1e1c69c45d986ca155c69c898e89cb00ac3158dfc84a71b1461c87dd0bb21fd436a89750f7e2f244ab87df0f860cbc3df86d50ad21e9c12987d700561b9c1c187ef0c1e17f430880851b5e2ebc37484730fb213943c145d98d8a30e43ee83db0bb20fac1ea87ef16f629543eb46fd89fa391a2ecc5691ca21bf430f85d88dfb1e9c12987d7005629543f745d98c5e391a2c5c52703d50cde44a858b0fea11043f486fb165a24bc3eb832f067a1f6c16085d9066e1fbc44c887c8bb31bd43798da51ce9162e3678a7d08831bf43fa844109d31b3c694833f17f9110637e87f50b161b3c37484e913c61fa43c483830682301c59687d719121fcc4f1841f0bea02143f7879d0bb211023c4c6fd0fea1b3c37484e913c6107c2fa858b010a1fa40918129180e1d044b387f30f2a17f42eb87ef0e0614742ec8b2d0fad176678184150bb21f8a2c5c6fd0fea162c3ed833d0e973c3c1c181230f11162e37e87f513c618543a587d717e6) (q (ReplayFast.packedGroup 6 0xc94042417d82fa02120bbc1770109060e0c18084832308740424189853a02120adc29f010903161ac8b06815b031447f87f3041e21fc16880ac818b031446087f3041e21fc17d80ad02af064404240c58fe6083c43f82fb015a06e4062890106be055c30885c112f2385a0abc7f3041e21fc062890111aa12fc2cd88a9015a0d7c17d8cab0dd21b445528119010a25e43ce83211942020208cc615161a08e2062c7f3087a2352056c6550c362d4c43380ad14fe23fa056c8d5015a1fcc4338b53018a19543f98499064e021446a8867037224e4530816302ce1ca438e84bf0ee61cbc4548cf91cf20f2c33a40ad8fe6219c5a988d514fe23fc05680c592020d1c2298674815b219c49c816311aa02b432a81b909320c9c0428a6111e6145457f8964815b1fcc0ab809302b619545a9856d109a1adc0628981015a046c08c88e102861c44480415b8ada3be2062c0c502ae024c32a82fb0ada076c0ad82ca818b03140abc65505f62d4c2b6884d11aa06240ad8157039e00fc14d84b511c2050c2c48900853719545a9856d109a06240ad8157039e00fc35b86bb11aa0df4149897903b212d41f888e10b52050c4808859113a1c3c4798b850b1d073e17d81db130204c406641898ada0b2c32a88d5124e062433a886716a6376c454856d109a29fc47f865505f61adc35d849702860f54480889d0e221c3c323858903b2073c14d85a914be23ca2c4c89d018f031c1ce429b8d7626040e981d90a5e0a6c2c7418990ce2d4c2b6884d14fe23fc002865511aa249c17d86b7019a342c09884b5052623840a189010932227461283270e22076c0f188a30b1206222b6c6190ca907e62b681f88847108c3e54655841e21fa30dc84d0c33000c3f945eb92ee02120f9c1f301090b461688df28bb3092c12689428baf041c78945c199ea13bc5728f370dda32ac0b5874e8b671b2c01b4441907201fc3ff438588ba1a1c03b8540829b193c00640f1870a29fc22080f1032e0af4510834514622f9c49c816d02ca05c40428443092e245c032814d11ae0a0e25f88aa829b053443a81bb897e21ba0a6c19705b60274510832f001a191c73883f3029a0a0c3898509037511060788197070a36f446c8443122e044625f88ac81e32f9c3ef838514fe1fd42208385057a2884197800d0c8e3dcc38981b9059e03c437a830103ae04441cc4441832e36f43fb4385870a110429ac0cf0fe911061c28197057a28846de8be7001a191c49c81710a6a21d4440844110f514d65148085065e0af409d84a10e2614a445f839b07e612f620988d68943240c46c83f300510836106860d01a60c3a1c2c00d032e36f4518863d0daa32ac37386e90bae13c41c2446d979a13ec43a4443856e1e5a220c4a710f10cc604288e310ee110c7a5400d801a065c4ac855f056e309a025c46d0b8e1a8a006c33100960034209442d8c4a18e45e24331832e0cc4006804b0982227a1e4cd6314350cc61e585a4854315c4437888110fe26347bc41c582e2258a0ddc1c50e423314393400d801a25642af87210cc5003600689590aba157c35286ad0aaa065c4898de9059a367438e87450146245c54582cd02c6252404281bb088a0a8447f8e7110fd0a8615088ab1ef2235a150cec114de21ba0ddc2a1047e06ea006c9590d4a37a40068a7d11e900364ac855d0d5a244c0cb8de90dc6003443d83311292218c04283c91d4a23ca1e4c281054100360068de90dc6244c19781970b4a0f244ac855d0d5a254c081809d00960fcc0a68dc105420a0e11f828306510a8662281c50d061a1c03a84170fa6186c39f872e829b065c479814d097210b41cd826505422b840e0442d9a1604c461681d70de90fce19389490109053647981b9114a170448b88dd0d863dcc538814d0cc22f0415586d90f4900366f4804b11ee00341eec8dd096a2342025c04b159e1fba025c04b0fea18f402585710fea0adc4ac89491c5232ac352855d11221d643ce404b819e0adc6f487ef07ba1f740258949010a3a9470c87f2809737a43f783dd0fba1f7c191804a87bb28a45f380851ce21f7a1b9c6c5006d0db62de80368607155c3278c71121e05841e684a10ef21ddc3b28ba70d021a0c22e8286845308a404280830fd108a601b87db057a251a10bc63b064e0a8449f8b6282ff36f4382818d1721020e1938d1b1e61016619b87de809722cc3f440378fd205fc02c87ef076e00dc3f985c7010500de01b8217010a012c3eb87df04ee0c0c51487dd1b02079c114816d0bea0852114c0370fbe012c10b8085060601643f787d714521f740c582c106b205fc1db88b7045239d439a81851ae2044c29a43038fae0c8c129ca290fb908a607886f680b3016402584d10fad016610b808500961f5c0b7803702fe0f6c3ef80cf1cea1e9c37985f50c3e179c2f587f3132236043fb87dd0db612cc3f585110e0626fc5cc8b870d56016210bc17f006e1f7c11482170fdd08a61db863714f224d473a85650e6a395c5d98221874a0b1435f4217809600dc3ef83270ae22c0c10b85f512721f741ac8b091cea038a10bc04b0ae21f5c58184bc82ff012c3eb80370fbe033c3f180f102fe1fbc10b87dd06b20b040c58cd708ae08840428b091cea038c46485f51c8e137c2aa8b030af908863038b4a842f05fc0258b03127105fe01b87df0096) (ReplayFast.packedGroup 6 0x73c0dece0d10d50646060890309a600a2060cd850372028415b88f7195a0b340b180c11026236425f819111060afc47d85c90dfa062431687070fa2356c34d419191ee028406088d9056e0b340b181b91026172465682cf05f60a9c69281e503ba00fc3c986fd0c5a1c1c076c5b510650306060888305f613bc37689990c16055c43540c1814232b41598e45185632146548b3681432364050890312ca079c44180ed102e21443fb807f018222b453e812d149a24bc27786d1010208fc0de40c1897e1fda050c7f714b203b4428890d018203b444181910142204a0c8c96501da205c42887f705f229344978265065e2faa050c0a111ee22b44b2888301da205c4288c3503a1030605088f7115a259407681e71106053c46c81910182204a0e8c07f0fed064601481cf056601ac43540c191ee22b40a7821d113a1bc443588d91b8a01aa050c1e71106028415888d901da205c42881910fee0be40608d830f3e06041e08735142a373c6408d78814322b415880ed102e214435986cb11ca079c44187f7018203b440b88510fee0be44b288d903a22934497809d02060cbc05089890e8e1e7c420820f11450ac6076881710a2236412acb3b0b7e06b417e85bd12f6280c158421585f2000c2de82fd035a16fc12a88fd0982230c3ea8b4483cf03b440b847b10a1064637a8d631b9d03b642880ed1206079c480819111ee085446c896100510856076890312b2073c4b088d883232144076890303ce24045e68aad10a203b448181e7120218a43798e29179a138c3fb81b911b2373c2ea85651ef222b44918191096a23941e58a9d14e61dfc226853d0a261c6c3dd41918aca18a42de802b0436174c12284470d9208240c841e790a203b448181e711ee05c44ac849f1925079e71480ed1206079c4418bcf1486258c1978b25175e09244358dc1039e166a0f3c0ed120625b4514827702da25246e0886b056a063419183591b021fdc0f382f7042a0ba406185f5014e35c24b6c0ed010a240a4b1c0ed120638a470c8bcf14860cbc5928baf049221ac6e082c10f0a073c56e89631af1113e227868681db18f43fb80ed09de25ae20988d881db03b444187f719ca26640b6886b0c3614642c48d0a81db24046c288f712d609b41c0838701da3394374816302da1a943dc894e92d709fc714889119562c94393838301fe108448c84ef12cb342446c442189e210824b1c4fd116925864b08f5f120525862688dcf09f6256430f8de516c2220a4acca55044508f62ec8683047a08fc4a1491b9522246c34449539b1620622c1c3a916e2160a256c15d10c107de28c81f7058e37dc0ad822e81bb17d448f409193c61b3c3828a9b0996337a026c59b05821b142c48685063212b402680911431035e22b83e8809f0b2418b831903e6037406b806d0c621a540278236894709ec6524105820a128a4a7c62d0f91167e14c859e927f20a42d349358276186a493c88705ee374c6e04925831222ba491c16505760b320c7c6c51b650416082818e8bbf3674006819715be1e8c2218d930bbe299a348c5cb0d223a1c280843715b90a3e17b84d30dfe342c1b0828f072d08960a582250e2d1cae30d82c10e55246637489d10dda1b445be82cc922f351434e47938f2633045868119151524562338f0c808f0a9c2e482f5008e0d5242ac1f3045d0756200885503a9244e03f8844922334041338e46903b20740f1410b80ba28d4664810b1a41204e0568812921b1fdc001881691f717246d348f18c6a3752477c2bd18062f5a476c32b142520ce0288230810b39c404244a189420212216c42d0109085e10b80848107020c042404d809a021236bc6d70109167e2cf8084903320cc0424257903202120e5c1cb01090826104825680fb01f4042446188c2021216fc2df01090dae1b58084919324fc04248c1943e021245fc20917c122ee6d780848c6718cc04248b591920212412c8250109228e72b8084805300a4042489d9d4a0212157c209055d1df63be808483fb08240fe46958d2a021244dc209139506161048184882b1054042489992e602122c8c5910109225e4788084912b346c042406980d20212443cb1d01090a46148808490fb2a240424807900e0212430c2091e4121561048f1a9077258404247f99e3a02120fcc1f901091f4658780848f9b2f1c04247bf9a9e02123d8cc5f010914ee29d80848f4f3c0c0424797841237b23c2ca5301091e0666a808481c7038c0424759965202123a7c7b101091cfe63580848e0f2f2c04246fd8fa2021236ccd8d01091a1658a80848cfb345c04246578f020212321ca850109190665980848c7f0824610463b9766021231cc209177d18de1048ae0843f087c0424631924a0212313c9c50109189645f80848c432d8c042461b9176021230cc209154d170641d80848b372c240424589938602122b6c9b101091456104897e83eb07d4042421984320212147c28f01090156104805483f707ec042445384121902195c62701090c9e3128084864b08243214321841218fa0fbc1f701090a6614c8084855b08241564201841208020ffc20903fd08c61188084846708cc042404f809e0212165c63901090a7e31d8084830f08240c3420584120812117c22f010908de11b8084853b0824195429b8c42021210ec6310109083e31b8084839f)))) (q (q (ReplayFast.packedGroup 6 0x1ac404809100f200a43e180e715820dbc421406b91a200e4035837d00a6195403c802902520f3c4214129825201fc3f4412986fa014c32a80790052125c04889f1035a2dec35d83d51ade0be43f4409191a200e4035c1cd06fa014c32a803911a2036c67a88d680a700e445388d0809f128c46b4039807220241be804f0caa234431c828100f20c140b88937070e04a4091883f06ae0924639404f80722024468817115ca235c4ac8e2901b608740e78a4d025a24bc60486f8807323443f4807900520df4048804f00a6195401c8843162e217429c889d11ad00e60c4855705f201fc0d287c7007205f40ed82df031a299c44f405391a21fa4048804f0ec6210c33c8079005214e446b8eab00d621740e78052834b1b1417c8177058606947b68d410d29013e1be804f0caa0b9403c802905f21b1416280a703d1013e03c802906fa013c4218b3f0c71013e6638b1710ba14e446b8027043a073c197804e81231fa4468807900520244421837d0682195403c8029079f009c19787c2868301e4014809105cb1d8c421422b8312170c0e540918ba20be40d6822b1186017401f867d10761f1a03cc4190a020df419b82e50caa15c403c86cf0dce13a42fa86e9079e11ec073809105820cbc1a08b2d1012247436b806f10b511ee03c86cf0dce1ba420f84e904e6180413c880900fe2bd454d8cab08f50f3e03c83870d9e276a172c0790d9e1b9c70984e910860b941c08341180d0b9603c86090bf21b3c14082850cf620243818af500fd01e61be88d70c2e21745c48809079e036c32a82e5066e106403c85019c26210a03cc07f00f21e32172c61710ba235c172878111a10f3e20c8a4d04ca2e2440488d70c2e217437d837d0f0207f406d86290b922f34351869b066e1094280840d09b21e6c0bc81810c3210dc18f850315aa1e3425c83ce8f3726a410d86bb18a2140c18f42e58ae210620fdc1fb05c9185e1be83050c711706025818f0b8113363ce86170da61e6c3748721099a2f8a456c2490e4d149e293802891072ad4566486b88262342428c499087a2342419c2a70ab1126624c8028905f29fc431482b81ae115c06883af103f1834344481797821bca338c6710d311fde14b839704bb199c12e85ae8f7722e41c584730d4511c62388e5a8d2713dc5e64355864e228a09cc1830b2502d605a847f06a902c63e583c105fa199c2e98d4d090213cc41784730d2601b420984b107aa04e42de8c15168602c41aac4df013504e6180813906a90946128891714791e7e6fa85f28f2b2f046cd88fe8e97255c3e443c986460f24145468d91c6050c427417f8d6a1ae436d817e8a4b0adc21a44fb8abe274a0fac1f50be5098e333869a840b0814131446d9012000c42141398a4a256a06dc13909ea036c310846d02e613ec2a7c939044513ee0b9832314021be2236c13909ea1b2c5e688d081b7036c014813909ea2f34346413981b600a409c874b179a13ec65d846d165a20242a784c1019d1d2e06d802902721a3634686cb8826033a346c41910e904e609c80ce8bbf3bb42a3cac3059904e609c8da109a60c8c30f880d0a8e000c2ef8637945221722a3c61f101a210c30f880d1b42134c31b861f101a20242a3854f0d9518de56088428bff187c1228df511a5177e30f880d1011156609d8ad08a9f187c20185650f29151e15388ae862315642ff857c82730c4409c44fd84ca32fa188c4fd150d0a3631b8d0c82bf104c4044139819e104c44440db8cf20c4406d8139043a057c29485230a9a2d6c067813b1bc621646d1415f8a8e036c0af88cb0519151e188831389f6376209cc311101a376437840db8622036c29181390c5e391c2098d7a8273036c2a386f081b704e4239854f01b6104c14688b10c710a36389813f8d1a1bc209cc3110272007c14684fd09f6222209cc1390e2619a464180da827304fc1888313082604e46ec801e86270c4418989110c7237641b78bcd0df2210c4688859039d0c4e18886290c5e087472385df06de0c4c38dc8430d972164468431390f20c4c53a45df8c722d9c43c413f916218e427d8413003e043c09f43118cc2187c40685df0e1a1c4c37986b30be61bc4188854f0d3e233c31cc0e710e9177e2a3861f0de112ae06684ab193116de139863910fd13ae42184eb11ad12861658888893f1d2c19d8387195620ac5c5447b976218544f143f187e2033215fc54d1c2d0ac66f7802884d736fc5d2420b8286202a0f3ccc900d907462eb881f18c106f64018d5110150646302892082230a64269839e81ef2b3c42140c181ee16da014c0290fed02863d187270cba2b8a014c029102e030447b8acf01410306014881701422b0406089030052205c088888301420adc250411181422c5c3c0886a818323640888029102e028456788f7056e0b340b18ac1018224042ef894e818300a431e8816805325ac0dc80c1120600a447b819110262f3405082b7059a23640b188fb1b9d064605082b711b206441668167097e1c8438e88ad08ae06f443580d10d1218342fd877f0dbe0832068c26b04fa082c511873901a202ba0dec1910182240c16888731105064646c80a1005223dc0608903059e06444418781037906463ac820f104e0bec14c84d3020208dc11789c10b6a01f4541402991b2030448180a1056e251c0c888830052) (ReplayFast.packedGroup 6 0x191c21640998d7e026418c449f87ae108422385b10a4e0f52237c16302e61efc34a81ab19c505de0bb817d82fa1eba047c46f011d123e1e1842c890f0f0c036447b8df614da031c6fb00c5115637d867280531c5401444478e1a00a221cc711005110b63878028884f1c4c01444238a5200a2210c65f00511066297802887d719b4014437186e200a21b4c36900510d9e1b3802886eb0dd4014437786ee00a21f2c52b00510f3e298802887931994014435f86be00a21b2c36500510f0e33480288767198401443938ad200a21bcc70b00510dbe1b7802886e7174401443578d8600a21aac6c5005108362fd820c869b1e1c06d40fb81f61d52154c2b707c9042e154810a868730a458d40b5858a02d21a0c34d19450c1e20188c8808f000c02342e5829611520b4c27902d101f614c807c852b00ac22341f782f607da148c2fd09c9092606d83c8848b0bd418342178806085a10ac2c70ef904561c9811483fb06243e841eb8aca0d520f4c5710f290706316842c81870bdc06141a58c3e09120c7c01b10e9060e3118d3e812b02fc60d809482eb1bd443c86f3065637620a5c07f1676125c1ea4123859a1bb40b1812281ff091c3ae40e7930e00a2046c6b9091e1652044c523005101e603c8337005213dc1b987db0112083c10e87ef0ec61fca044c33700520dcc3ed80e3162e1f7203cc079066e00a203cc0790fba0dcc58b87da80f3073c0388e4706560182038c4ff1169013e7148662807b100c3f640398abe168200ec22f003a014200dc03d1086006c58b885c8037006c01e8843149a30ac49b8039009b34ac4204039807a210c00d893702c624bc1978a4d009e04b40268809007215c41be87170abe06642d0864700e2235c44e820f0f0a073c32a84e30d22291c44f4071865e202400d812d007a210c01c807900520df42778c7b0ebe1bb432a807b0bea150436b8986809b2b7c19d833910e100f600d804f007201e401482cf007a202403880e7060a0dbc02681cf11ae32b464e8e1909de04b4526892f12321bb4136842101fe0d5a038c03d101209cc526801a807b1fa400d803900fe125c01e86bb058a0b0c3e38a2d098500f601c804f003601e401486c51c5624c403f849700ca0be41758a3305da063404e80a70f8e102c01e889e803700e403c802901ce01c400d88430d8a0dbc04485c9160a063c38882950a462454444408986fa195404488d7009e3214251801b108601c401c8e3519561dfc7048751037215c40ba814702961fa42d1808d0982350a00dc08911ae0df4038804f007201e401482cf0306006c63d86548037209c2e4862d031214ec4928291122a0f0c003801b036e077a0c1c08911ae24dc013849f0273059c19c87f0811301e401480e700720df406d80890f02195442181fd1c8a0e1c66d893680e320240388843009e2b7c49b833b067236742434071901201e401480e70072022403888d681130dbc36288f106f234543888ed91a7901c603c802901ce0dbc362804f00720df431e86551a2a233458287110a462224208862b195638a4448877f0c0208ec2e0889e80d730ac4b4405384e63292027c37d0c720df403586550072013c2dd82fd00f200a42e880530c5a253c0c187cb02f624f46ac405386fa01e4014803900a601ac32a83eb009e0bf428385d100e222240f5852311d60b04275407180f200a401c805306fa01ac32a83eb009e16ec0d2844680d7013c01c8079005201ac404828102722174044818302da25246e0890514b62b040e382bb01f209240388c18830707040c1817b0f8e1fe43da887d111107062dd87b30f62128209cc06b13ad022603588090072013c2dd82fd01120ad421b8949077604e2044c0790052174401c82fd127a01ac4048281009e16ec47584df0112191c34185f50f661f2c6ac817b02aa266c48240898ba22ccc2d587151b56210a035c039009e16ec17e8079005217445168089038222240358b3d0f8e12241a180e6838300e402785bb0382209c3d841c1809e00e403c8029117e0696027803900f200a432f89dd09d604a626087e8811300e4027843f0f6a0b2c3f48045011213ac260406b80f200a42e8803900d623a402782fd145a16ec07384370d7e12243ea83ed0b2501ae03c80290cbe013c01c82fd145a17441be85ad034e1f1c0948889091201aa094c5bb05fa1ed41d9842719a6164a029c039009e16ec17e8079005217441be84970cd60f4c3e78b9b031a1b043238053101228b421c87c713fe01ae35f82c90c71014e1408e02809f014c1be8079005200e40948655009e2024035863d11ad048e2fa85e280d700e40738781050205b41c38b4f03823aac0918e291159013e1be8079005200e402981290caa0bf42e885bf034a0f542d3864700d607f4027868311e23d32035c37d00f200a401c80530252195403588430eb231ec46b41a580a612dc3f441298f7a162c1ea406b8072014c10a87e880a7227c03c80290ba200e41be8053101216fc035865508ae19dc13d88271132160c51d406b8072014c40482fd00f200a451386fd13e206344218a4d04f210ac46b875f1285014e44f803905fa01ac02980910056307c5b0862c81230df470c865480d701e4014837d0c8e15a470f865480a7293401c837d04ca0a0413986550c5a00ac211869c807300e41be80530caa)) (q (ReplayFast.packedGroup 6 0x846b2806798861bcc30f89b8804300641c98373085a0da42a6836700da026c1b2835f088e036c26980210b86019c29980b308fe26e40d2815d158d02ce04d8889095217fa04dc62f08d61a7a033c0210b8600641b98393085a0e341c483690a9a0d9c036847b0a6e111c2848365065e100426e84db07ca0f540338005001e0f140d985b10d76285443688431216027404d40678802036c05f84c3098e28542c380cc8047094c3eb402180320dcc1c9842d071a0e2426983690a9a0d9c036847b0a6e0d941af84470d3636d4350861f010e26e426d83e507aa16bc05e81b30a2a07940028021095628543f44019842e16e4011832309a602dc00c8b3900ce02cc2dc85bd0d9a02e4004882d002224fa05cc3d704120692059c6f101b6187c6d189b90012004400981430b9e1eb2033c019016e2f3401184d30646085c2dc840d00ce153423d86a100da02cc1f785af0356177a059c1b10d9a0d841024067816e036c033811b022602cc53a86b5090a11a405580c880cf017406d80670902121405c88b908d1019e05b821716ca050405c810b1be2019a085c9550215019e05b8b6500ce006410b85b9016e2f3401184d30646177c2de85a70d76365c00c82170b72043c2d740b98032085c2dc80db027e02e20a0c52d11f102e623485bd0b4e1aec05c413f80ce006410b85b901b60f4c23485bd027e1aec2d582dd0192342c1f8413f81b611a46cb80c88173365c3f440b382360c3200cc0b7027e174c05b8bcd0046134c19182170b72036c05c862f00320504259815102b202cc2de8929074a12541d88c15055a1afc1ec82f307120bba0acc3b91ec5054610b80190ba602e4317882d07da28520a0c019097e085a085c217154202dc5e6802309a60c8c059cab91a19006610b80db02822a8400c83d308d1006610b8141154202e434780230c5e199c2e980b7179a134c19185b901b6042c0598b9d05f6011400c85148167131405985cf1371042e0858cc9072210bc0d14141816e2f3446884d11011032601b8468816701b426285cf090a14b4059895c81731bc405bc0230646085c2dc86ef016e13fc27b84b3019202e42b98699185e36a432386db06d9032614b82628173112c06d8217016e13dc25984ff0046138c2698323017207fc0d28da9091614f205cc217016e13dc27f85b90026174c0d2815907de16ba05bc2170b72008c377847101b602dc3e083bb0fd202e425c8468817330543db40b7842e02dc25c87e8816f008c10b85b90dde11c405b85bd006e008c10b8aa109a61edc15a85468047036c10b842b004603242c5821700460f4c05c40c987a60322087c0bd0ad103262de84688047008c2de85cf017310ac05bc46901b502ce05b88f88047008c37a84d7017202cc05e858b042e16e406d81b308c6017c03387f704ba0e6c0648140817b15ac57d40b38172008c37a84d509ae10ac10b8c3701b62a840d580b3095e02f4036810b05f6131205ec2a70de60874206863f186e054405e810f073e0bec3f782290fb902f64aa87e881670a9c05980bd1c0e01b205ec05d02160bec05e40b3854e100425c80b28173008c37a84d509ae1bcc200842b042e30dc2dc80db0b5e199c347818715420a8c26288f9016702e400280b3078e079a0c3c58b0046085c61b85b90de616bc37a84d90b521aec10e840d0ad6199c100831d0d1e191c01d832f0e0a1b6c3fe895910c500ee1cb839b1a160c02011c03b00463684008862f0de500ee6d08dbf0025008e2878da10012085c23285b90c5e1a8c32286f9086614c41da8c370856061c3f4803b0045162e3f280368ad300dc0d9450f8f8e10ae10b80db18861bd427f86f30c3e12cc6d481431b761f9473a436d89161c0a10bc42b06da227431084d3112a085c27b8c3f0572391c3f284351b750db629b867906da05b45148ac10a1e218c42483230fca335a287cc930bea3794111436d88560db42874541896a2282287c5370a1e203a29bc0db106218a40158b750ba619c2287c0db085622f441887ef000621240a1850b896a23721b6c17310b20db4191854e86db142c3fd87e506d9142e45e8f3105a2000c686442b8856142c29b842b0a1e1fa44688809000614e642c88428a6f10ac28588d11bca2562285c21d0a162342298c5c31471142e42c884306da000c3f28809064625620aec15d03fd11ee2dc8f34855b33fc53a811b08f508663ef808d811a086444082ad190e21ec285852f8826063a285c2fd10fe00ac0c7803d034232bc1c942ad8bea023410c888110fe0ab443d862b0c3a2d644be887f043222044f182b0855b086455b8880843321fc10c8bcd09a221ea127c93910a508660c7887f01b606e427184ff09ee284c5ab85d5034a174c1eb86f3034221ec0b882190b7221bc49182cd056a365466e88770a162bba10cce3b0d36086412782ac834300ac7bc8670811b063c209852b096a12fc491887710de276438e83730ea602341668939126e0ad44298aeb03421e140718a0110f5068633c85b71b82311460081a0811b058c0b8816d10f6083c17e8595011a228c2498aa311b6346425388388a5718f4440452986e20dbc0d945238bea182c413858e89070dbc2164257890618ec12b450786de13ac2f783168a07045c18c4501822e10e2275c36f005113a6324868089cb1bd447686f28943) (q (ReplayFast.packedGroup 6 0x3924216414980c2218c08a887b05da04b437180170fde38644078b1710920d5403f8939070e0a14138892f1852241c4848717065e08944b3814908721b745db8c5c80c323440e780611b7e09d2176c11510f6006c20987ee848717a42f387ce822b04540ec82430fde000c424814307b909d61958c430f49090e3f781d9022a090c2fa800305f60b4477688630932134c37788d104ea19e401082a70c5e2f0424084bf114a12d424a88dd07520f141e5830907c60634226845e84eb000c42488f3059a059c38e872101a212fc4798ab31149099e1af842c822b1fbc133880f022a0c8c1764115901e099c560884905ee09d409b88b9072e28a408a886284eb09d4176ca2910c5099e12184d30656099a14fc35f0871099e14f82ef0f49090e1338de5112a218c1218a29101d090e3f788d11bca218c15c82670de2138c44a880d0baa000c17d8849048623cc01082a70a1606e42018143059a0ecc0b181670d3e341422588a508ee0f2c037871d07ea0f9a121c00310920ae44778939040e059c38e87210e72288c12180d301ca2422133c8d105da099c3d242ef98862342176c6f109ee2342174c08901650b762a68f5085630de400f42ad8c8e00341c942a3884e10b41ab811685370e4c350847304b90a4e1aa836f05d909ee1ba82ea84671e5c175420186e208020ecc86b0fdd007600e823283a704ec01f80bf073a0a9c4c0829303b2074c2118427170a35cc21c426f86ca098e1aa842c84c312441e08c151c4908862b2817b1146088431d425d86e602fc0f442538fea155c3dc8571002e205419782531a8e0f2c0c68a5d0c8e0974427833b126e33643938a4d08b2382a12ec35505f20ba4780802884a7238c25a801a84970e1c6308ac51239034e49080d30dbe0c2a123c3ad17f508a61b984210f3e16c210cc5a7020a0f5210bc2f7015e04dc0ad814a84130aac1ce4205800628a440a40af8f6e02bc15a800303cf252440a40af91ae12fc20981e7015e23fa0f4c3930859079e395886900062054182895911ea24e40b1894e82970d941ce40af8fea22ac22b814b02420494095812d1102000c40a8e290e4e09bc343824b049a091c6e0861b10d20394057414b8fea22ac22b854311ae07a428988ab148e235c271890908ae0fe42a1814b102a38a4521852b0efe079c393806f005e1edc2ce83e883d305a43fa41e78c9a15ba0a5c14b000601fc47a88810a260acc526827114d901de455845703ce01dc44082b3025a293449787f50a8609c4083820483cf22ac42781e711020acc0968805185608143fa41e7909e22ac0dc87f503ce21a449c820914c2059c3948a970e421c743b9872d03d220ac095803084130adc10b81250256039412180d50e4e1c5c3a3855f0332082210bc2b708ae0fe4484821702d633644908ba709d1085e22b83f9121227bc3fa81e90e2e1dbc0cc87430413299c051420581aa1d043b981e883cf22ac17d81e71aae055a100c1f3062d079e42782b708ae079c47382cd02ce1ca439087730bba07a646b845712120d3c25a83cb11c5079e17d8156838722ac3fa84bf11ad069649b816712421c8427382070e4d05a625a88e2829f1fd447a80171102000c17d884f056e251c16688df02ae21a203bc0030fe9005e00d814f11ea1fd474b88691c26213c596881500fe0be400b81a50aae0a0c1448701188d005e3fa8e13109e2cb440a82f900fe3a5c4348383070201dc00b855717ea0a0c0b48c6f0512146c48e40178b7a0e04132837d05f206b400b803f134a20fc32a41a5865e0cf442782c11b1d053e0f38201029e229474b886306fa01644978b2d065e0cf4407884905f20b0403f8dc9149d053e100801b06fa081432a81e906fa006c0d98173025a070c50086f30de213fc27b89d5029e22840e6847f0b9e069418a8ac6829f053c2e9834c840b0df445381e90367073c0d9420186fa0164209801a83d33a5c11141e7866e12fc00d41c3825a0e1c5b6892f1c2a0cfc06a41b380e20184621832b13a906c6497838101b609ec40941a381b612f20c3c0db0fe905763dd839c82b30bdc06182be82a30354407414784321ffa0a0c29d00aa0d6c239825a823b0d541ba842c817302e406d8679142204740f440b98172234405c889f01b602e446b85f509c605041d581470afa05cc0b5863309921bac3688920828f17d42718c8e828317d42718c8f0af502e606d84310bea13cc05c8a1111562f4c36c88f50bce05bc08288e31b320dcc24f8447031a14240e18b870b020f7c54a41058a4e0d5c22340b989e610c42fa84e302820a6c36c87a50012004c0088b8f174a12c43d686eb0d4a1a9c36886d30af604141c980b88283036c2fa84e302821bb447a410587960eac0828b4c8283036c21883250bce17542fa8679142222ac40a80b90aae12c44718d47188e27ac0a3824b1bf104fe1aa8482823b13cc46b411386e610b2087c815001a213a085c26100c62074064c03f017f0da41b3806c8173170c1b98447085a152408e8ce081370ac41b9809a816f22e41b0838b08e6018c35040b386aa0d9421c409b905a169a010c02100320e4c1b984470136135437a409b80320e4c1b9842d06d215341b3806d01360d940598009105a004400988290b4e16c42e181b28167036c00c8373072610b41b4835f06ca15341b3806d0136) (ReplayFast.packedGroup 6 0x32c0f088c3028a05f20a8c355039e0b041b785030a0d04ae2ab81b9031e0adc487812b10a624e40b58cd90ec207542bd8151153211442768689040e0a1a0a8c5570422311c3248aee82571b8c18281bb056e155c1088d7f188e299c1d5864903320fec51b86e10d61027e24b87df0372063c1b9815110a6000441c82f9035a039c461886f08ae027c3e2864708421a04509855a813f06b41b986bb0ad60e9c13d8d410cfa01b2000c2b9126e05ac66c80010f461d5c0ea823d02ee067c53b82d7013e288c0f7812b0be2242454c41d58bee18142ba8ba7146e1b7c358417788ae08f43448681033e1cdc32e8a77093617820a8c1b9039e02340388a1316b21bdc50a85f5075212fc5fd886f08ae035c38486890d02333432e82870eca1ea2097c3bf0fbd039e17c81ad118605dc5f7408d86560c5203fc08d006a06e409a804f05de1fd40c78151015a039c42782f900fe075409788ab0d8e058c16f412f8aae094c62383830702090409781271239075603f849705f20d541c98235035a08ac461880081cf02b40c487f501ce155c05687f503720adc49b802702c605ac19c82530e421c8c45587a30e9201142e681df031a29dc05185a30b42126c2f0865a81cf0e4c1b981b9050604b45268027047e0cbc19d80e7049505463fa8763109e01fc0a881d50505054615982f9035a010443481511271075622b8e0f025a20fc0ea82b318d2150a0eac2b9056605441664175923a01ec2a2415b820e24720a8cc2919b2183a046c04f1b0a220201ac08d0ffe04d40278035114e204c09681cd1c920cf201ac08d0ffe04d40ba80351026087400d8d01113a1bc43fe84ff025a2e941d98b1707061fec1978262806b02343ff87d702ea063c09a812d009e1d8c1c183870ff60cbc138828506aa054434580f30ffa073c2cd82c10b1207540388ba506320c5c036878b0902222c01a86f702b62c4c10f423380e21bcc621823284e71bcc6218b56811b02341908273149a04d219ec37303d10cde1aa8036864305d40c7808d009e0c843e689588643386409a408d82ea013c3ef808d06410c963788a13076610b4223837703ad02360c78859107202342fa860710fe1bcc3788b6714260ecc09f408d9b320232190c175009e063c27281cf12b10c5621081fa82eb05d4177881482eb05d40c783150fea04d402789410d5e04b4526892f04da21c43f38168862b04d402784ef13a225020bac04f0ffe321c440415b8aaa155c1b986be827b14ac3ff4135809e0c5418481350646088c15c894709a5044e1e48112826b05d418a8309027a0e6409a84270a961bd209ec309062a02fc09e8175073e0d9443c83090e36056a0bac315061205d417d80ce863f26042118438857b243c4b34175862a0c240ba82f7019d05d618a80cf062a05d402782bd06e6036c1928d57101a3d3c40942bd8826210c027831506120c7c216832106460af2190c309062a036c0ba804f10f20af441a8de51b7e0c820bac3150612134c0ba42bd857a088a192c0db1aae235218fc309062a0e2443c835f009e088c4218879057b0af44a08808862b0bbc18a41b589621fa209ac399072e04d43bd40c38156030c0da82c31b2d0c7667a804e862b12f429a430d86e61084216430b959e013a070c13b05ee0d941ce839906aa04e414e82af058226d40ec82e901c105260a581490c490c260c786cb0a5e0bce3fa82ef9b0a013a176c64700510bae30186ec84f70d540d4827a84670cac5d241d986aa04fc1b78233063d04161d9810483ab0dbc342411d87d60472090c32f0941013e02788f503b232bc175812103b2013c47a87ef11a221441768883053a0a9c1af8a0f12aa01b41e182a3084e0d5c25f81d50a650bb602788f5024207643f788510a3220ba175c87b0fde076400d804f11ea09a425f88a485470dc42474269825a13bc5238cad0dd2151435486d1089a0b343c984cd0dd9048602788f503b232bc407804f11ea07642778ab104d2013c47a81d90fde048442482f702ae20ba090c12104d2013c47a880f0c7a23cc0ec82ad1582191415f8adf01e20cbc43182a30a32224c21642bf88f60972090c269009e23d4407863d11e6076427788a514fe2ac465686e91246218c32286d112420d7c28c839b0242020214dc1250a4109a602788f503b2203c43d8e1904d20f6c149c12d09de25f464e8cad0dd215143688275882e1c62134c04f11ea076409684ef114a29f465689230a8a1b442268920844b2c343bf40bb85ea02ec0a589810293108c05940bb86ca0bd40018355026a362c0d4898505d60b140598527017501061b7804082730bdc3f282bf053a02ac4da411785ee385a08ac35505820dbc14982eb013a0634205406b854e170c14d406186de166a027c11510f60bb400d804f0dc6005c3f7813900d60184424835516ce04b4160836f027e10e452d880f05f20e3c51981170c320c7a035cc43102d0186027811510f60bb4030826900d50136013893706760132030c11510f601840274139809e045443d887305d901861c38027027224da027c11510f60bb400d812d0dc6005c0308863029223cc5da8d010de213fc3d283b3009e06e40c4869b0d3e173423b8383070e01bc19983351239013e371811510f6005c0a488f305da006c5da8d010de213fc3d283b3025a203c027884906aa))))) (q (q (q (ReplayFast.packedGroup 6 0x38c427889d109a04d400080f5009e05c44ec86c681c70c2c00ec083018a053c07187fb003a204c07a8001097e20f44ec8135896a2112071c14f01ea000402780c5028604d42ab816b04462274409864f121e0c0c22b8c7f0d0e17d42ed8de701c504d60a7804f02d604d4111416b80020adc0628434826b020c027800101ea008425a88130286031425f88a108ae074467781370bea17dc5d3813501c5053e07a8001195e053c40a408381061fa20abccaf0fe9020e0008059018a020c1794135826a1cc42718207006104de07a84570002050c06286811236192c09b41398002005c4404137999a04d607a8457009e0f9c06b83d107561962086c4bf0a8103d6027810d018a0c2409a8c8711ae03d43f44135821a04d417788d6826b0c24062810d10120a6426985590fd104be32388ba82570bec14c8627065e0d6c1788942822704ec00182f70dfe2052086c413021904461ad8818821b04340278c870a6904362098535021a013c6738000821b0bbc4098413030d031e063809e81f7191c5a0409f9026031446b818f10121fa400ec64505f6134c10e801c8033031400080fb05f6000c427883d0032190c02285cd013d03ee00080c5110221bc41c8441043a01142e682f90a22066c4d281e30c8e06342468702803b188421d83070c86044409b8259003903de157839c818b013c45380c481e71f3c121842904be1152062c31d01e6031429a40f3863a03140d18dc281ab208c3938c751e65031e6578000818b00040278173128e0c4464986a90576184c490871d0a1a139c07d40a58b7a1f9409c83590539021e1b28355053214644da82c11936062c1ca810d0a0e137464a405d8d02135417640358a320d7c0dc8645055a00ec21686b7040100160b880a5038900061778005006a013c0798087000206e43fa89590a322b3c427835505ee03143954001806a00140798087009e04d43fa80d502d6058c40a87f50006213c15b82fb05320df40ab8869018e03dc455871d0eea1d1402e88ff0002115c05183d118a5017617d85c308de017412e40f78b8a2e72063c8150fea05ac0b18003109e0adc25f88ab0e3a1d14063818d03da028a063c2fb0532076c01f80bf018d03560798087006a20540018937109d021e00280350106001401a889509a6310c3798b5d0bea1bd42718135009e0a3c06a8dbb046605c44ac89eb06be0dcc0898d0b010d03ce46b87e9009e03cc01a800501eb0a3c07b40f3806a001440480d585f604443218137017d021e21684390736191c28482650c4a0e1463980f314d5019e17b8066800b013c0028373006a05cc0438cf5114e23fc1c982670a9d021e00280350042013c0b98087192617d46f28a290445021e02788a71025019e1c9800f027e0a7202dc5330f2e13aa002c005009e04ac027800501a9003e097839712660e62002c05b006a04d402780051aae003c0b781b91ebe22ac4c9884b109e05dc47f400f801e05d440a400f800621640ba884e800b013c6ab8005009e06e401a805b0aae003c13780cb0c8e22a446a8c470ce9003e02780351b3237841464005809e00d44098859000a032c3fd4005809e04d401a805b1026216400182fb054e210c2bf800f0bea34043798b8307661a7c23b808700ba04dc507817d0009003e495804e800b00d42bf82a708760bec001806703620da405f8367071a00fc4478005001e03d40db81da8363255450784870859067e14b839c82fb1acc44785f3001e2182097c36905ba02fa02dc04f1aae04bc02d417786aa030c3f282a3053905161e180c2825f0f6c027816f0d8d016e01a805b1026032c02788590ff5032e06183c304dd030e17b836506aa342c10480c300d901fe1ab82a5130202fc097405b806a000c02784bf0a7100d609a804f006a016c03f814510de05dc0be87df06e6115c30386810c8e06e40b989370afa20e42208555035a032a0becd57009d05de03f87df026a01fc027805b02ea220401a813500fe013c02d818f04e62d9c0b9893710720d5417c84b505820dbc28081d882eb18444be415196ce1bd20a2c04f00b605cc1ed86c6825f0f3c21c409f939a207203fc05b006a04d402788a7013e01fc095ccf50fe9035642c812a813f00d40568135009e016c0dc81b1065e073419e407f82e633d40e68859109e0be40d68939008221a202dc035037204d4027807f00b6027c056821d025a006c3e686f10446138c1c183871c4608fc0ba409f80b601fc01a8135009e027c06a807900350356096838707060a1406a81cf0d16088a06ac12d070e0a141388383003601c406a812f066a24e40b58145099224245364145802600443b6412f80e20cbc1118685025e1bdc25a85f51226324c0b58909120e1ca463489210ee63184123412f89ee36ec008800906aa0b044a240d5803601c40968383065e0e1c142827104ca04bc111833501a904be20680610e7e18c43a7412b866e1f6a065c4970f89027e02d8763009d016e03f8035026a016c3ef80ad043a06e404f883908820d5424b8325031d027e056821d12f20b3c0c787cd1a021bc427f8a130766066c34f847700ba24b4216842706ae14ca02dc18f0cf201fc01a8135009e1f7c0978497013e04ac41c835502a2214c15c81bb10720be40278557037219e41ed8457042235fc1e58a6718ee0eac02d818d005a) (ReplayFast.packedGroup 6 0x48e0b18122826f0b2c17081d505ca0c8417987e0809f013c3fa412385c20b2c1cb410587260c2c00b40df84c6033c082826301be0b2c3ed87d702861fac6ca82b5129104161c882e104c60b2c146821b050605cc05687db0fc6050c22b81050fd504261888838820b173c1bf40df8722033c165820f02e2086c3ed8367041e0c5c1d480790286037c27181090fae1f8c3f984570326081c73340df841e1bdc0808310809f1b8c1c8804e813704dc056401d859600f41c9801d013604141ea404f8fb6048c10a804f01be2b043eb40df851a037c25883d481bf0b841b982cb003a06c42d3404f824608541bb80df05fe19540278c7b028d013e146837305960b840ea8d5d0732069c240804f09e60224532840881bf0ddc3f980df075f18f43eb40df86e60b2c17081d50732120402784f3011210dc21c84e106d2037a091c1230fb50eb67228c2b056632b465488c682470adc4a58123071f32b43c9412386ee0adc3f984ef0c7a048c17087d6842b08541c7884f1c2622021c7c43d04c7016410ac263075a213c1d784128107020c5e98235071d020e165839903d6085440081c50592020a1d7c14302d106c617082cb05ba06c42f3817d08a50eb621e82628757278c305839f9582204a1ccc1b1049608d200cc2710031098e13187f4872f0b741bf81b084c7098c1c8c163126e1f6a131c39104c61fcc1cac60b13c5098e700826287231fd41c88395155e13c43f9847d0fad0e56700834a87231fd41388caf00310e3e0c88170800332c400041d383a60002130c2610001095e12b8000871b148c00042698a6e0002110c22100010016002826883430684000438b8e96000201ec03d000107ae0f58000870b1a4c00040b181620002124c2490001060e0c18000870336dc000412382460002005c00b00010dfe2c1800086f323ec0004377929e000212ac25500010dd648a8000808f011c0004371904e00021b7cacb00010db62cf800086630014198436b8c760002107c20f00010d9e3ac800086c317ac0004085810a00021a7c005069d0d6e2c8800086971054000404b809600021a4c8a300010a461488000867f1c1c00041c18382000219dc781000105ee0bd800082030404000433991660002150c2a100010cae44c800080fb01f4000432788f20002192c78d00010c862828000863b0dac00043199546000218bc8b700010b6600282d8862b358c0004311894e0002185c8c100010c260028cde860f32dc0004303800a1c5a17ecb2300010bce28f8000852b0a5400042f1945a0002177cd2500010aa600282a885db3de400042eb986e0002172c43f0001086e10d800085c316fc00042df92be000216eca3b00010b2e17e8000855f1f2c00042ad96ea0002152c8e900010a762dd8000851b19bc0004287900e0002015c02b00010a0e1bf800084e31bf400042638f92000212cc005182107f60fe800084a7354c000425197ba0002125c7b10001091e29d8000848b1e9c0004243983e0002120cb45000108f639a8000846b35340004233888a0002115c6570001088e4e08000843f265c000421d9a4e0002108cc630001082663280008403190400041fb972600020fbc005131907be5e6800083db00143ce41e38e7600020ecc4f9000107565018000839b15b400041c98c3a00020e2c327000106ce31180008363164c00041ad8b0a00020bcc179000106060c080008347171c000419b800a0eba0c8c2cb0001061e31a800082fb0ef40004177878200020bac58d000105ce2c7800082e31654000416f8b2e00020b5c5670001053e2b28000827318b400041378b92000209ac629000103d61db800081cf172c00040e392760002008c0010b7a0bf4015803d100e18b42c683d511462d0c60a89fb014e25c426f801081ab12045bf40c9800216f412282f505c9031e00082fd0b2a08a46a640c580020dcc17e802b0c5a0e4c4a7803d04a216aa007c3730726003c133829c813f00042df882705320bec0f280c90739020e00082fd114607dc0fd83a50ac61afa027c08909e61204170401d80020dcc17e802b007a0e4c4fd809a8033000425d802b0c5a1914058869a802f000417e802b06e60e4c12e85ab0b4e111c02f82ab08f628f41ea83e5196d00162b88001800a03d40008caf002d0016062804f010600640c78005108611b400e8959110e235a002c01901ea00040278143003a031c002809f1662193c181819902c231fc2fb8190818f0adc027894101ea00640c78083003a235c01088d50002050c46684b9113e115c02781d119de04dc5d3877707a20f8c2bc8936803b006407a804f09de321c17580c68033020c07a8001009e031400e82cf01aa039c09a86e301c6256442987ff08820be46e4808b10fe25e400c40e781aa020c00e82cf01ea000402780c50b7a04d4071895910a61ffc22086db035a039c24b851110de0f5438186470392276443f4135800203d4657813881ab007404180c501aa0a3c25a82f701ea000409a8dc9195e0a0a09ac04f05ce321c47140d58106007400182cf01ea000402780c50e5625641118135102a008425a8813101614445c083490696276406a4135809e0314395822300021b6c53e80f481ab388400080d501e9007600e883905de2204071816b10a5038e06281b300010076041804f018a00740b8895915ca)) (q (ReplayFast.packedGroup 6 0x61c0d989b9090213dc24a81ad007f16a405e803e80630dcc00782cb0de23404018822909fe3aca034c32304ce0a2c41a8c431b7e36ec5608ba4806f003c1b980210022006416584bf05c2075416883d5055a16a402a85a708ea097c12d8421017e01b44dc8419087100c61b98011001e0b2c3788d010de613fc4dc8421061a12b42f940138032104c00980110062016c00b8eed129100c6009800f0042006425f80ad00b600c40a188a110be158407280e9148d00c642289d91079004e007802106fa0044182832310f2016c0098017006217d411689490d521abc15d82b7108a1da46e08553137e1f9c3298c1880633794007401784161fea009c00f05a20062008c00f006200440648367041e0c5c13480190caa3aac00b8413002604b470c892f0ffa200c199833508ae1c9c48487710e62066c10140178062003c00880c906ce005c74b8b2d0ff900c6007820f062e006400882690062104c1b38655006e38640a340378ff61ffc58b87fc8063003c1078317006209a400881cf011a01a403888471426362427184f7025a291c5c740318022005c007803106c23a5c0844031906e384c429401d8ffe3a5c3fe40178676003a008c085001f00440078031006e09540a380171da60b3c32a801d060a0e1c48280f90946205413f837b1b81007632a801d00ad016e25a8018806f00dc02740538c7a1ff201bc00f04aa00c40088013028e00dc32a8053102a21a4140871f0685014e0188011001e00dc32a82550026051c05782b3190a32a46568053057204da029c7fd10ae2f3c52187831c3e09343ec403786e60b2c1c9802b02720ddc36485a70692088405a83a280270dcc16582c101aa1afc00981eb0692064400440318032104c008800f04aa00c401b805300af061440a40538022003c018803706ca0cf412a801d102601065148866806f0d9400c84b505ee0dcc16582c101aa01044da80a70156016c6bb4031801e004400c8217001e004402980190e56025c6548255006e13bc53e8ce51b3a08e2013c1ab05bd00766748056801f003c0274017803212fc041400f804e00440078031109e220400b8b1710d1005e00e801700e72b0440a403180e600c404186550c160412041c37300320b2c1c9802b0b4e12d41ea4073803a3d5432a401786e60b2c17081d5002e06c42108179074a1afc21b82c9046a0ffc2298174803b0dcc00c82cb072600ac2d385ab002e007424083270a5212fc79d8028802f0b2c2d38019097e075459e809307a9003e0138011002e213c00782b706e6079c47f81c300bb115c017c1230599005e0138011005e3bb40078017007a252402bc7ab0ff900c64328316802f3d54056400f8032005c17d800e805f009c008837306be07a401780af007a33a4018403d873e2132017c2cb05c202b41c6897c804f006420980570022009c434807311fe213c58b8881007a02bc455881512460adc1668a311c522fa439487530ee600bc06b819b07ee106c47780a0805f28c40178e950e65009e02b801100e623fc4278373018a205405788ab00ba220401381211c3d017603988ff015e22ac22b884f0a320adc1b982cb059a058c041851906be1a14240893d0d7e10241a483810bea017202bc0190826004402b80730caa02bc0638eed023e04f41598cad190a32a409b87fd106e0a045224137968e2f5208fc2cb05c20e34082c91f10a60eb441b40c780ae01cc32a8373018a04f470c80318062200a062c2cb05c207541b8832b112e0e6449e83a080e709c414380c480af00642098057020a32b40398d0d02ca025c6428ca91241025e53f886680e702bc165835f0a321a14039886507aa0d24049ced11b2901ce01e837305960d7c28c868510ca0d2403983a502c61afc15a82cc80e70dcc1658349018e24f42044057807a041405788030062204a01fc2cb0b5230342d3403188ae32b46428ca90f060b6439787a101ae00c402b807317fd00f61b9801905960bec17081d506e20a641cc81e503ba120401f81ab034e1afc05f806d1a16102404b80930832047a00ec2cb005600f409b40118022085400c801d11023a5c4348325165a2052057c4bf0031004600c8215003a00440578412830b28a443440af8032000c40a84b511c60bdc2de820510d226d404e8adb0d5e2522008c2150032000c00e8815015e01bc25a872b002221a447f8ba901bf0ae471482e2809f104c00c401d887a00660278019066e0072064c255028d02c60c381b31d65014e165839302720a440d0401d8032013c3fa80df01921f7c05887d700a61fcc0158b6109760072064c5bd06ca03243eb8ce903d21fca06fc7f50162013c2de82cb01be17d40c881c51c8e035448f87dc81bf1f5c02785bd05960d2406f8209030902c612a804e806f16f41658815006e0d2406f86bf002712041d2822b035e05ec0fc8012806f17d40c881c5123e2e9406a87fc8033013c2de8037009e055c3fa80590d9e03243eb801919d21fcc37385f50161006602c80c90fae00640c2c63d0fe502d62de82cb062e05d405a83d481630c5c06482cb005602c41c581750d9206146ac420985960d241bb817b074a1afa09bc29511360c1a05ac0b50469037e1628c15058205c47188208809f037c02780cf0fb60adc09b87d71292021403c87de826f1f6c1b9813704d21f8c3f98457126e) (q (ReplayFast.packedGroup 6 0x4c407b4067808a00440098003097e02440358808808b004400984bf00060064042801911aa202431b832300cd004e0088019011e0214041801905a2011417d80e71086217449c8163173a07844c0818d0262004a035c0090c9e01aa048c0850031023e25f80118fd2006404283390646008c1b78e75002101ae1ae82770d0d019e175801880cb0bac0564061801220240a68842809704d42bf81751a02012a02ec13b00060bdc07081488033017400c84c080bb1fa425d80198032017446b405b80120d941aa8519160d006600c805b097e002400184ef155e29fc01f885d028a04fa02ec4bf0031016e02e801907b6018425f884306fa11a40048197001a29fc27789d10dd2016c51082db0d4a1a9c12687e70b4628bc24e8a0c80c3006425f880900320e3c1b6405d8972006202dca7f09de1ba44e886a5108600240cb8a2105b6168c3dc8103079a0d4c3b58778805f05ec12840198fea00643f480f509de1f5c017863d19ca1fcc0b181a303c500663f48009064203d407384ef00b6019402e82f500323ce405682a7199208743f082c5195e0d5413d89b280bb03d427787db056e0b3437681630bea05ba02dc4b30fd10156004836505ee000c0cf80c2809f040c517404b8d66009a017cab10fad00ae1aa82c100c23aca013c6bb029e3aca010c4950d6a125444686b909020e941a481eb03223aca00cc2f50642039c14c8371043a077410f8d6d074e06a435989b280230c8407a82fd092a06041d2400f8bce090a004c009031e003c008800900320b3c0108027010900a640185771025009e31b846c804316f400482cb0582394c1ac832301310066004818f00220024007801911ae000c004802100ce0242010c003001200a401f40198022003c004801911ae000c0048021014a0242010c003001200fc09d82f7005604e4322815d0fc9006e162836b02e1003e004818f001e006c010802f010a3bb4013800900b9010e0c38dd4805f0c8c37a83150625009e042837300120b2c1708027055a362c025804f06d202fc4c08043005e090c0d989b909ea022437a838904a610242448a650631010e17880550086023a027c37308720c3404489b880970c8c1af831f073500860048021031d00be0bc82108043006c01080090106003c00d800905960b84156802f05a21304121884303660024189888910ba12dc1a383d502fe0cb2017c00f019e006a010c009010a063a00dc00f0012006c01088d70012063c017803e8043006c00488d7001e00240c7806b015a013c004818f004e362c04f87e880370024007802111ae002400d82cb028e00fc025802b01060802025c009025100fe02d88088043002446b8009031e003c01f82e10012012c3f4802101270bec15383751066385c177814080970a641b882e100120b2c3f482fb0396090201fc04b015a0e5401f404b801e0a9c700804a8123202467488d4805f00ac01780908107020c421409186e60b2c1c98218811b182c48f885c80430eac421401386360332007c009031e00244218013001e021400482b70042020e15b805d92922022010c02106e60024056808300ba227a041c0090fd20bec0138d0b06e60b2c25c8045019a02541b4811b0871003e00488430012003c46b40698bae0d140608c60805f0e4c15f82ab04b9003e0098009001e2024017805b8c7a2352017c2b7129200a61c9802b0272191434d402786e60f24013400f8012235c0078cad0f26146453f885c801f004c014838f05c20dcc00482cb007e227c1ea800f04e2169c2fa80ad0c8e3732014c02f015a00a4027c60b159900a601780ad06e600241a585f50322071444483e5007e227c22b891f0d022174323835f005100fe004836d0fd100be170837300120e4c15382670d36037442e40138012063c00c80210012210c23488d5056e173c01f820f0026227c4a48457005e202201fc00910860adc01088d508d2004425c889f03a200fc404819307e61bdc2718207065100fe4a582dc806f210c292885c801f00241b88299001e0d6a00cc009147d004e165829d01e5004600487e8801f312411b40098026095400780190b7a00dc13084ff002200fc15a82c3058a013c004894b0479013e4a48798807f004c00785bd15d600de00980370d7a0b0c16283810742125201bc00f002616f400c80b10de100c6514885e803316f424084f715020c6416283810811004e00c841300b600c41b980130022003c057826907aa19540278069007e13fc04189b9001200dc7594083859606cc114403f80d202bc018800f04d2013c0098373002200fc35e808302123b4c52640838dee07ec0c38eb2807f01a40578031009e016c1ea8373007e12541658235035a08a2034c0af0062003c134804f0026195402d83d506e6004424084f706320e0401b803f16ce1bdc0d68a14807f0b2c01f404f802600c400780af04d2195402d83d506e6004416582e103aa0a942d381a708420e9418c804f046a0abc0c380371371013e0188373001e0b2c17081d500b602bc1ea82a5034e0e9418c8013002213dc21b8150806f0b1c16488730f5d00c6027805b0026003c0188017015e051c1348090806300440078013003212fc1708269055a195401b89d500620c5201bcc43006321cc08440138032104c007801100260dcc02d803700d20b2c05783d50062) (ReplayFast.packedGroup 6 0xb4471880b01360a9c014402d8fd20004258402b8022011c3c88009016e07243dd40298d9e1ba44f18cc1083e17d434d86470e061c1426581070e4900660048001102604e43228007027612dc405809b06e2000c17d869b00320e72003c0011026012c3eb80090c8a04e404d824703fa0dc434d83750752112c23983e9005a07340ef82f50b6a097c0db8231000e014200cc3790215004e0b3892080030004009801906ca0d540148085087209bc284864700560bdc01a845718c213f43434035800600444018a29124e215a015c01900260cdc014c00900320004009802900560bdc01e80351ca6016c08a8212806b002422b8035102a21a449c816511ae2a5c25a876f11c60f2c6bf8c77069e06fc5ec403594fe014a015c02900021f5c31e87f48053002400c80010cf2004c008800305ea01dc7aa80870f1100660008013002200640428029010600d422b802b0ff630ec13b8d0d1bc21a22015c009010a115c473837d005624dc0b387210e3a019c191804f0ff9019e621831504d500d601a883c8053004c00c800100ce002404282d100d6115c4738eed05f60b340b387210e3a2a5c3b78069106e1794014832f017e034c03789090063049439340298012115c0148031108901a6004808508ae0b4417d807300e2013e03485e501a2013a039c32f080a02fa038c00908ae00a442f8031879600c41a7406b80123bb4008883d10ae179468681670e421c74068806b0d12183410686df124101ae390845108ba288c069404f8012239c0274067803200043f487db0012021400887e308ae239c49b816706721c8438e83230fba01a42f280d1009f207c0d2403188ae107448484fd0d1100a61ab807f08720e74284813280330004009801106fa0064018803d009e002433c84ef0c7a32a46428cad14fa00a410387fb0d4a175c15e404f8012213c08788150ca200ae0158008807b0044455863d100500c600880310077002422b807709de32a46428cad14fa081c2a286a5024a259c5fa8c78806300444558f5500220dc414c8a7f09de215c376835f0a3217d4018862680330004009837d0032012c22b80090fb61f5c6af802b832e03c43728adf1e82013a00cc011001201dc27787e3195229f46428cad040e291c3ed86a5024a0af2000c0090002004c04280110056006400182f706ca032c13788131152191c4a482b50d5a290462388e080330004042803d000200ac00c81351bca3bb40f7808512920b3440481631a0215fc5d28493047900d656088028057000400983370002004c04287f3026a3794776802b1e560b32015c13503de026c153869b076617f2000c013000200ac00182f7006a23fc40984ef156229fc02d8866806b002400180ca80570004009803b005600d41c78073109d00ee004837d1026213400686e515be03c44918103049a1c843b38352806b00240098001002200ac09c8645007622ac4278815056e065c01a8869144238a42218885144500ee00984ef14fe1ba44e886d1059a058c01d88370ffa01960048d9d001a1e8c2ec865a80770d7c28c8855007500ae004801105f6026c153802b10420f0c685402b8012004417d809b054e0e7441083b302150006000838f0fe900063f9801300020d543f480650fae1fd42778a7f0dd238a43ee82390a32062c14f841109ba00aa032c13900220bd404d837103fa038c19f84768003004400987e90fe6191400087d70fea1f6c53f80350fb9000609c809b06e207f419f869b02e611dc1e1800112a10116004864f00cd00c611781f31a15006617d8070802700240088013059e0064018889f008a0bdc2368dc9119a394c31b8084806300640098031008901860048b4d0d56311a018c009002212d417b8003006206f40358101110e138c0308dc908ae081c42f8d5f01bd018600488a10116215a018c009096a0bdc0308dc905ce238409a828f1bca00c2030c003002222a44018135051e37940b680d8808b002400c801300ca01140258d5100c1011602287f280cb002417a804b1b9201862d987ea809700443f14019947e004c0ab800900220bdc25a8caf11563724471401782d605ec0b94013801200640098065002e210c404806101e2235442e81351bc9005e00c801300ca005c0088085009601ac3fd404b8012193c006804b1005005e00c801300ca021401e81351bca3bb44a484b5002d019600482fb00e2193c0dc801106fa019444f884308ae012c34381010682138c2ed8a4680e3002400880ad013604d40f782a70d461094224406580120bec00880650c9e01c403e883d00cf115c0b0806680fb050c025810c80e3002410784d300e20a641b8831d044608bc02885b500f901960048011015a026c09a806480cf31fc34388e70c1a17ec13e8b5f12ce0494630404b8012193c0254065854e15fc224800a8027006400980450fe61f6c004814d0fad011609a80851bca008a009c0190fd21f6c00480130c9e00445f280450fc6012e49b84571e5a31fa022c0090c9e06e4008837d09a60404038829906e2138c27b804508ae291c34383410bb501165c7873f10ad004e056806501360e14191804b1a1a004c11a4019947e055c65784b50d19004e0b183788023004426080110032004c00182f7008a19e4033808506ca09bc0598647011e12fc25c81d70de217d46658808811f)))) (q (q (ReplayFast.packedGroup 6 0x2a002c011000a0044277812d125e0e1c2a2807b047e056c4a6401380120f2c09c809b0312091c1b883a902e60f8c2aa844b1a46311a008c00110261ffc1c7800b0002002425f886f013604e41238371067e092c00b817702e62d643d786bb099213bc53f8a7d0dda214c368888b03da02a440d841c801700040c78013001632ac660801109e20892008c6e902321bb2005c5350026004400c87f5025a296c3eb8dd70002002c32a809b026a07bc27f8e7507660dbc33840198022004c002c12d09de128c0028a7d195a0e1c2a2897d0da209e413a40138036004c3fa820f1019004e004801b002632ac6428e350efe382425d87e3096200643f540138002002400d865509761f8c25887eb0796004c65587d704b238a411c841d1121006e008801b00f21fd200dc01109de00143f180f50036386437687d70bea0dc4073816e8037000400880050fc6195412282930fad004e123822703f9004600087de801f000443f813504e607bc680810914260d5413083b3023a08f409f818302aa07fa006c0010272000c0f78d0106aa284c130814f04ae006c0ec400b80020162003c0090cf2026c09c81fd048e0dc40c4824502fa0de434d847700be018a001c0010cf204241394001801200040088013000e04ec005800300aa009402e800902760bdc0a5805505d20d540088043082609bc013800f16f1002e00080070026002c0068023096e007a011c0010052001a00fc011003e02142098082803f0024455810f102a238c3238197003d00360008013000e002417d802306d226041af8eed065e074c0dc800d05f60b340b18ae903b5008e00482fb03a604ec1ce8981084612dc21386470826033404e8011001223346ba889e8017000400380130016008c33c8413007d008e011802b06be104c046402b85f604ec1ce82651302108c21386471021008e00482fb03a606e409d8299073a0cbc2f6800d882611b2005c02900160034560815e801b00a4004800d065e2b7c011400d8022008c00680298826210a006c009032e003432384270112149c21181c1005222a400f88e0805322ec239846700da00ac00f80291b5100ae5c78029829e07d2011c15f001704ec04d82fb015a002c555401f80120f2c69682d305ae299c19786ab0b32109a003c0010a6a0004009801f01760ebc003401f8012001c00880011c6a32143f484b10fc61f6c3f5893700330f2c27d8cf6800f00440008013000e007c01180190fe5008e00481b912921f8c01187e90d5a04fc2588647188e1faa00cc0090022248c16780190fc61fa43ee84b105721b543f583cb0166142403084a501fe03f4187401986aa0d9400c401f8002004c00381b90602007c56087da803f002400887f30c8a209468687e90fc61f6c03284b1032e157453387ea800f1f5c40980130002001c0088365008d001e40982a70002026c1ba8007009606d43ed8009126e058c0b387e90fd60f2c38e83790e5e391c73c84f3140d002e1538011017e11cc00586a101720ac200cc2a312a5004e004800106fa004c00f80290032193c0a6802b04ee05b45148dc1038e1a1c341819500ea17d401683e10e9a3aec1a886a5020e2e82016c0111156379442b402b8012006432781b900220df404288ab021e0bdc63e84b70661006600c802b11fe0924020402b81b605b40dc80571582213c1ac81171d06056200cc08511fe1914042813b0056213c49a811710d21b6c00c402b801203c456f846115b100a600f8013000218f4014816d059a0aec4f186150c0233da014c0090d9e00444f18cab155e00a44548e29061209643c78b410e060f2c083851c8053278c2fa86cf02761914014802b0032045a015c413006d00a6322881902220cbc2398a631681007e0008535002618f4009801f19a2180430a892319ed007e004801100521b3c4f186e91956107c0f6823b0fc5006609c832f06c622e43828473025d004e00480010022006401580130c9e007c0168803079635d4028874c805b004c00482fb0006193c09d8011005a0b4401a83cb191635d475d874d1d8a16942af832f05aa06741ce875304ca113c3c14035801220f45f28856805b002432788ab109e0f2c6ba874d05aa169200fc001003200ac00983950059004e016881301b6004c01a881480270024409802d0276004401e880307962abc2718ebf13c617d400987fb05ee0a24284801f089611cc2a883e311720a5c34b83a902b2054c0b7403d81360a9c17d8e17065e278c2fa80fb0d3500b6004813b010a013c01680090c9e0044367803d10060f2c5b78d7500a3169416a87fb05ee31f201ec00900061b3c32780111742145c6428e350efe1dc43988751033600f467e883c809f204c0af80090c8a04e404d81fd00060bec1b881cb06ea11cc07681dc8057000429a802b072a013a015c04f0032204c3eb800101360a9c01585350d9e278c2fa869b0c8e1c0c28b87db0027278c30a8cc1002624da027c7d7000214d40048019000e193c3678ba10a2e321471a877f0ea200f43ed800900220bd463e87e2807b00241548199007100660048001003219e4014813b096e202c4898be510be00f41d582d111c500f61b88519025500b60898815109e0dc45f28461025621a2014c02d0fd500660008813003200a425b880b006b036c04d809280530064000881301b6) (ReplayFast.packedGroup 4 0x1440a84bf00ed001e001800b001200040088013008a1ffc00b88390882001c17c8163022a093a00bc00900020014440845711ce0c4449b81670e42005c2718a47040e00c200bc00b00020024002888108ae12d437b88770bea0f2c39b8688802700043ff800511020dc4003831109c9001e005800900020044002888108820f2c6bf8a9d1d8a0ea416c8a15047a116a001c0010caa001c001812d002604d40f7838509c613fc00b8ba5029e17541768803070e0e0c13c8545069a113432383b302c22ec200bc12d01360ff41c34013801600240038003000a205425f88ab149a013442782e705f2372408a8bab10d1000e000800b0012001c32a80050ffe004444081ef097e026c00781f7000613fc33882e70c8e2f7a003c0010caa00141198007025a004c0f7889d070a138c27f8545069a112c0fe801d07662e92009c00b0002195425f8005102a22ac0098168800f000400287ff1102001c0064005800a1b8c00b80190012290c09382b3195a32a46428281081e259c3988651032a387c3e94019800214aa00bc005002e13bc096897d149a19fc2a240158016002400a883c802f000400586e30ffe004425f803a800b001400584bf118a0004004886f09de32bc53e8e290dda32b411c878f089a1074040853d07960a6a008c0010376)) (q (ReplayFast.packedGroup 3 0x49419440078016000400484b5001a101c43b40058002002c0038655000612fc0968387070609b400281ef09c614fc0838870800b002c004812d000a22ac4388107020612d465c88e2801b00bc01040078016000400486550006001444081ef09c6284c0a785d5054212d443b8e2907962a743bf844d1882003c00640038006001c0968dd7000e000c0088013100600240968387050a0e0c11f8909099e31841e58ec5192d004e25f800a8023000c0038011001612fc096820f002600544d38a46802700240968387050a0e0c11f82b7126e30ac181873d033213ec3a4803914ee028c324849d15cd004600580090006) (q (ReplayFast.packedGroup 1 0x38246e081c705761d6c0ca8a9703e21cb402480eb01de291c0194007800a000c70c8009000200140018019041e004c43784571abe001c2718a47040e) (ReplayFast.packedGroup 0 0x30002063a001c00b0826000c0028007001209dc0b689491452)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h3 h10 h14 h26 h28 h30 h33 h52 h58 h59 h60 h64 h108 h122 h125 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z3986,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,(R Z1072 u69 69),(R u101 Z1891 101),Z2762⟩,⟨⟨(R u71 Z364 71),Z4077,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1200,(R u121 Z2096 121),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z720 7),Z4164,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1444 u90 90) u124 124),(R Z2377 u78 78),Z3231⟩,⟨Z906,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4005,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1111,(R u37 Z1915 37),Z2783⟩,⟨⟨(R (R (R Z514 u3 3) u9 9) u12 12),Z4106,(R (R (R Z514 u3 3) u9 9) u12 12),(R (R (R Z514 u3 3) u9 9) u12 12)⟩,Z1223,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z2910 u128 128)⟩,⟨Z758,Z1528,Z2408,Z3322⟩,⟨(R Z943 u3 3),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨Z185,Z4040,Z185,Z185⟩,(R u7 Z1139 7),(R u37 (R u7 Z1974 7) 37),Z2803⟩,⟨⟨Z577,Z4124,Z577,Z577⟩,(R u121 Z1274 121),(R u108 Z2267 108),(R u121 Z3036 121)⟩,⟨(R Z806 u78 78),Z1563,(R (R Z2459 u64 64) u176 176),Z3390⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z1758,Z2679,Z3916⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4058,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1175 71),Z2035,Z2834⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4143,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1381,(R Z2325 u125 125),Z3129⟩,⟨Z859,Z1584,(R Z2511 u33 33),Z3547⟩,⟨Z1020,Z1825,(R u37 Z2714 37),(R Z3947 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3990 u42 42),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R u101 Z1898 101),Z2767⟩,⟨⟨(R u71 Z368 71),Z4084,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1205,(R u121 Z2109 121),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z728 u143 143),(R (R Z1469 u30 30) u157 157),Z2382,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z915 u90 90),Z1633,Z2583,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4009,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1119,(R u101 Z1935 101),Z2790⟩,⟨⟨Z523,Z4110,Z523,Z523⟩,Z1227,(R u108 Z2201 108),(R u57 Z2925 57)⟩,⟨(R u14 Z772 14),(R (R Z1547 u78 78) u90 90),Z2418,Z3327⟩,⟨Z948,Z1712,Z2625,Z3825⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4044,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u7 Z1146 7),(R u101 (R u71 Z2000 71) 101),Z2807⟩,⟨⟨(R u108 Z591 108),Z4130,(R u108 Z591 108),(R u108 Z591 108)⟩,(R u121 Z1280 121),Z2276,(R u121 Z3040 121)⟩,⟨(R u1 Z817 1),Z1568,Z2463,Z3427⟩,⟨Z997,Z1765,Z2686,Z3924⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4063,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1184,Z2052,Z2841⟩,⟨⟨(R u14 (R u10 Z659 10) 14),Z4148,(R u14 (R u10 Z659 10) 14),(R u14 (R u10 Z659 10) 14)⟩,Z1388,(R u14 Z2339 14),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z871,Z1589,(R u121 Z2525 121),Z3610⟩,⟨Z1025,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 Z2732 101),(R (R Z3951 u12 12) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3994,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1089,Z1905,Z2771⟩,⟨⟨(R u65 Z424 65),Z4092,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1212,Z2148,Z2892⟩,⟨(R u71 Z740 71),Z1475,Z2388,(R (R Z3260 u125 125) u128 128)⟩,⟨Z921,Z1644,Z2590,Z3754⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u12 12),Z4013,(R (R (R Z162 u2 2) u3 3) u12 12),(R (R (R Z162 u2 2) u3 3) u12 12)⟩,Z1125,(R u101 Z1939 101),Z2794⟩,⟨⟨Z531,(R Z4115 u42 42),Z531,Z531⟩,Z1232,(R u108 Z2250 108),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z790,Z1554,Z2427,Z3353⟩,⟨Z961,Z1749,Z2642,Z3871⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4049,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u71 Z1161 71),Z2025,Z2813⟩,⟨⟨(R u14 Z602 14),(R Z4134 u42 42),(R u14 Z602 14),(R u14 Z602 14)⟩,Z1353,(R u37 Z2285 37),(R u57 Z3110 57)⟩,⟨(R Z833 u145 145),Z1574,(R u108 Z2479 108),Z3491⟩,⟨Z1004,(R (R Z1791 u3 3) u33 33),(R Z2697 u124 124),Z3932⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4068,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1191,Z2056,Z2855⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z4153,(R (R (R u14 Z676 14) u30 30) u142 142),(R (R (R u14 Z676 14) u30 30) u142 142)⟩,Z1392,(R u14 Z2349 14),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u26 Z879 26),Z1594,Z2541,Z3635⟩,⟨(R Z1049 u5 5),(R u108 Z1853 108),(R u101 Z2745 101),(R Z3955 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4000,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1104,(R u37 Z1909 37),Z2777⟩,⟨⟨(R u65 Z431 65),Z4102,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1219,Z2183,(R Z2906 u128 128)⟩,⟨(R u71 Z748 71),(R Z1496 u125 125),Z2395,Z3318⟩,⟨Z932,(R Z1655 u128 128),Z2594,Z3811⟩⟩,⟨⟨⟨Z181,Z4035,Z181,Z181⟩,Z1129,Z1958,Z2798⟩,⟨⟨Z540,Z4119,Z540,Z540⟩,(R u57 (R u26 Z1242 26) 57),(R u108 Z2258 108),(R u121 Z2942 121)⟩,⟨Z802,Z1558,Z2434,Z3384⟩,⟨Z970,Z1753,Z2646,Z3906⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4054,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u71 Z1169 71),Z2029,Z2829⟩,⟨⟨Z638,(R Z4139 u42 42),Z638,Z638⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2311 101),(R u57 Z3117 57)⟩,⟨(R u65 Z849 65),Z1580,(R u57 Z2493 57),Z3506⟩,⟨Z1015,Z1817,(R u37 Z2706 37),(R Z3941 u12 12)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4072,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1196,Z2064,Z2859⟩,⟨⟨(R u7 Z713 7),Z4158,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1428,Z2366,(R (R Z3210 u122 122) u128 128)⟩,⟨Z894,Z1600,Z2560,Z3651⟩,⟨Z1056,(R u37 Z1885 37),Z2755,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3987,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1073 u69 69),(R u101 Z1892 101),Z2764⟩,⟨⟨(R u71 Z365 71),Z4078,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1201,(R u121 Z2100 121),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z722 7),Z4167,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1446 u90 90) u124 124),(R Z2378 u78 78),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z909,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2573,Z3668⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4006,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1112,(R u101 Z1932 101),Z2784⟩,⟨⟨(R (R (R Z515 u3 3) u9 9) u12 12),Z4107,(R (R (R Z515 u3 3) u9 9) u12 12),(R (R (R Z515 u3 3) u9 9) u12 12)⟩,Z1224,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z2911 u128 128)⟩,⟨(R u14 Z761 14),Z1530,Z2411,Z3323⟩,⟨Z944,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3821⟩⟩,⟨⟨⟨Z186,(R Z4041 u42 42),Z186,Z186⟩,(R u7 Z1141 7),(R u101 (R u71 Z1988 71) 101),Z2804⟩,⟨⟨(R u108 Z579 108),Z4125,(R u108 Z579 108),(R u108 Z579 108)⟩,(R u121 Z1276 121),(R (R u108 Z2270 108) u124 124),(R u121 Z3037 121)⟩,⟨(R Z808 u78 78),Z1564,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3422⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z1760,Z2680,Z3919⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4059,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1177,Z2048,Z2836⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4145,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,Z1384,Z2329,Z3158⟩,⟨Z864,Z1585,(R u121 Z2516 121),Z3550⟩,⟨Z1021,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u37 Z2716 37),(R Z3948 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3991,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1077,(R u101 Z1899 101),Z2768⟩,⟨⟨(R u71 Z369 71),(R Z4086 u42 42),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1207,Z2112,Z2886⟩,⟨(R u71 Z733 71),(R (R Z1470 u30 30) u157 157),Z2383,Z3257⟩,⟨(R Z916 u90 90),Z1634,Z2586,Z3703⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4010,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1122,(R u101 Z1936 101),Z2791⟩,⟨⟨Z525,Z4112,Z525,Z525⟩,Z1228,(R u108 Z2203 108),(R u57 Z2926 57)⟩,⟨(R u14 Z773 14),(R (R Z1551 u78 78) u90 90),Z2420,Z3328⟩,⟨Z950,Z1724,Z2633,Z3854⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4045,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u7 Z1148 7),Z2011,Z2808⟩,⟨⟨(R u108 Z592 108),Z4131,(R u108 Z592 108),(R u108 Z592 108)⟩,(R Z1282 u90 90),(R u37 Z2278 37),(R u121 Z3041 121)⟩,⟨(R u1 Z821 1),Z1569,Z2465,Z3430⟩,⟨Z999,Z1773,Z2689,Z3926⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4064,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1186,Z2053,Z2843⟩,⟨⟨(R u14 (R u10 Z663 10) 14),Z4149,(R u14 (R u10 Z663 10) 14),(R u14 (R u10 Z663 10) 14)⟩,Z1389,Z2343,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u26 Z873 26),Z1590,(R u121 Z2529 121),Z3612⟩,⟨Z1028,Z1845,(R u101 Z2736 101),(R Z3952 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3995,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1097 u30 30) u150 150),(R u37 Z1906 37),Z2772⟩,⟨⟨(R u65 Z427 65),Z4094,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1213,(R u108 Z2154 108),Z2895⟩,⟨(R u71 Z742 71),Z1476,Z2389,(R (R Z3261 u125 125) u128 128)⟩,⟨Z922,Z1646,(R Z2591 u122 122),Z3756⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u12 12),Z4015,(R (R (R Z163 u2 2) u3 3) u12 12),(R (R (R Z163 u2 2) u3 3) u12 12)⟩,Z1126,(R u101 Z1940 101),Z2795⟩,⟨⟨Z532,Z4116,Z532,Z532⟩,Z1233,(R u108 Z2251 108),(R u121 Z2936 121)⟩,⟨Z791,Z1555,Z2430,Z3359⟩,⟨Z964,Z1750,Z2643,(R Z3896 u12 12)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),Z4050,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u71 Z1163 71),Z2026,Z2815⟩,⟨⟨(R u14 Z609 14),(R Z4135 u42 42),(R u14 Z609 14),(R u14 Z609 14)⟩,Z1355,(R u37 Z2290 37),(R u57 Z3111 57)⟩,⟨(R u65 Z840 65),Z1577,(R Z2485 u128 128),Z3500⟩,⟨Z1008,Z1799,(R Z2698 u124 124),Z3936⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4069,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1193,Z2057,Z2856⟩,⟨⟨Z705,Z4154,Z705,Z705⟩,Z1393,Z2356,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u26 Z882 26),Z1595,Z2547,Z3641⟩,⟨Z1051,Z1867,(R Z2748 u125 125),(R Z3956 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4001,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1106,(R u37 Z1910 37),Z2778⟩,⟨⟨(R Z436 u74 74),Z4103,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1220,Z2185,(R Z2907 u128 128)⟩,⟨(R u71 Z749 71),(R Z1497 u125 125),Z2401,Z3319⟩,⟨Z935,(R Z1656 u128 128),Z2606,Z3813⟩⟩,⟨⟨⟨Z182,Z4037,Z182,Z182⟩,(R u7 Z1132 7),(R u37 (R u7 Z1962 7) 37),Z2799⟩,⟨⟨Z541,Z4121,Z541,Z541⟩,(R u57 (R u26 Z1244 26) 57),(R u108 Z2260 108),(R u121 Z2943 121)⟩,⟨Z803,Z1559,Z2435,Z3385⟩,⟨Z971,Z1754,Z2674,Z3908⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4055,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1171 71),Z2030,Z2830⟩,⟨⟨Z641,Z4140,Z641,Z641⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2313 101),(R u57 Z3118 57)⟩,⟨(R u65 Z851 65),Z1581,(R u57 Z2497 57),Z3521⟩,⟨Z1017,Z1818,(R u37 Z2708 37),(R Z3943 u12 12)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4073,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1197,(R u57 Z2076 57),Z2863⟩,⟨⟨(R u7 Z714 7),Z4160,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1437,Z2367,Z3211⟩,⟨Z897,Z1603,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3661⟩,⟨Z1058,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2757,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3988,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1074 u69 69),(R u101 Z1895 101),Z2765⟩,⟨⟨(R u71 Z366 71),Z4080,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1202,(R u121 Z2102 121),(R (R Z2883 u64 64) u184 184)⟩,⟨(R u7 Z723 7),Z1447,(R Z2379 u78 78),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z911 u90 90),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2579,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4007,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1116,(R u101 Z1933 101),Z2786⟩,⟨⟨Z520,Z4108,Z520,Z520⟩,Z1225,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z2923 57)⟩,⟨(R u14 Z762 14),Z1535,Z2412,Z3324⟩,⟨Z945,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨Z187,Z4042,Z187,Z187⟩,(R u7 Z1143 7),(R u101 (R u71 Z1997 71) 101),Z2805⟩,⟨⟨(R u108 Z581 108),Z4128,(R u108 Z581 108),(R u108 Z581 108)⟩,(R u121 Z1277 121),(R (R u108 Z2272 108) u124 124),(R u121 Z3038 121)⟩,⟨Z811,Z1565,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3424⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z1761,Z2683,Z3920⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4060,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1182,Z2049,Z2837⟩,⟨⟨(R u14 (R u10 Z653 10) 14),Z4146,(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,Z1386,Z2332,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u26 Z866 26),Z1586,(R u121 Z2519 121),Z3551⟩,⟨Z1022,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2722 u181 181),(R Z3949 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3992,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1083,(R u101 Z1901 101),Z2769⟩,⟨⟨(R u71 Z370 71),Z4088,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1209,(R u108 Z2144 108),Z2888⟩,⟨(R u71 Z736 71),(R (R Z1471 u30 30) u157 157),Z2385,(R (R Z3258 u125 125) u128 128)⟩,⟨Z917,Z1635,(R Z2588 u122 122),Z3752⟩⟩,⟨⟨⟨Z141,Z4011,Z141,Z141⟩,Z1123,(R u101 Z1937 101),Z2792⟩,⟨⟨Z526,Z4113,Z526,Z526⟩,Z1229,Z2207,(R u57 Z2927 57)⟩,⟨(R u14 Z774 14),(R (R Z1552 u78 78) u90 90),Z2421,Z3351⟩,⟨Z952,(R (R (R Z1734 u2 2) u33 33) u42 42),Z2639,Z3866⟩⟩,⟨⟨⟨Z285,Z4046,Z285,Z285⟩,(R u7 Z1149 7),Z2022,Z2810⟩,⟨⟨(R Z593 u74 74),(R Z4132 u42 42),(R Z593 u74 74),(R Z593 u74 74)⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u37 Z2281 37),(R Z3050 u124 124)⟩,⟨(R u1 Z823 1),Z1571,(R u108 Z2468 108),Z3446⟩,⟨Z1000,(R (R Z1787 u3 3) u33 33),Z2692,Z3928⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4066,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1187,Z2054,Z2847⟩,⟨⟨(R u14 (R u10 Z665 10) 14),Z4151,(R u14 (R u10 Z665 10) 14),(R u14 (R u10 Z665 10) 14)⟩,Z1390,(R u14 Z2344 14),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u26 Z875 26),Z1591,(R u121 Z2532 121),Z3613⟩,⟨Z1032,(R u108 Z1846 108),(R u101 Z2738 101),(R Z3953 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3997,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1098 u30 30) u150 150),(R u37 Z1907 37),Z2773⟩,⟨⟨(R u65 Z428 65),Z4096,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1215,(R (R Z2168 u74 74) u122 122),Z2897⟩,⟨(R u71 Z745 71),Z1478,Z2392,(R Z3263 u125 125)⟩,⟨Z924,Z1653,(R Z2592 u122 122),Z3757⟩⟩,⟨⟨⟨Z178,Z4016,Z178,Z178⟩,Z1127,(R u101 Z1941 101),Z2796⟩,⟨⟨Z535,Z4117,Z535,Z535⟩,Z1235,(R u108 Z2253 108),(R u121 Z2937 121)⟩,⟨Z794,Z1556,Z2432,Z3372⟩,⟨Z966,Z1751,Z2644,Z3900⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4052,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u71 Z1165 71),Z2027,Z2817⟩,⟨⟨(R (R Z625 u5 5) u9 9),(R Z4136 u42 42),(R (R Z625 u5 5) u9 9),(R (R Z625 u5 5) u9 9)⟩,Z1358,(R u101 Z2304 101),(R u57 Z3112 57)⟩,⟨(R u65 Z843 65),Z1578,Z2488,Z3501⟩,⟨Z1009,Z1813,Z2700,Z3938⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4070 u42 42),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1194,Z2058,Z2857⟩,⟨⟨(R u7 Z707 7),Z4156,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1425,Z2358,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R Z887 u2 2),Z1597,Z2548,Z3644⟩,⟨Z1053,(R u37 Z1875 37),Z2753,(R Z3958 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4002,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1107,(R u37 Z1911 37),Z2780⟩,⟨⟨Z493,Z4104,Z493,Z493⟩,Z1221,Z2188,Z2908⟩,⟨(R u71 Z751 71),(R Z1498 u125 125),Z2404,Z3320⟩,⟨(R Z938 u3 3),(R Z1657 u128 128),Z2613,Z3816⟩⟩,⟨⟨⟨Z183,Z4038,Z183,Z183⟩,(R u7 Z1135 7),(R u37 (R u7 Z1971 7) 37),Z2801⟩,⟨⟨Z544,Z4122,Z544,Z544⟩,(R u57 Z1248 57),(R u108 Z2262 108),(R u121 Z2944 121)⟩,⟨Z804,Z1560,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3386⟩,⟨Z973,Z1755,Z2676,Z3910⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4056 u42 42),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1172 71),Z2031,Z2832⟩,⟨⟨Z644,Z4141,Z644,Z644⟩,Z1369,(R u101 Z2317 101),(R u57 Z3123 57)⟩,⟨(R u65 Z854 65),Z1582,(R u57 Z2499 57),Z3524⟩,⟨Z1018,Z1819,(R u37 Z2710 37),(R Z3944 u12 12)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4074,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1198,(R (R (R Z2086 u9 9) u33 33) u42 42),Z2869⟩,⟨⟨(R u7 Z716 7),Z4161,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1442 u90 90) u124 124),Z2369,Z3225⟩,⟨Z902,Z1606,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3663⟩,⟨Z1060,(R u101 Z1889 101),Z2758,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3989,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1075 u69 69),(R u101 Z1896 101),Z2766⟩,⟨⟨(R u71 Z367 71),Z4083,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1203,(R u121 Z2106 121),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u7 Z725 7),(R (R Z1468 u30 30) u157 157),(R Z2381 u78 78),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z912 u90 90),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2580,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4008 u42 42),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1118,(R u101 Z1934 101),Z2788⟩,⟨⟨Z522,Z4109,Z522,Z522⟩,Z1226,(R u108 Z2198 108),(R u57 Z2924 57)⟩,⟨Z768,Z1541,Z2414,Z3325⟩,⟨Z947,(R u101 (R u65 Z1704 65) 101),Z2621,Z3824⟩⟩,⟨⟨⟨Z189,Z4043,Z189,Z189⟩,(R u7 Z1145 7),(R u101 (R u71 Z1999 71) 101),Z2806⟩,⟨⟨(R u108 Z590 108),Z4129,(R u108 Z590 108),(R u108 Z590 108)⟩,(R u121 Z1279 121),(R (R u108 Z2274 108) u124 124),(R u121 Z3039 121)⟩,⟨(R u1 Z814 1),Z1566,(R u108 Z2462 108),Z3425⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z1763,Z2685,(R Z3922 u42 42)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4061,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1183,Z2051,Z2839⟩,⟨⟨(R u14 Z656 14),Z4147,(R u14 Z656 14),(R u14 Z656 14)⟩,Z1387,(R u14 Z2333 14),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u26 Z869 26),Z1588,(R u121 Z2523 121),Z3609⟩,⟨Z1023,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 Z2729 101),(R Z3950 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3993,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1088,(R u101 (R Z1904 u69 69) 101),Z2770⟩,⟨⟨Z386,Z4090,Z386,Z386⟩,Z1210,(R u108 Z2145 108),Z2889⟩,⟨(R u71 Z739 71),(R (R Z1472 u30 30) u157 157),Z2386,(R (R Z3259 u125 125) u128 128)⟩,⟨Z919,Z1640,(R Z2589 u122 122),Z3753⟩⟩,⟨⟨⟨Z160,Z4012,Z160,Z160⟩,Z1124,(R u101 Z1938 101),Z2793⟩,⟨⟨Z529,(R Z4114 u42 42),Z529,Z529⟩,Z1231,Z2222,(R u57 Z2928 57)⟩,⟨Z778,Z1553,Z2424,Z3352⟩,⟨Z958,(R (R (R Z1737 u2 2) u33 33) u42 42),Z2641,Z3868⟩⟩,⟨⟨⟨Z289,Z4048,Z289,Z289⟩,(R u71 Z1158 71),Z2023,Z2811⟩,⟨⟨Z599,(R Z4133 u42 42),Z599,Z599⟩,Z1341,(R u37 Z2284 37),(R u57 Z3106 57)⟩,⟨(R u1 Z825 1),Z1572,(R u108 Z2472 108),Z3488⟩,⟨Z1002,(R (R Z1788 u3 3) u33 33),(R Z2694 u124 124),Z3930⟩⟩,⟨⟨⟨Z334,Z4067,Z334,Z334⟩,Z1189,Z2055,Z2850⟩,⟨⟨(R u14 (R u10 Z670 10) 14),Z4152,(R u14 (R u10 Z670 10) 14),(R u14 (R u10 Z670 10) 14)⟩,Z1391,(R u14 Z2345 14),Z3204⟩,⟨Z877,Z1592,Z2537,Z3632⟩,⟨(R Z1046 u5 5),(R u108 Z1849 108),(R u101 Z2742 101),(R Z3954 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3998,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1102 u30 30) u150 150),(R u37 Z1908 37),Z2776⟩,⟨⟨(R u65 Z430 65),Z4100,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1217,Z2170,Z2904⟩,⟨(R u71 Z746 71),(R Z1495 u125 125),Z2394,Z3317⟩,⟨Z926,(R Z1654 u128 128),(R Z2593 u122 122),Z3774⟩⟩,⟨⟨⟨Z179,Z4034,Z179,Z179⟩,Z1128,Z1957,Z2797⟩,⟨⟨Z538,Z4118,Z538,Z538⟩,(R u57 (R u26 Z1239 26) 57),(R u108 Z2256 108),(R u121 Z2938 121)⟩,⟨Z801,Z1557,Z2433,Z3382⟩,⟨Z969,Z1752,Z2645,Z3902⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4053,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1167 71),Z2028,Z2824⟩,⟨⟨Z637,(R Z4138 u42 42),Z637,Z637⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2307 101),(R u57 Z3116 57)⟩,⟨(R u65 Z845 65),Z1579,(R u57 Z2490 57),Z3505⟩,⟨Z1012,Z1814,(R u37 Z2703 37),(R Z3940 u12 12)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4071,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1195,Z2059,Z2858⟩,⟨⟨(R u7 Z710 7),Z4157,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1426,Z2361,(R (R Z3209 u122 122) u125 125)⟩,⟨Z891,Z1598,Z2551,Z3645⟩,⟨Z1054,(R u37 Z1876 37),Z2754,(R Z3959 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4004,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1109,(R u37 Z1913 37),Z2781⟩,⟨⟨Z512,(R Z4105 u42 42),Z512,Z512⟩,Z1222,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z2909 u128 128)⟩,⟨Z754,(R Z1499 u125 125),Z2406,Z3321⟩,⟨(R Z940 u3 3),(R Z1658 u128 128),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3818⟩⟩,⟨⟨⟨Z184,Z4039,Z184,Z184⟩,(R u7 Z1137 7),(R u37 (R u7 Z1973 7) 37),Z2802⟩,⟨⟨Z545,Z4123,Z545,Z545⟩,(R u57 Z1253 57),(R u108 Z2264 108),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R Z805 u78 78),Z1562,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3388⟩,⟨Z982,Z1756,Z2677,Z3914⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4057,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),Z2034,Z2833⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4142,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,Z1379,(R u101 Z2320 101),(R u57 Z3124 57)⟩,⟨(R u65 Z856 65),Z1583,(R u57 Z2503 57),Z3545⟩,⟨Z1019,Z1822,(R u37 Z2712 37),(R Z3945 u12 12)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4075,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1199,(R u121 Z2093 121),Z2875⟩,⟨⟨(R u7 Z719 7),Z4163,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1443 u90 90) u124 124),Z2372,Z3226⟩,⟨Z903,Z1614,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3665⟩,⟨(R Z1070 u69 69),(R u101 Z1890 101),Z2760,Z3984⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
