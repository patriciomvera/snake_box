import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 116561118134336) (lf 548899) (lf 548899)) (lf 11879702695) (lf 15101272279) (lf 3178785)) (node (node (lf 11879456905) (lf 138552827412566) (lf 11879456905) (lf 11879456905)) (lf 12416524441) (lf 6913024035) (lf 3359067)) (node (lf 981871590655615122) (lf 811075) (lf 9298240007368015970476) (lf 12886007872)) (node (lf 56627600613411) (lf 13758931085) (lf 14020088513050138345532) (lf 102265856147496))) (node (node (node (lf 73735) (lf 14362894422) (lf 73735) (lf 73735)) (lf 106114751783085) (lf 9224371956933029675162) (lf 3408183)) (node (lf 15944596496389) (lf 35738222026781) (lf 61029808136231) (lf 3359079)) (node (lf 6375596059) (lf 1630279) (lf 1007667) (lf 15301927012)) (node (lf 1384489) (lf 12396576851988690042896) (lf 2072801) (lf 102266124582956))) (node (node (node (lf 83572548509830) (lf 14362001480) (lf 83572548509830) (lf 83572548509830)) (lf 1466515) (lf 123709890978005) (lf 3506497)) (node (lf 30238650343447) (lf 35738356211743) (lf 7315742819) (lf 3539315)) (node (lf 35736342732825) (lf 12101532530700077023240) (lf 17114783959) (lf 13087473688)) (node (lf 32438747504683) (lf 51132995625029) (lf 3449251) (lf 12214362166))) (node (node (node (lf 1302673) (lf 1966159) (lf 1302673) (lf 1302673)) (lf 1396149973036711958) (lf 69825364451415) (lf 3342667)) (node (lf 10330320810210796666888) (lf 140200551866551) (lf 132507057873125) (lf 3473791)) (node (lf 2617548835) (lf 1925327) (lf 8255266875) (lf 105563585773596)) (node (lf 90671650296583557193433100) (lf 990909030104334484) (lf 3195157) (lf 12482838586)))) (node (node (node (node (lf 1335443) (lf 126456722931776) (lf 1335443) (lf 1335443)) (lf 16040452267) (lf 15101272217) (lf 3326247)) (node (node (lf 1812127763) (lf 16107962464) (lf 1812127763) (lf 1812127763)) (lf 12416524441) (lf 13134568226422340206660) (lf 3318163)) (node (lf 88521223397525) (lf 1613893) (lf 69826438324271) (lf 589831)) (node (lf 56628540137507) (lf 663631) (lf 1720444884832075870) (lf 11274879016))) (node (node (node (lf 1122439) (lf 15302418532) (lf 1122439) (lf 1122439)) (lf 106114751766673) (lf 53332555816989) (lf 3522871)) (node (lf 10182728842672787832836) (lf 68723570860061) (lf 13208364209366475784230) (lf 3539303)) (node (lf 10805829787) (lf 963883583311200390) (lf 1666398938913718322) (lf 1966215)) (node (lf 57727649128487) (lf 6107603027) (lf 1974497) (lf 11543371820))) (node (node (node (lf 9887797112474236461060) (lf 16912449608) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12550824099) (lf 121510330736797) (lf 3227975)) (node (lf 84023517438318590189256710) (lf 34638576148527) (lf 16040960235) (lf 3219847)) (node (lf 53330676293661) (lf 745549) (lf 16577650871) (lf 116558433779736)) (node (lf 10994736881380318609451) (lf 1531274456545771540) (lf 3178761) (lf 13893025846))) (node (node (node (lf 1695919) (lf 17046683727) (lf 1695919) (lf 1695919)) (lf 9076653869361651925158) (lf 105785658228184424664121374) (lf 3375445)) (node (lf 1261025489527668744) (lf 9371810785588483047582) (lf 130307900350637) (lf 10201653272)) (node (lf 6644129827) (lf 1053962173398220994) (lf 16980599003) (lf 10469629980)) (node (lf 90673421238059478307602444) (lf 1540282755446358086) (lf 3375385) (lf 117660227125306)))) (node (node (node (node (lf 872488965) (lf 589891) (lf 872488965) (lf 872488965)) (lf 26941189365801) (lf 8255135771) (lf 3522857)) (node (node (lf 10403111059) (lf 138553766936676) (lf 10403111059) (lf 10403111059)) (lf 94905178124558541550665754) (lf 13134568226422339960868) (lf 3440993)) (node (lf 990879889489084556) (lf 46734143692805) (lf 132507192090855) (lf 1695879)) (node (lf 100616656707747) (lf 1712335) (lf 17114816703) (lf 117659019165736))) (node (node (node (lf 1122313) (lf 1966275) (lf 1122313) (lf 1122313)) (lf 3959873587) (lf 68725987057749) (lf 3195197)) (node (lf 14295408787) (lf 68723570745373) (lf 135255433986214) (lf 3260783)) (node (lf 10671579287) (lf 40136939708425) (lf 2056371) (lf 17046757502)) (node (lf 10920940892388331929636) (lf 14430150867) (lf 3187075) (lf 123156845821996))) (node (node (node (lf 139271) (lf 14362001487) (lf 139271) (lf 139271)) (lf 12349489300) (lf 9298167940976811278492) (lf 3424585)) (node (lf 118209782210711) (lf 69823216705567) (lf 1941613) (lf 3441021)) (node (lf 53330676293649) (lf 876611) (lf 2056315) (lf 126454038577176)) (node (lf 129205167038635) (lf 119311307530437) (lf 3162383) (lf 125356540198966))) (node (node (node (lf 5435957261) (lf 125358553464916) (lf 5435957261) (lf 5435957261)) (lf 12953526455) (lf 1843297) (lf 3490133)) (node (lf 50031738724379) (lf 1441187619047702576) (lf 132507057823917) (lf 11275395112)) (node (lf 97867944738979) (lf 5436448781) (lf 17114816699) (lf 123155772080156)) (node (lf 129753983303820) (lf 119311441748119) (lf 3490073) (lf 16107651130)))) (node (node (node (node (lf 4630683653) (lf 1695939) (lf 4630683653) (lf 4630683653)) (lf 35737416605713) (lf 16846135515) (lf 3457325)) (node (node (lf 1220629) (lf 139653412798566) (lf 1220629) (lf 1220629)) (lf 1126004372998078618) (lf 1876164) (lf 3539297)) (node (lf 2214846487) (lf 97926681079912863791333380) (lf 16175177905) (lf 14362402902)) (node (lf 6715398561535624495238) (lf 1712209) (lf 2089185) (lf 16107503656))) (node (node (node (lf 40133852274697) (lf 17047249022) (lf 40133852274697) (lf 40133852274697)) (lf 3959840787) (lf 68725718556749) (lf 3350935)) (node (lf 954848893111279762) (lf 35738356244527) (lf 57731139051561) (lf 3482023)) (node (lf 1318945) (lf 57729259970569) (lf 2023655) (lf 100065759117336)) (node (lf 101166882300070) (lf 14430134419) (lf 3260675) (lf 138550008840236))) (node (node (node (lf 647199) (lf 15301640271) (lf 647199) (lf 647199)) (lf 34638307680279) (lf 69825498701915) (lf 3195211)) (node (lf 18143619768341) (lf 106115691405487) (lf 68726792429645) (lf 3359103)) (node (lf 8265006124671624773784) (lf 1679555) (lf 8389615675) (lf 92369446043676)) (node (lf 59926672416811) (lf 121510330671253) (lf 3293455) (lf 139650191573046))) (node (node (node (lf 5436088337) (lf 123159664394326) (lf 5436088337) (lf 5436088337)) (lf 12416639145) (lf 1585320401323032608) (lf 3424599)) (node (lf 102815008792731) (lf 1597507) (lf 139104127590605) (lf 12214919222)) (node (lf 55528357437477) (lf 7315628109) (lf 2072701) (lf 138548935098396)) (node (lf 7449485359) (lf 9076770979996205891734) (lf 3277083) (lf 13087801408))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117660629778496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 14564384921) (lf 3359011)) (node (node (lf 11879587985) (lf 139652339056726) (lf 11879587985) (lf 11879587985)) (lf 1515689) (lf 7181459491) (lf 3490139)) (node (lf 1286173) (lf 1614019) (lf 9298226494919463764140) (lf 1597447)) (node (lf 30239724216359) (lf 15906611405) (lf 1711436585126035516) (lf 105564391079976))) (node (node (node (lf 188423) (lf 15033172035) (lf 188423) (lf 188423)) (lf 132503030849709) (lf 1810525) (lf 3424567)) (node (lf 46731190542357) (lf 68723839311931) (lf 13208364209916567371846) (lf 3424615)) (node (lf 4228112407) (lf 56630687899719) (lf 811091) (lf 15435874311)) (node (lf 26940786663461) (lf 12396644407632502292496) (lf 2072769) (lf 105564659515436))) (node (node (node (lf 24740152582149) (lf 15033172040) (lf 24740152582149) (lf 24740152582149)) (lf 12550856883) (lf 121510733455517) (lf 3522881)) (node (lf 47830836387863) (lf 69823350956087) (lf 7315742763) (lf 3252619)) (node (lf 53328528777241) (lf 12101532530700077006856) (lf 17114783927) (lf 10201137176)) (node (lf 32438613270563) (lf 51132995624981) (lf 3514795) (lf 13087719478))) (node (node (node (lf 1695889) (lf 1966287) (lf 1695889) (lf 1695889)) (lf 1396146124410372118) (lf 52232909938719) (lf 3178833)) (node (lf 1261025489527685140) (lf 140200551866543) (lf 139104396091627) (lf 3506559)) (node (lf 6644080675) (lf 1794243) (lf 8255135803) (lf 10469531676)) (node (lf 90673421238059478307651620) (lf 990910679573102740) (lf 3211543) (lf 12482895930)))) (node (node (node (node (lf 1597587) (lf 16107700288) (lf 1597587) (lf 1597587)) (lf 12819226791) (lf 6376104027) (lf 3375401)) (node (node (lf 82814444134824463330082835) (lf 138553498501216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1531963) (lf 13134568226422340206628) (lf 3342687)) (node (lf 86322065875085) (lf 46734412161093) (lf 69826438291503) (lf 1105992)) (node (lf 56628540203047) (lf 647239) (lf 1720444884832075838) (lf 11274936360))) (node (node (node (lf 1237127) (lf 15435874371) (lf 1237127) (lf 1237127)) (lf 132503030833297) (lf 68725718605909) (lf 3359035)) (node (lf 10268876947) (lf 35738221912093) (lf 135255904018630) (lf 3211625)) (node (lf 10805829783) (lf 1035941177349128326) (lf 2023635) (lf 16912449543)) (node (lf 26940786647049) (lf 5704933395) (lf 1974465) (lf 13892943916))) (node (node (node (lf 9887797121270329483268) (lf 17046683720) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550824083) (lf 139103053717661) (lf 3342663)) (node (lf 84023517546408279781031942) (lf 34638576148511) (lf 16846266603) (lf 3375485)) (node (lf 35736342700049) (lf 876621) (lf 2023609) (lf 117657945423896)) (node (lf 10994736881380318601250) (lf 1531270608053633044) (lf 3326217) (lf 116560447045686))) (node (node (node (lf 927837191354318982) (lf 17047347326) (lf 927837191354318982) (lf 927837191354318982)) (lf 9076653869361651925142) (lf 105785658228184424395685918) (lf 3391829)) (node (lf 1269787) (lf 1581121) (lf 139104127639725) (lf 10469212167)) (node (lf 87650737709102135901454371) (lf 5436448837) (lf 16980598971) (lf 13892812828)) (node (lf 96768634470540) (lf 1540282755446358038) (lf 3408153) (lf 123157785346106)))) (node (node (node (node (lf 2483101701) (lf 1597512) (lf 2483101701) (lf 2483101701)) (lf 35737416622121) (lf 104576584825608357357961242) (lf 3309867)) (node (node (lf 12013756563) (lf 139653278580836) (lf 12013756563) (lf 12013756563)) (lf 94905178124557991190806554) (lf 15839568068) (lf 3473761)) (node (lf 990878240020267148) (lf 55530236715013) (lf 140203907735783) (lf 14227767303)) (node (lf 127004935774371) (lf 1695943) (lf 9408965512754617893054) (lf 123156577386536))) (node (node (node (lf 22541666164741) (lf 16912449603) (lf 22541666164741) (lf 22541666164741)) (lf 3691405347) (lf 53332555767837) (lf 3277117)) (node (lf 10537345173) (lf 11658900734477227884572) (lf 57731273498697) (lf 3285391)) (node (lf 12819095707) (lf 44535120453641) (lf 1728691) (lf 85772107743256)) (node (lf 10920940888539839889416) (lf 14698586323) (lf 3195139) (lf 125355869110316))) (node (node (node (lf 385041) (lf 14362992726) (lf 385041) (lf 385041)) (lf 1458324) (lf 9298167940976408625308) (lf 3457353)) (node (lf 6715326495144419672198) (lf 69823216672815) (lf 68726792478821) (lf 3473789)) (node (lf 87046200935750735069642768) (lf 876635) (lf 8523849851) (lf 16107372568)) (node (lf 102816082649251) (lf 117112149942421) (lf 3211535) (lf 126456051843126))) (node (node (node (lf 2214731785) (lf 16107864148) (lf 2214731785) (lf 2214731785)) (lf 12416639145) (lf 1585320401457348688) (lf 3539285)) (node (lf 10404224882845128286226) (lf 1441187619047702560) (lf 139104396091597) (lf 11543085063)) (node (lf 24741763391523) (lf 6241755205) (lf 16846250171) (lf 125354795368476)) (node (lf 129754184654988) (lf 9076798002144061571270) (lf 3522841) (lf 138550948364346)))) (node (node (node (node (lf 4630814725) (lf 14227767363) (lf 4630814725) (lf 4630814725)) (lf 35737416572945) (lf 14832853147) (lf 3522861)) (node (node (lf 15944596496403) (lf 16913399932) (lf 15944596496403) (lf 15944596496403)) (lf 1126004372998013082) (lf 15839568068) (lf 3391845)) (node (lf 6375612447) (lf 125908377247941) (lf 1085498367919390896) (lf 15033171975)) (node (lf 8486285992611741450374) (lf 53331750395977) (lf 2089153) (lf 138549740404776))) (node (node (node (lf 40134926016521) (lf 647240) (lf 40134926016521) (lf 40134926016521)) (lf 1499315) (lf 51132995575837) (lf 3375425)) (node (lf 1237015) (lf 35738356244511) (lf 1621353597059760200) (lf 3359091)) (node (lf 35736342749213) (lf 12101532530700077023300) (lf 2023639) (lf 102264782405656)) (node (lf 101166412513416) (lf 14698569875) (lf 3285391) (lf 139649520484396))) (node (node (node (lf 647215) (lf 15302516836) (lf 647215) (lf 647215)) (lf 30239992635415) (lf 53332690034719) (lf 3244363)) (node (lf 13745439023113) (lf 106115691405471) (lf 68726792429613) (lf 3383707)) (node (lf 8265006124671624741008) (lf 1794253) (lf 8523833451) (lf 94568469331996)) (node (lf 33538393350181) (lf 990910679573217476) (lf 3326223) (lf 105565599039546))) (node (node (node (lf 5436219409) (lf 125358687682646) (lf 5436219409) (lf 5436219409)) (lf 12953526441) (lf 6913040483) (lf 3473751)) (node (lf 102814874558611) (lf 565315) (lf 139104127590573) (lf 12482723847)) (node (lf 55528088969221) (lf 7315496973) (lf 1711436586065690716) (lf 139648446742556)) (node (lf 7449468971) (lf 9076798002144061472918) (lf 3326235) (lf 12885491776))))) (node (node (node (node (node (lf 1204359) (lf 123158187999296) (lf 1204359) (lf 1204359)) (lf 11745452199) (lf 15101272277) (lf 3424547)) (node (node (lf 1543675923) (lf 125359358771296) (lf 1543675923) (lf 1543675923)) (lf 1515673) (lf 1876069) (lf 3211615)) (node (lf 85837127663781805736280084) (lf 1630403) (lf 1957999) (lf 1105987)) (node (lf 56628003282983) (lf 14832738445) (lf 139105000063196) (lf 11274838056))) (node (node (node (lf 319495) (lf 15033983072) (lf 319495) (lf 319495)) (lf 97318390276241) (lf 53332555817045) (lf 3473719)) (node (lf 46730922074117) (lf 33539064438813) (lf 13208364209916567371814) (lf 3457383)) (node (lf 6375596055) (lf 98530627489893313900199942) (lf 811059) (lf 15436144742)) (node (lf 22542605918217) (lf 1728595) (lf 16980517089) (lf 11543273516))) (node (node (node (lf 24740957921293) (lf 15301640264) (lf 24740957921293) (lf 24740957921293)) (lf 12282388643) (lf 123709890928797) (lf 3547567)) (node (lf 47832447000599) (lf 69823350956079) (lf 7449960547) (lf 3449251)) (node (lf 35736342732817) (lf 647245) (lf 16577781975) (lf 10201194520)) (node (lf 58827831877675) (lf 46734814781461) (lf 3522821) (lf 12214403126))) (node (node (node (lf 1433759) (lf 16912449615) (lf 1433759) (lf 1433759)) (lf 1396149973036613654) (lf 69825364418591) (lf 3211601)) (node (lf 1261021641035644936) (lf 140200551866527) (lf 132507057873069) (lf 3539327)) (node (lf 2886000675) (lf 1925315) (lf 17114833147) (lf 13087506460)) (node (lf 90673421238059478307651596) (lf 1761367) (lf 3227927) (lf 13893058618)))) (node (node (node (node (lf 1597603) (lf 138551351017536) (lf 1597603) (lf 1597603)) (lf 16040452263) (lf 6376087579) (lf 3408169)) (node (node (lf 10134659219) (lf 139653010145376) (lf 10134659219) (lf 10134659219)) (lf 94902964506261946789871642) (lf 13134550210374361710628) (lf 3375457)) (node (lf 121506572230805) (lf 55530505183301) (lf 13503516619794991923246) (lf 1695751)) (node (lf 88859811084653856798556166) (lf 778319) (lf 1720444884831944766) (lf 13892911144))) (node (node (node (lf 1368199) (lf 15436636262) (lf 1368199) (lf 1368199)) (lf 8855301943827497287824) (lf 68725718605853) (lf 3391803)) (node (lf 10537312403) (lf 68723839311917) (lf 135255904018598) (lf 3309933)) (node (lf 12819112095) (lf 8486466157489704943750) (lf 2023603) (lf 16912539772)) (node (lf 57727649128457) (lf 6107619411) (lf 1843393) (lf 116559775957036))) (node (node (node (lf 95118293082253) (lf 14227767375) (lf 95118293082253) (lf 95118293082253)) (lf 1507506) (lf 9298167940976811344076) (lf 3375433)) (node (lf 118209782161559) (lf 69823216705591) (lf 16040943787) (lf 3391869)) (node (lf 53328528744465) (lf 745551) (lf 1777849) (lf 123155503644696)) (node (lf 102816082665643) (lf 12544200348022960848916) (lf 3178765) (lf 117659958689846))) (node (node (node (lf 1187857) (lf 117661971955796) (lf 1187857) (lf 1187857)) (lf 9076626847213796245654) (lf 105785658223678075989245982) (lf 3424597)) (node (lf 32437673631771) (lf 35738356260897) (lf 139104396091621) (lf 10470088732)) (node (lf 11476983971) (lf 6241787981) (lf 17114816747) (lf 116558702215196)) (node (lf 129754184655018) (lf 1540278906820018198) (lf 3424537) (lf 125356808634426)))) (node (node (node (node (lf 4630585349) (lf 1695811) (lf 4630585349) (lf 4630585349)) (lf 35737416605737) (lf 14967087323) (lf 3375405)) (node (node (lf 14161240211) (lf 16108011622) (lf 14161240211) (lf 14161240211)) (lf 855786745484361882) (lf 1933541) (lf 3490145)) (node (lf 990879889489035404) (lf 46734412128261) (lf 9372026984762365821102) (lf 14228185172)) (node (lf 127005875314855) (lf 1827023) (lf 2089213) (lf 125355600674856))) (node (node (node (lf 40133852209157) (lf 16913031292) (lf 40133852209157) (lf 40133852209157)) (lf 3691405331) (lf 68725987057741) (lf 3326269)) (node (lf 14295441557) (lf 1564735) (lf 57731273498665) (lf 3309935)) (node (lf 12819095703) (lf 57729796874309) (lf 137455463973042) (lf 92369177608216)) (node (lf 10920940892388331929608) (lf 14295916691) (lf 3227907) (lf 126455380754476))) (node (node (node (lf 647185) (lf 15033172047) (lf 647185) (lf 647185)) (lf 1507476) (lf 1826911) (lf 3539273)) (node (lf 7895918115861830975622) (lf 69823216672799) (lf 59930565189677) (lf 3506557)) (node (lf 123705863954589) (lf 12175328519692063703106) (lf 8389615723) (lf 138548666662936)) (node (lf 1053937981860438178) (lf 121510599237781) (lf 3244303) (lf 16107618358))) (node (node (node (lf 3288473609) (lf 138552693194836) (lf 3288473609) (lf 3288473609)) (lf 12416639129) (lf 1585320401457348640) (lf 3359063)) (node (lf 10404368998033204142098) (lf 1441187619047604256) (lf 139104396091565) (lf 11543830572)) (node (lf 55528088969251) (lf 7315497029) (lf 16846119099) (lf 126454307012636)) (node (lf 3288719399) (lf 8191327264458147414166) (lf 3195163) (lf 139650460008506)))) (node (node (node (node (lf 78582687194285503361908741) (lf 14228676692) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11215841098488869093392) (lf 16846151899) (lf 3178801)) (node (node (lf 46730922074131) (lf 17047617662) (lf 46730922074131) (lf 46730922074131)) (lf 1126002723126591642) (lf 1892455) (lf 3424613)) (node (lf 2080595991) (lf 116561924366530) (lf 1007715) (lf 15033491552)) (node (lf 8486322024707362447494) (lf 53331750395921) (lf 17114734817) (lf 139649252048936))) (node (node (node (lf 40134926082057) (lf 1695816) (lf 40134926082057) (lf 40134926082057)) (lf 1532083) (lf 68725718556701) (lf 3408193)) (node (lf 30238247673875) (lf 69823350956091) (lf 1925227) (lf 3391859)) (node (lf 35736342749209) (lf 12101424440460528091144) (lf 2023607) (lf 105563317338136)) (node (lf 101166882300040) (lf 8043744303020015894674) (lf 3326211) (lf 102266795671606))) (node (node (node (lf 9961593105864873607174) (lf 15435874383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 34638307581975) (lf 69825498701911) (lf 3260747)) (node (lf 18143619768329) (lf 105015911309487) (lf 68726792233005) (lf 3408255)) (node (lf 8265006124671490523280) (lf 1925325) (lf 8523833435) (lf 100066027552796)) (node (lf 59926672416805) (lf 990910679573217428) (lf 3490065) (lf 12482797626))) (node (node (node (lf 82209907429036952849055752) (lf 126458199326806) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12953526425) (lf 7181475939) (lf 3490135)) (node (lf 120409073885339) (lf 581699) (lf 130307497500845) (lf 12483354682)) (node (lf 1368103) (lf 14832738501) (lf 1711436586065690684) (lf 94569274638376)) (node (lf 7449468967) (lf 9076798001593970114710) (lf 3391773) (lf 12885549120))))) (node (node (node (node (node (lf 1335431) (lf 125357211287616) (lf 1335431) (lf 1335431)) (lf 12819226795) (lf 14564368537) (lf 3506467)) (node (node (lf 1812111379) (lf 126458870415456) (lf 1812111379) (lf 1812111379)) (lf 12953526441) (lf 59930162274341) (lf 3277151)) (node (lf 85837127663781805736230924) (lf 1728707) (lf 69826438324327) (lf 1597575)) (node (lf 56628540153895) (lf 1695823) (lf 2089087) (lf 13087604776))) (node (node (node (lf 581639) (lf 15301640259) (lf 581639) (lf 581639)) (lf 132503030833321) (lf 68725987057755) (lf 3506487)) (node (lf 46731190509573) (lf 68723570860077) (lf 13208337187768711561254) (lf 3506535)) (node (lf 6375858207) (lf 98531217821735768159698950) (lf 679987) (lf 1966087)) (node (lf 26940786663433) (lf 5839167571) (lf 16980517057) (lf 13087637548))) (node (node (node (lf 24740957888517) (lf 1966152) (lf 24740957888517) (lf 24740957888517)) (lf 12282388627) (lf 123709890863261) (lf 3227973)) (node (lf 47832446984211) (lf 69823350956063) (lf 7449960491) (lf 3187075)) (node (lf 53328528777233) (lf 630851) (lf 16577781943) (lf 13892780056)) (node (lf 10994736874783114616866) (lf 1531274456545771588) (lf 3547567) (lf 12214460470))) (node (node (node (lf 1695903) (lf 16913129596) (lf 1695903) (lf 1695903)) (lf 7010591510958326464662) (lf 105784551419033653416149022) (lf 3342673)) (node (lf 1261025489527685128) (lf 9371810785588751483038) (lf 139104127639781) (lf 10200743943)) (node (lf 6644097059) (lf 1925339) (lf 16980599019) (lf 10469572636)) (node (lf 90673421238057828838834188) (lf 52232641372183) (lf 3277079) (lf 116560715481146)))) (node (node (node (node (lf 106663500726406) (lf 139650862661696) (lf 106663500726406) (lf 106663500726406)) (lf 1450033) (lf 6107586587) (lf 3424553)) (node (node (lf 10403094675) (lf 16107995236) (lf 10403094675) (lf 10403094675)) (lf 94905178124558541550665770) (lf 13134568224772871192612) (lf 3408225)) (node (lf 990879889489084564) (lf 55531042054213) (lf 13503584176538449985582) (lf 1105999)) (node (lf 88859811120685952419553286) (lf 909391) (lf 1720444884026638398) (lf 116559507521576))) (node (node (node (lf 1630343) (lf 1966147) (lf 1630343) (lf 1630343)) (lf 1466419) (lf 53332555767885) (lf 3440955)) (node (lf 117108525670547) (lf 68723839311901) (lf 130857387475110) (lf 3211631)) (node (lf 14966595743) (lf 44535120453701) (lf 2056403) (lf 17046683655)) (node (lf 10920688686960707141640) (lf 5839151123) (lf 1144052859925168320) (lf 117659287601196))) (node (node (node (lf 112711552966797) (lf 14228774996) (lf 112711552966797) (lf 112711552966797)) (lf 12349489300) (lf 9298167940976811344028) (lf 3408201)) (node (lf 118209782145171) (lf 69823216705583) (lf 1126030764565946538) (lf 3416479)) (node (lf 53330676293657) (lf 876623) (lf 16510550200) (lf 125354526933016)) (node (lf 102815948431523) (lf 1531274456545656852) (lf 3195149) (lf 123157516910646))) (node (node (node (lf 1140957193) (lf 123159530176596) (lf 1140957193) (lf 1140957193)) (lf 9076653869361651826838) (lf 9371954918371161129118) (lf 3473749)) (node (lf 32437539397651) (lf 35738356162593) (lf 132507057823949) (lf 11274616839)) (node (lf 12013854883) (lf 7315529805) (lf 17114816731) (lf 117658213859356)) (node (lf 1062946280693907596) (lf 1540282755446259734) (lf 3473689) (lf 126456320278586)))) (node (node (node (node (lf 2483134469) (lf 1597519) (lf 2483134469) (lf 2483134469)) (lf 26941055115281) (lf 14832853203) (lf 3391789)) (node (node (lf 7748434236364146507923) (lf 138553901154406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1126004372998078634) (lf 15839568068) (lf 3514795)) (node (lf 2214846491) (lf 55531042021381) (lf 16175194349) (lf 14362001415)) (node (lf 127005875298467) (lf 1958095) (lf 2089201) (lf 126455112319016))) (node (node (node (lf 22541666230281) (lf 17046683715) (lf 22541666230281) (lf 22541666230281)) (lf 3959840803) (lf 68725987057693) (lf 3277119)) (node (lf 14295474325) (lf 35738356244535) (lf 57731273269289) (lf 3342703)) (node (lf 14966579351) (lf 44535120437257) (lf 2089207) (lf 94568200896536)) (node (lf 10920940892388331913224) (lf 14698602707) (lf 3252619) (lf 16107536428))) (node (node (node (lf 253959) (lf 15034081376) (lf 253959) (lf 253959)) (lf 1499191) (lf 53332690034775) (lf 3162443)) (node (lf 1253401) (lf 96114251522628260181950494) (lf 68726792478765) (lf 3539325)) (node (lf 123705863938193) (lf 1695949) (lf 8389615707) (lf 139648178307096)) (node (lf 1417261) (lf 119311307415701) (lf 3260687) (lf 138550679928886))) (node (node (node (lf 5435957257) (lf 139652204838996) (lf 5435957257) (lf 5435957257)) (lf 1515703) (lf 1585320401457250336) (lf 3408215)) (node (lf 10404369013426501148690) (lf 1441187618913386528) (lf 132507057627309) (lf 12214255623)) (node (lf 24741763391493) (lf 5167947789) (lf 9372081034554964132026) (lf 16107405340)) (node (lf 4228259887) (lf 9076798002144061571222) (lf 3244315) (lf 12885450816)))) (node (node (node (node (lf 1105927) (lf 14362001475) (lf 1105927) (lf 1105927)) (lf 97318524526761) (lf 14698569883) (lf 3359031)) (node (node (lf 46731190509587) (lf 139654889193596) (lf 46731190509587) (lf 46731190509587)) (lf 35738222026797) (lf 61029942616103) (lf 3457381)) (node (lf 4228112411) (lf 125358017388738) (lf 1007699) (lf 15301640199)) (node (lf 8486322024707295297670) (lf 53331750363153) (lf 2072817) (lf 100067101294636))) (node (node (node (lf 79791760605864921497911300) (lf 14227767368) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1466531) (lf 68725718491165) (lf 3440961)) (node (lf 47830433718291) (lf 35738356211759) (lf 7449976939) (lf 3424627)) (node (lf 53330676293663) (lf 12101532526851584983048) (lf 17114783975) (lf 10201096216)) (node (lf 1400875) (lf 1744981) (lf 3350935) (lf 105565330604086))) (node (node (node (lf 1187975) (lf 15436734566) (lf 1187975) (lf 1187975)) (lf 1396149973036711974) (lf 69825498701855) (lf 3293515)) (node (lf 18143619751945) (lf 105015911309471) (lf 13429720636300764741676) (lf 3441023)) (node (lf 1335331) (lf 1794255) (lf 8523833403) (lf 102265050841116)) (node (lf 59926672416781) (lf 972894631594852500) (lf 3358995) (lf 13087752250))) (node (node (node (lf 10805715085) (lf 16107880534) (lf 10805715085) (lf 10805715085)) (lf 1581241) (lf 6778806307) (lf 3539287)) (node (lf 120409073868947) (lf 680003) (lf 139104127393965) (lf 12885426183)) (node (lf 30239321546787) (lf 15906480325) (lf 1711436586065559612) (lf 100066832859176)) (node (lf 7449600047) (lf 14564384981) (lf 3522845) (lf 13893107776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97a450c52d0499 0x228e0c384a50a4a 0x1fb43f3830f078d 0x55403548a58fc2) (w 0x1b1c30e415582ae 0x55e02e821d0ba2 0x16f210ec61f04c1 0x15f22dec0030b7e)) (q (w 0x134424a461d8ab2 0x16d4361865a914f 0x94a454c00306aa 0x13b424a48ab8132) (w 0x22be367866a915b 0x1a7a321c5c70c85 0x16dc2da48b18d72 0x174a2dbc0030b6b))) (q (q (w 0xc02e85b30d92 0x11c07780ed1167 0x18fa023c107020a 0x1b6c30f48b58d8a) (w 0x1a8245cc63b116f 0x2cc12846a18db6 0x22f636786cc9177 0xbcc2bf88bf8c7a)) (q (w 0x230e45f82f29183 0x19c2460c14f1181 0x53c17945c38b86 0x231e2788494918b) (w 0x176a464c43708e9 0x192c2dfc05d0b7e 0x232e14082548bb7 0x2dc12948cd816a)))) (q (q (q (w 0x174436385c8919f 0x14a22e4c05d007e 0x10f42bf48d18d76 0x1aec36d86ca91a7) (w 0x17aa35dc5290afe 0xec41f948d58d9e 0x236636d863a91af 0x19e246dc3b30a69)) (q (w 0x237e36f88dd8d8a 0x188a470c1950961 0x238e36f86238d8a 0x34a472c45d08e9) (w 0x94a048c1310122 0x15ac29a4131816a 0x23a611d826a91cf 0x1b62475c23b0499))) (q (q (w 0x52423a48ed8db6 0x171c31448ef8866 0x23c629d854e8c53 0x1b1435148f38806) (w 0x1b6646c86d88d47 0x2c412748d98b16 0xec41fc48f58482 0x1b34367868e91ef)) (q (w 0x101c2a746cd88ea 0x1a5247dc28511f3 0x23f632086958d2e 0xf7247fc8bf05ed) (w 0x18ec1794901888a 0xf461e884989207 0x942482c30907bd 0x4d406a49078a5a))))) (q (q (q (q (w 0x94206ac26904da 0x1142484c23b04ee 0x1b2432c436786ce 0x1741aa85d31217) (w 0x187c36d85e8921b 0x243e166858c8c3f 0x182a488c23f0499 0x8fc1294913916e)) (q (w 0x245e476868c922b 0x1bf400749198b12 0x1b1434e47df8fbe 0x246e1da80968d3b) (w 0x93240ec81d001d 0x2ac127491d847a 0x185a490c241123f 0x1b242fa46178d9e))) (q (q (w 0xf2a491c5e30beb 0x17043484925874e 0x1a6e367869a8b83 0x17fa30cc6b90c31) (w 0x4b403545ff8b8e 0x1a5c36a412d8406 0x9be296826e8407 0x1b4a16dc2db00d5)) (q (w 0x14ec19649278d72 0x147c2bf432d8a72 0x154c26d857c9253 0xcb6196854e9257) (w 0x17f2496c2270379 0x13ec24a45fd8d9e 0xcb6017832c925f 0x153a498c1cf03d9)))) (q (q (q (w 0x23b436549338a7a 0x24de05b8250926b 0x1aa49cc2830499 0x11742c6421f843e) (w 0xb6616c82da9277 0xb6e22583b107b9 0x203a225c1cf0539 0xb94035493d859a)) (q (w 0xa7c3f942e385c6 0xb7616e829685cb 0x123a49fc65906a9 0x73416e49418986) (w 0x3e416f829885bb 0x15fa16ec2dd00d6 0xe941fb42df8a42 0x251616682609287))) (q (q (w 0x1b44336c6c50cd9 0x21cc2d2886e928f 0x2526290858c8b4b 0xcea4a5c55f051d) (w 0xfaa4a6c33f00ee 0x1cc17a494f874e 0x1840ae407380ea 0x154c2be415982b2)) (q (w 0x254636485b282bb 0x16c62d8865706a9 0xbc232bc8b70d95 0x1acc31b49538586) (w 0xb5e02e82d70bae 0x15f231bc6db0ce9 0x6ca33ac14f11fe 0x15f24aac187096e)))))) (q (q (q (q (q (w 0x9413149578a3a 0x61c12f49598046 0x257645a85ec92b7 0x7ca4afc6970be1) (w 0x16ec32e4961809e 0xa7c17845bb86aa 0x258e0bb81b68cbb 0x3a24b2c4f90929)) (q (w 0xe9c4414967807a 0x25ae0a1896692d3 0x10cc4b6c30f079d 0x25c6201854e92df) (w 0x12224b9c14f01c5 0x2354335497588f6 0x23560a082f28cd7 0x235232dc65b06a9))) (q (q (w 0x22d432848d58542 0x25e62cf889c92ef 0x22d430745658aca 0x25aa4bdc2f5116b) (w 0x1b14307497d8146 0x25fe45a81b68c1f 0x1724c0c27f0499 0x171c2f945d38ba6)) (q (w 0x17b636285ec8b8f 0x1a7a2f8c2030be1 0x1a7e2bd85f3924e 0x129a493c3d70931) (w 0x31413049838646 0x261e0c880d4930b 0x25d24c4c9470791 0x2f44594975861e)))) (q (q (q (w 0x147c1e4498b8182 0x263e45c8984931b 0x11e24c8c4310791 0x14cc1ef49938d22) (w 0x14cc129499584a2 0x15fa4ccc3df132f 0xd024a3c991128e 0x257417b499b873e)) (q (w 0x9dc474499d81ce 0x267e11e825291d3 0x26864c288b905e5 0x952330c66106a9) (w 0x10dc2bf49a384f6 0x153a4d3c559134b 0x1a8430549a98a72 0x26b614182549357))) (q (q (w 0x11d42e0c5c10cf1 0x14fc28984aa8cf3 0x14fe25588088a27 0x1632323c6c30c8d) (w 0x1b442bd49af8aa6 0xeb422b83e89363 0x26ce0e7817088af 0x7524dac1cf03d5)) (q (w 0x11541fb44cd899a 0x2ec1fb49b78176 0x114c1ad844e9373 0x113e26d888e86b7) (w 0xf1a229c3a707d9 0x26f62bf89bb8a3e 0x80e33882030b05 0x105e20b841507e5))))) (q (q (q (q (w 0x1232338c3a70791 0x125a4dfc523078a 0x11743f449c18612 0xa624e1c7eb0fea) (w 0xa524e2c4190836 0x175a14ac29b0a62 0x154c2bf429b8d66 0xfd429583fa8baf)) (q (w 0x87636d821c87eb 0x18021fdc4f1092d 0xfa224bc5d10d8e 0x172197c473065e) (w 0x26fc1e34497892e 0x1194230890c8c03 0x11964c4857e88c3 0x1aba4c4c45507e5))) (q (q (w 0xd5428686590d92 0xc2da85f68cb3 0x15cc14b45b581ea 0x27260e78296938f) (w 0x88e115822300d5 0x4b2115c6db11a1 0x1b6c315412d8106 0x23460c381b28c57)) (q (w 0xa4e5c30f067d 0x242c34245b38b66 0x164a485c46706aa 0x178a2a1c5430ae2) (w 0x1724a8c00312a2 0x3141f5429b8536 0x26342bf49cd874e 0x129623d84a4939f)))) (q (q (q (w 0x1332048c02b0121 0xc1419542098412 0xca618283288657 0xc7a266c3970a29) (w 0xc1c1de431f8606 0x11be1ca846e877b 0x6620cfc02d033d 0xb40cd4199805a)) (q (w 0x676016819c8337 0x102069c02b01a5 0xc0c18e40298052 0xc7629e88e88083) (w 0x322170c2e10a85 0x8c06540c98046 0x11ae1c6846a8197 0xc921d1c3890745))) (q (q (w 0x9c1934325804e 0xfe010803e864f 0x119a234c38d08d1 0xe342364467871a) (w 0x14361c7850c88db 0xe8218cc2fb0631 0xe3c28743a18712 0x63e012818e8a1f)) (q (w 0x25120c6c0250319 0xc1419645158462 0x150e01085c8865b 0xb722e4c38f0cb1) (w 0x8c4c542dd8486 0x11e15280468cb3 0x72001c5b90005 0x175402e401d8b8a))))))) (q (q (q (q (q (q (w 0x17162e8805c8b73 0x1f202ec5d900b9 0x177c045407d8bba 0x1746302816a8117) (w 0x5aa2eac60302d5 0x197c1aa416b8c0e 0x1766341841286ab 0x14a2209c6810825)) (q (w 0x1afc29445dd8d7a 0x14a636085288bbf 0x1752045c6db0115 0x1b6c20945d58db6) (w 0x180e35c86528827 0x19f2302c6b90d49 0x1a5c03e46078d2e 0x176634b85d880fb))) (q (q (w 0x1772316c6cf0c59 0x1b1432845dd8d9e 0x174636285d08ca3 0x186a2efc6c50bbd) (w 0x1914308461b8c8a 0x76322801c8c23 0x173a2e2c6c70b89 0x1b242f045cf8d92)) (q (w 0x18c636486308bc3 0x24fa2d9c6c90b65 0x1b0c32446458d92 0x179636185e48c93) (w 0xa329c6b30d61 0x1a2402e40038d66 0xd56344835480bb 0x17ea2e5c6390b95)))) (q (q (q (w 0x18e430445fb8c72 0x18d631c86348c13 0x3a181c303001d 0xc1c007435986b2) (w 0xd961b2800e860f 0x3a17cc2f9001d 0xd8c0074305860a 0x18e6381800e86c7)) (q (w 0x3a32fc817001d 0x204c007467d9032 0x1a0e3d3800e8d03 0x3a344c787001d) (w 0x20a400746979072 0x1ac63b2800e8d4b 0x3a359c82d001d 0x1fe400746b99042))) (q (q (w 0x1afe3e1800e8d7b 0x3a360c741001d 0x209400746c3906a 0x3e418800e8d8b) (w 0xda2005c00b06d1 0x1c1c1b4400d801a 0xc9617e832486d3 0xc92193c2fd064d)) (q (w 0xe2c19343258716 0x19f6388867c864f 0xca2195c3930655 0x1c1417c43298726) (w 0xc16017830485f3 0x197a00fc01f0c71 0x1c441b446398e1e 0x197e385868086d3))))) (q (q (q (q (w 0x1a22340c6f50d05 0x1cc434b46838de2 0x1a5e39086a48d13 0x1aca352c6ed0d61) (w 0x1c6435c46b18e4a 0x1ae638a881c8d67 0x1afa35ec7010d79 0x1ba436046bf8df2)) (q (w 0x1b0e39686c28d83 0x3a362c71d0d89 0xe4c196400f8e52 0x1b1e00586bc865b) (w 0x13c4272800d0d2d 0xf8618183e08d93 0xd8a367c45d135d 0x92c14e46db81fe))) (q (q (w 0x1b6e2ba83630db6 0x1b6c374c2490539 0xa5220dc41b0aea 0x8a416c806b01f2) (w 0x9241b142218442 0x151419542298496 0x3236dc3f507ee 0x22ca376c1cf138e)) (q (w 0x1bd641188550e36 0x11403e839f0b49 0x8c40c1825e8b4b 0x169405086588df3) (w 0x206c01e80e901ce 0x5cc0d745a5909a 0x20fc01e85a502fe 0x22dc2f6860f0df2)))) (q (q (q (w 0x85431d863f0c82 0x169615b88d50282 0x1d242d285a31001 0x16963d6876d0f1e) (w 0x1f6022839f00f9 0x1f9c43a85a50f95 0x1c0e2cf87528b4b 0x8c432c817f04bd)) (q (w 0x204441d87e10df2 0x3a4019803d006e 0x18fc45b85ed01c6 0x3a2382c2f30c76) (w 0x85401e82f712ba 0x1c1415b87a10fc2 0x1d52382c0a30282 0x1c2e38287078e06))) (q (q (w 0x15841e4843b0cc1 0xa3414784110a3e 0x8c42de86590382 0x14d2146c0bd0146) (w 0x252c12083b90aca 0xa340af81c30d06 0x1e4401a80390a76 0x17b44c280e301d2)) (q (w 0x18fc45b862b115e 0x28c0a0863b0c7a 0x1e6c11882b711aa 0x1bbc3c287890e6a) (w 0x1c2c3be87810f16 0xa8415587a0851b 0x102146c28d0823 0x10ee24c849506fe)))))) (q (q (q (q (q (w 0x1de42b0c59f0eed 0x21f2146c28d0acb 0x1d7a385c5390a76 0x1046208875b053e) (w 0x3a4388c03d0f89 0xbdc31f85ed0146 0x1ce43ae82150282 0x1044146879f0efe)) (q (w 0x176c193428d8b4a 0x5cc0d943278716 0x17b44c945a582fe 0x168c2cf880a8bb7) (w 0x20342d5889a8e2b 0x1962392c7150e33 0xa34392474182fe 0xb2616486f8851b))) (q (q (w 0x21ca3a0c1830e81 0x1e1e43a87658b3e 0xf2405d84551285 0x210c219897308ea) (w 0x1e9e0a080a31082 0x21543e1c74104bd 0xbec3e147f99046 0x10cc23c83cf0712)) (q (w 0x38c01980370ff2 0x1e9a3fcc0a301d2 0x1a5431e88af0b42 0x26144ad870b0c82) (w 0x259c118863b116e 0xadc46a863f0bda 0x259c42480a30282 0x50446a863f0bda)))) (q (q (q (w 0x1a923d3c2b70146 0x1592409c00d0016 0x2c3ef45658f4e 0x167c3f847a7801a) (w 0x1c1c2b287f3102f 0x1a543fc45658f0e 0x190445b88af0bda 0x235431d863d0c7e)) (q (w 0x1ddc15b82310282 0x9323fcc5a10b3e 0x24443ef88198482 0x1fe63fc854d0fbf) (w 0x18fc2f689671091 0x50415b82f3103b 0x1de43f980a30542 0x159438387870ff2))) (q (q (w 0x8c43e185148acb 0x95c1464787859a 0x197610a865c851b 0xbc4148862d0c79) (w 0x14d23e1c215053e 0x19743db47f9847e 0x17e4329850c9043 0x252c20681c501ea)) (q (w 0x157c081829f0f86 0x3d449180c88ca7 0x49422e84590112 0x157c28a858d0f86) (w 0x16843a685950eae 0x209631d88b711da 0x162c414c5050959 0x194a416c63b11da))))) (q (q (q (q (w 0x162c2c680bd0182 0x8c44ad855f0a2a 0x22743db82b70df2 0x18ec45b862b11da) (w 0xadc2ca859f1042 0x1cdc412865c8ca7 0x40c11882b70ca6 0x272a146c28d102e)) (q (w 0x211c190803d0972 0x13ec43f888f07ea 0xfdc256887c8ca7 0x115432985850a5e) (w 0x19442c5858d0a0a 0x167c31d863f11da 0x180c19f44ad8e16 0x3a418885ef0ca7))) (q (q (w 0x1d0405288470df3 0x69c1938861105e 0x53c17a821b0352 0x60c43984ad1112) (w 0x256405d80c102fa 0x16842af851504be 0x8c44ad89850b3e 0x167c2ca889d056e)) (q (w 0x21c05e80e2895b 0x2441fb408781ea 0x24605683b9021e 0x131c0e3815f001e) (w 0x184c2fc80870526 0x1c9c29d805d0536 0xbd410d821310fe 0x53c22e845f08b2)))) (q (q (q (w 0x16341c784551112 0x40c12b855f0b16 0x1b7c44e82b70462 0x188c316895f0c76) (w 0x20863108627116e 0x12b2412c0bb0a29 0x16542d081d71042 0x2b412744ad8b3e)) (q (w 0x20c636288218482 0x20d64888821001d 0x1c0c2cf84ad0a9a 0xa361468565102e) (w 0x71c0af80910d85 0x17e40438293098e 0x14ec02e829b0c26 0xbd4440821b0426))) (q (q (w 0x53c22e845f08b2 0x1d54432872b04ae 0x188431681030462 0x22dc31d862712be) (w 0x157c2c684550b16 0x21e31186df056e 0x222c048c5a91135 0x226a043c087095b)) (q (w 0x20e644f85658b2e 0x29437c4087810e 0x86c0d48787064e 0x1454060895b130a) (w 0x8c415b825f0306 0x20b417a46f9807a 0x2614385814f0df2 0x97c0be855f12b6)))))))) (q (q (q (q (q (q (q (w 0x12b437cc231056e 0x2194419872b1092 0xadc118895b112e 0x75c3aa80871072) (w 0x24c11f86c2810f 0x1b0a049c10f049e 0x24c05684ad9222 0x2352043c0870a9a)) (q (w 0x1de40a080a3103a 0x21e15b8755010e 0x131c02e86b50a19 0x157c2c5829303f6) (w 0x21e04388748127 0x21d442486f91071 0x225c43288330e56 0x197431d88b712b6))) (q (q (w 0x1a2a37cc2b70462 0x103407a84670bf6 0x1f0c2c680bd0182 0x166444f855f0a2a) (w 0x261447686f91116 0x8c432e863b116e 0x1be60818755056e 0xa7c37c87050ef1)) (q (w 0x1d543f980870f72 0x1b1a043c28d10ea 0x94a146c7ff001a 0xeac1e445318a62) (w 0x1be600586968d8f 0x11610b804503d1 0x22e1d580bd0115 0x3a2382c0870e29)))) (q (q (q (w 0x243238ac037029a 0xa4a3e1c45908be 0x17e40e3881d81ea 0x71e02e829b0c26) (w 0x61c416c47b094d 0x21c38287189073 0x1c1613b88ea810f 0xe6c3e147198e72)) (q (w 0x10bc33048e9873e 0x237c1f44923884a 0x834266493f8b12 0x153a266c4ab0962) (w 0x157c49d494384ee 0x34423783f2928b 0x256634d848a81a3 0x17a24c5c8af079d))) (q (q (w 0xe9c4b983eb0c6e 0x167c38287d49327 0x1afa4e5c087138f 0x27463e4800d0016) (w 0x274e0a781410ee1 0x24ea4eac1790915 0x25b24ebc55f057a 0x25f44ecc5eb115e)) (q (w 0xbda4bec0a30866 0xb1c2dc49db8346 0x3441fc49dd858a 0x277e05f85b681a3) (w 0x2786011802101c9 0x278e29b853d0fb1 0x2796005800d001d 0x1240e285b10b99))))) (q (q (q (q (w 0x23522d8c1e903c6 0x139c2c249e7857a 0x18411649e98ace 0x9c4126406180ca) (w 0x27ae168858c80cb 0x27b61d484250791 0x272c4f7c7050fad 0x11744c94087810e)) (q (w 0x9043414993818a 0x25ca4e5c911049a 0x94a4b9c5150c3e 0x167c3cc49f18482) (w 0x21c4fac79b13e7 0x11fc4df822a810f 0x117c4f549f782ea 0xc0411549eb8abe))) (q (q (w 0xe342c449f985fe 0x254406549fb871e 0x109422c841292a3 0x102c1e444138752) (w 0x49407149fd8752 0xae417849ff827a 0xaec17942b98426 0xbec1e54a01827a)) (q (w 0x8ec0324a0385fe 0x28164ad809280cb 0xdce1e483730795 0x281e1c4838d08ed) (w 0x223a504c3070a69 0xdac1e744fb89f6 0x9c4127436d86da 0x8407342718476)))) (q (q (q (w 0x109423a4a0b8046 0x27e411887c0941b 0x283e0fc858a93f3 0x1b02508c2bd0cb9) (w 0x4c0da4a13815a 0x25840064a158362 0xa840a482f292c3 0xdc0a580e8942f)) (q (w 0x286e0ba848a9433 0x287616a82d30ba5 0x287e3db84ed0f65 0x1be227dc4f509f5) (w 0x223c42d84f3001a 0x1be643189e489e7 0x1be24f2c4ed09f2 0x13ca27ac4f509fe))) (q (q (w 0x26438a44f393ca 0x11542c646f984a6 0x3400586c29443 0x2744544a2390ce) (w 0xb2e1658260944b 0x289e0db81610369 0x28a6019817b036d 0x16e2515c8c70f71)) (q (w 0x1d041304a2d8296 0x5fc0d84a2f84be 0xcc4b141b182e6 0x24320d8c1b10b6e) (w 0x1c7e42c88270e3e 0x1ea437987a51219 0x2784501890c8f53 0x258e23f8a1a904f)))))) (q (q (q (q (q (w 0x5fc4f0c2cd04bd 0x8bc1294a1b846e 0xbfc17d83c69463 0x28d612086be9467) (w 0x28de1c4838d08e5 0x5a611581690525 0x28e63b880ad0d89 0xbda08ec11d0521)) (q (w 0x243251dc21b0296 0x243251ec71b1046 0x243251fc727105e 0x162a520c72f106e) (w 0x8fc3444a438a12 0xd543564a458482 0xb342c5435589be 0x1ab6118895a89bf))) (q (q (w 0xbc2523c2410d81 0xbda524c213058a 0x293610a8a4b829e 0x293e32d847f0b6d) (w 0xb2e11880c10595 0x122240ec4c71039 0x7e42e44a5188fa 0x45e08b829094a7)) (q (w 0x29562ac82a911a5 0x8e611c83ab0bb9 0xbca52bc0ad0d71 0x11d208bc2bb022e) (w 0x126208cc119024a 0x2b43584a598612 0x85433a4a5b8eea 0x28f642a8a3c94bb)))) (q (q (q (w 0xf1a52fc4d71219 0x15f2530c6d10cda 0x299645e8a63914e 0x299e368866d079d) (w 0x14d2078c0f10825 0x2302534c3bb0482 0x194436848c18862 0x2514471898494d7)) (q (w 0x8aa536c2cd0462 0x8ec1284a6f898a 0x10c4533857a94e3 0x29ce056825294cf) (w 0x11ca4a1c53d1285 0x181c31349199232 0x10ac530857e94eb 0x17ec3304a618752))) (q (q (w 0xa3c14884c301ea 0x29e6148808914ef 0x12e42448523078d 0x8340cc4a7b861e) (w 0x66629c84b10956 0x16f2106c4db13a9 0x26fc33089f702f6 0x136426985270756)) (q (w 0x25b453d8a61078e 0x19b4365830f0972 0x10c42bf86d10d3a 0x27de04c890893ab) (w 0x11742c44a6181d2 0x22c4369857c94fb 0x1a4253fc20d09b6 0x9fc3ef4a818bda))))) (q (q (q (q (w 0x23fe47f85829507 0xfa2542c6791399 0x18a4303895b0a4e 0x61c25386a90d4e) (w 0x256c53a83e8950f 0x12dc54385250a46 0x8cc11a85b2950f 0x30c05f88b29513)) (q (w 0x196c23185b89517 0x914123830288c7 0xebc2db8462848f 0x22a2231c3ed07de) (w 0x162a1d7c3ad075e 0x2840744a8d8a42 0x18143124a8f8066 0x38c4db84749523))) (q (q (w 0x174a549c95f0d2a 0x41c08f804b0b9e 0x5b40ea404b820a 0x261453a89cc82db) (w 0x92c07d829883ab 0x272612489c88b9f 0x24720b6c20502d9 0xffc46b42058506)) (q (w 0xa8c3ef48d78a76 0x2a5609f82f294eb 0x15643eb4a978582 0x25fc17b4a998f7a) (w 0x2ec22a86da92ff 0x90411f83029537 0xc7a4cac251132a 0x1a4a54ec3dd06fa)))) (q (q (q (w 0x181c35346938c06 0x2a8645c82f4953f 0x24ea551c323150d 0x9cc4c34aa591da) (w 0xefc4524987847e 0x19ac0714aa7874e 0x10ea335c1410792 0x147c53e4aa9877e)) (q (w 0x1a8c30386df07d2 0x129a353c4a30d4e 0x1814246833f034a 0x19dc33d869b0c06) (w 0x2ab60a782f49557 0x2aaa557c8af0791 0x28ba555c4b308f6 0x147c49d4ab18a4e))) (q (q (w 0x148c2474ab387d6 0x261429383ea956b 0x18c41594ab7818a 0x157448646318ba6) (w 0x2aee1d883da9573 0xfa255ec6a10c99 0x156c55c4abf874e 0x17142e680489573)) (q (w 0x23f647e84769583 0x188c30386df1565 0x2340694ab38c4e 0x2361fc83f3026e) (w 0xbc254fca9f07dd 0xb0c4614ac3855a 0x237c1f74ac582ba 0x2d44ca4ac7935e))))))) (q (q (q (q (q (q (w 0x2b2e2e083e89593 0x2b3634a832f078d 0x1a3a567c4090a9d 0x2a4c36a4aaf955e) (w 0x25740734a938afe 0x23b44d74ad185e6 0x1b36366857e95a7 0x251e1d38431128d)) (q (w 0x243256aca830fb5 0x250a56bc2c5058e 0x10043f54ad9880a 0x24941e787e90862) (w 0x3a2200c8170fe6 0x2b2c23945db8bb6 0x2b6e45e86769597 0xc8c1f289c3150d))) (q (q (w 0x1fc24e1c2c30b0e 0x1c143de89c30b52 0x1fc24e1ca830fb6 0x270e4e187f50b2e) (w 0x2a0e10d815105ed 0x2a1e4d484070875 0x14143fa855314f9 0x1fc447684ab0a26)) (q (w 0x1f9c2188aa70cd2 0x1fcc20484070fd6 0x1bf41f28329102e 0x1fbc54389a90a72) (w 0x23cc3f449c39386 0x1cec142873b1386 0x270e2ab857e91e7 0x15fa543c2890fbd)))) (q (q (q (w 0x2a9e2ab845715b6 0x1cec4798a870f01 0x2a2413148f38fc2 0x86c32c85d3150f) (w 0x6cc0da817b02ea 0xb0415f86290c22 0x2dc4cb890095b7 0x27405285b295bb)) (q (w 0xe941fc87e895bf 0x100449280bb0642 0xc44072833f0796 0x992072c8f3014a) (w 0x12c2200c1b51226 0x5f40c387ef0a72 0x100606283290802 0x2402489c0991461))) (q (q (w 0x2a6c0734901816e 0x18fc47685ed135e 0x1fac0a78aad0c76 0xffc2cb85a90fea) (w 0x205c3f986fd0762 0x1d02492c8f3007a 0x39c0da8479073e 0x183c328869501ca)) (q (w 0x18fc32088af0bda 0x53c2188aad0c7a 0x24943f385a90fd6 0x1fcc3ee87e30a76) (w 0xf438287bd102e 0x1fa2072c7f111e6 0x1ef437e80e50802 0x396479803d0e0a))))) (q (q (q (q (w 0x100616185970fe9 0x1c143de87f101ca 0x162c471826481cb 0x5f428285530586) (w 0x144c25884ab0fea 0x1bf43f48329018a 0x1c143de88170fe6 0x2492518c53911e6)) (q (w 0x12dc3f78a310802 0x1c143de80e50fe2 0x39425c87ed0876 0x134c0ba88a881cb) (w 0x2741d489bf09b2 0x25b44528a7b014a 0x1f743f188af0d36 0x1fb425c88f30df6))) (q (q (w 0x205c3f987e70862 0xcfc06083268fbb 0x1f742f5864f01ce 0xc3c2d487eb029e) (w 0x127446387ed0972 0xf438287bd0df6 0xc9e47987e707ca 0x17ac4ad891301d1)) (q (w 0x1f72327c03d0c42 0x1fac0a7864f118e 0x1ef419387ef0b52 0x86c10988f30e0a) (w 0x39410a87a10fe2 0xf7420a846e864f 0x235c47b808d026e 0x193e1d883ff0a76)))) (q (q (q (w 0x1bee2c6891708e9 0x180c13281a9067d 0x39c2f485ef116e 0x1bec22a86db0176) (w 0xf7c1ee83090846 0x2a4a3eec3b1007a 0x2dc3af8437055e 0x193c19087dd0132)) (q (w 0x165c0a787f50aa6 0xffc1d885a90fd6 0x205c3f986fd064e 0x23cc38287bd01ae) (w 0x100429d80e50fe2 0xc9e3f887050f7a 0xc8c131852707d9 0x22dc31b87ef030e))) (q (q (w 0x1fd407385e90a26 0x1fc401e82c305de 0x23cc38287bd018a 0x39c2e386e48803) (w 0x1faa289c14f1276 0x1fd42a985130b52 0xca406284010b2e 0x3943f883270fd2)) (q (w 0x205c3f986fd007a 0x39647987050f7a 0x53c193c43108e9 0x39607287e08803) (w 0x18141318525094d 0x149633f867b0c52 0x148c1318a91094d 0xc8c29283ed0a4e)))))) (q (q (q (q (q (w 0x39456a4525818a 0x1bf609b80d281cb 0x1f760c1817f1165 0x24323f0c3ff11e1) (w 0xa0c3ef47e38a0e 0x2642072c0e50f02 0x22f445784311252 0x1f7e1418a748f03)) (q (w 0x150a3f4c68708d9 0x135c2be45438662 0xffc1ee47ef8aaa 0xa0c47847f18762) (w 0x14844c2481787fe 0x22ce21689c2914b 0x11d2479c47d149d 0x1222214c42908b2))) (q (q (w 0x15f21e5c3cb0a46 0x15ea244c55509a6 0xa941484913931a 0x90413e891e922f) (w 0x81c1058170923f 0x1474291893e840f 0x82e191845d0d4e 0x204a133c26f04cd)) (q (w 0x8f414c426f8ed6 0x1dae2a989a48d4f 0x6ea409c4370d99 0x15fa040c1b90102) (w 0x8c4151895b0cae 0x24960a789668caf 0x382494c8bd1255 0x16ac444493f8be2)))) (q (q (q (w 0x16ac44e49bf900a 0x2abc23a49c38b36 0x174c22f858c9463 0x2b43b04a4f943a) (w 0x29ee12082b1049e 0xf741ed80b10605 0x1af42d5800e9523 0x134c26c86609527)) (q (w 0x16a42d6880a955f 0x2b862cb880a95ab 0x2272571c9c3101e 0x24aa572c89b0b2a) (w 0x167c4444ae7855a 0x2bae11f86be95d3 0x1d744108aed849a 0x2bc62b586a695df))) (q (q (w 0x2bce34b80ad0ee5 0x28c21e82030791 0x2bd648886b28407 0x29d257bc91d01c9) (w 0x24445234af9923a 0x10cc5184a47849a 0x142c2c54a318292 0x9045754afb858a)) (q (w 0x90411f86bc95d7 0xac016826c95fb 0x9b654e83de805b 0x26f645788bd1379) (w 0xc8c0628a9f0945 0x2a7e1de8534953b 0x6ea2c4c5530b11 0xc4c45441bb8052))))) (q (q (q (q (w 0x146424a4aff861a 0x2dc4d64b01837a 0x12cc23d89829607 0x17062e083ee9307) (w 0x11e2582c0fb0225 0xff2583c39f02a2 0x6ea067c3b9019e 0xabc40940818102)) (q (w 0x204e259882c8377 0xb3449589351275 0x20b62a987bf0f46 0x102494c9290db9) (w 0x10624c849509de 0x24d64888a350499 0xfca51ac8210d79 0x13445334b098a66))) (q (q (w 0xbc1944a678612 0x35601680d48653 0x122a0eac45d03a9 0x1a22585c47b0966) (w 0xa0c4108b0d9222 0x2c4631f82f4961f 0x21ac006800b0d11 0x61c25b85249627)) (q (w 0x1e743ab884b162b 0x278c4508283050a 0x14ec44185391132 0xadc32b49e38a6e) (w 0x138424a46578ab2 0x241e1418906962f 0x74414e4b19816e 0x241604c89049637)))) (q (q (q (w 0x19aa58ec0ab0d11 0x18a4294466b887a 0x43c07d8688963f 0xcae017832a9643) (w 0x287a3d3c7e50f4d 0x139c4f244fb89f6 0x13d627584f48fcb 0x295a4f2c0b31425)) (q (w 0x2b544df4a13816e 0x33e2a480ce937f 0x29ca209c55d0825 0x12cc4ba4a1f8482) (w 0x22e11a808a92eb 0x269a078c56301e1 0x92437645638552 0x1b2627b86c88ddb))) (q (q (w 0x34203ec14700f9 0x68404340d18a92 0x269e4308a3e8a93 0xeba51fc8691481) (w 0x244c343af85fe 0x29061568a7a930f 0x11823e1c38d0f85 0x8c5454461871a)) (q (w 0xbfe17f8ab094af 0x23a23eec0250fb9 0xbec57f48e9871a 0x171433183a094e7) (w 0x11d4239807906d6 0x253c091838f0046 0x1a54197893b03fe 0x1b4433683c70daa))))))))) (q (q (q (q (q (q (q (q (w 0x29f431b83a708ba 0x154c2bf86cb11da 0xe5c25740798862 0x15bc3d341ff8726) (w 0x22a197c5710ada 0x1c4c3408b813a 0x19ae051866a929f 0x133a4c3c23b15d5)) (q (w 0x133e0e884e50a22 0x29ee27b84e51445 0x196253ec17d1051 0x8cc0bd821b0426) (w 0x256c1328955036a 0x61c01e86290c22 0xec4046826c8c23 0xf456d86109517))) (q (q (w 0x25ec0da4611830e 0x39c30f826492f7 0x26ce12489b29563 0x1b7c56dc94912b5) (w 0x129c35486a30c52 0x1a8e23d8187096a 0x12b257fc099133d 0x125c0a94b239042)) (q (w 0x13bc2708a2282a7 0x9dc29e8ace892f 0x10f41d3846489c3 0x52422e86fa89df) (w 0x109c4864a23886e 0x12240ae857f09b2 0x2b4c31d4acf8aa6 0xb0c3e84ad3918a)))) (q (q (q (w 0x179c0654b259126 0x8f44674b278536 0x15d407e82989653 0x1ba62b986e89657) (w 0x2b435f827f1221 0x22bc45e8912965b 0x1ad602e86b49227 0x2bae5758b2d04a5)) (q (w 0x2cb60a6803701cd 0x2742085c10b03e5 0x15ac4f4858509f2 0x1b1e04e86c689f3) (w 0x3f42ba82290895 0xd761ae83668453 0x266a1b3c23d049d 0x166438d444b8076))) (q (q (w 0x100c194499b8e5e 0x223c25c884693a3 0x7ac11082e893d3 0x73c1248007040e) (w 0x223c25a8894965f 0x13f40064b318f32 0xc8c0628ac69667 0x1dfc3cb873508ba)) (q (w 0x1e4c3c487910f36 0x13fc275800c8f2f 0xb7410382e889d7 0xb8c37485730266) (w 0x13c026800d05b2 0x73c00382290492 0x7c42748b32809b 0x26d4112821e840f))))) (q (q (q (q (w 0x64c4d9421f800e 0x13c02686ec844b 0x119a026c0070452 0x92446742d9818a) (w 0x88611081ea85bb 0xb8e0e7804d03e1 0x119e0f884eb14f5 0x226a274c3830221)) (q (w 0x1c11482e309d6 0x73c003822908ce 0x1b244474467809a 0x134103800903e2) (w 0x13ae0038229039e 0x1834457869b0795 0xf2e01e830f036a 0x25ea27fc0b304a9))) (q (q (w 0x2224423814f007a 0x2cc3a989e90b32 0x1e6415a8b2f04a6 0x1bb40f5820f040e) (w 0x87c272817102fa 0x8a400686e901f2 0x9240e7804d000e 0x88440546c98e0a)) (q (w 0x34272804d039e 0x7c436480070452 0x672110c1cf009a 0x9240f581710402) (w 0x6840cec1cf009a 0x139658a88468403 0x87c0f582230f31 0x73c026829501f2)))) (q (q (q (w 0x7c2100c201000e 0x13a2111c79909ee 0x67410f81f101f2 0x13410089b5025a) (w 0x1c141108007039e 0x27a41e58846825b 0xb7426888730ea6 0x83c0038229040e)) (q (w 0xb8c27b817102fa 0x1340f5822109d6 0x9241268285039e 0x894111899f0132) (w 0x73c0268221025a 0x5c61418910809b 0x24aa0cec54d049d 0x7ae1568ac3117e))) (q (q (w 0x806156843111fd 0x2442103c7e10651 0x14e4255421f84f6 0x88e1c983970443) (w 0x8964a988bf02b9 0x8a614185190371 0x9ee0a4843711fd 0xa2114c22910c5)) (q (w 0x214c03c884f080e 0xe5429e80cf0a9e 0x165c435839300c6 0x16a40de88570cfa) (w 0x102067c1910a32 0xa2020c54f07ae 0x215c03c884f016a 0x14ec42980630b52)))))) (q (q (q (q (q (w 0x126412880411602 0xab4067819f047e 0x21ac11187ab00d2 0xd5c2bc85030b2e) (w 0x16ac3ff828306c2 0x1062cf88668053 0xa611488630052 0x8ec11f84ab033d)) (q (w 0x18e1c98069072e 0x2472014c0290f19 0xb8443540cf84e6 0xe5c2ac85530f4e) (w 0xd7c1b0839506ae 0x6e429680628323 0x18e1138283049a 0xa20cfc9831079))) (q (q (w 0xa6431878d00c6 0x25d2031c59710d5 0x215a0dcc4310d3e 0x1a8a0dcc1b90b52) (w 0x117438287c90586 0x214c19185a910ae 0xe540dc884f11ae 0x16ac3ff85530726)) (q (w 0x18e268883d00c6 0x29ec031822110bd 0xe4c1af839709ea 0x140a031c02910c6) (w 0x12141b083570b3e 0xef2031c86300c6 0x14d412883d707e2 0x9a40cd80090932)))) (q (q (q (w 0x9dc4a1823b063a 0x14f4111835f00d2 0x19c1b0857705ce 0x9ba034c35f00d2) (w 0x190c45d82f70292 0x57433a86d70e8e 0x9dc1af836106ae 0x215c43580690486)) (q (w 0x85415685a90b2e 0x6840c885ab0ffe 0xab411240698f56 0x16ac3ff4191842a) (w 0x165c43581910337 0x125c3d580690f92 0x18c42d84f309e2 0x1344431835f06c2))) (q (q (w 0x8c44f040298052 0x1a60c3826480c7 0x9320dcc2b7142d 0x7fa0dec23b04ea) (w 0xa424a4195832a 0x8861618ad283ff 0x29fa114caa50c75 0x2ec1f7426f855a)) (q (w 0x117419186a285bb 0x214c46b884e85c3 0xe1c1ca82e113aa 0x216c40a870d0726) (w 0x2be441e855303fe 0x21ac111885f0586 0x1f242d4859710ae 0x1043c688630e0a))))) (q (q (q (q (w 0x67c429404190c6 0x9a4135817d019a 0x14f40ca824310be 0x1f2407286a10e8e) (w 0xad415e86cb0cea 0x7ac5738553044a 0x215c43582ad09b6 0x16a42cb87ab10ce)) (q (w 0x146c10782270b3e 0x218c1c883970082 0x66c0ff885b0052 0x33613f804190c6) (w 0x1f2416182291559 0x215c06687ff04ee 0x167c43385530b52 0x146c107859710d6))) (q (q (w 0x218c1c883970082 0xee406940298052 0x214c13b83f307ea 0x35c2a5854d0052) (w 0x1041c98067072a 0xa414287468053 0x11fc2ea40298082 0x19e11e89368083)) (q (w 0x3361d3845d1461 0x952069c08f133d 0x584131419584fa 0x66e19183e882c3) (w 0x2aca0cfc2791265 0x179406541ff88ba 0x88e0d380e68197 0x23da113c5f901e9)))) (q (q (q (w 0x15cc26742298642 0x556014815484d7 0x32035c02900d5 0xa4005400d8052) (w 0x9e601489608017 0x4b2170c02908cd 0xa4026412d8052 0x13637e83f28053)) (q (w 0xb8e0a788fd05e5 0x99a173c4c306a9 0xfe2133c17d056a 0x352015c02b005e) (w 0x34181402f832e 0x35618d83690016 0x91e29a82471575 0x14d218ec3b70841))) (q (q (w 0x1fc0ad43578772 0x1fe08781130256 0xb5a087c0d50931 0x3542494113824e) (w 0x165c2cc88888257 0xd8600586c086bf 0xd821c3c42308e9 0x2c45044361801a)) (q (w 0xbe004802e8723 0x29e216dc0b705b5 0x1b644eb411d823a 0x2b321c9c2bd142e) (w 0x1b7437188af0c0e 0x154c2774395874e 0xede2a98a22872f 0x145c24a43cb90ea))))))) (q (q (q (q (q (q (w 0x5242a981ba87e3 0x11d2210c45d07eb 0x18044b64467827e 0x130e187869b115e) (w 0xbd2267c381063d 0x13a62dc89dd0426 0x8c01384530e2d 0x13be22e8abe89d7)) (q (w 0x13c609d81450b71 0x2692281c21b13b9 0x5240dd4519855e 0xbcc10d81528377) (w 0x101c3b6415385e2 0x24341cd84728bcb 0x1b5409f81510d2a 0x11742eb86cd154e))) (q (q (w 0x141c3e1413f8aa6 0xff2239c58b15f6 0x18061d2851f1442 0xf8233ac2af00f1) (w 0x99c25343e1860e 0xfa428f85230b1a 0x99e47686370d42 0x283233ecabd067d)) (q (w 0x140c17b469f88b2 0x13c652484f105e6 0x99a1dec41f0779 0x2852133c63705ba) (w 0x1f6a16ec29b0436 0xaf43de441f933e 0x23b456d45038586 0xa435f46a3916e)))) (q (q (q (w 0x14140be84ae8d93 0x98406387dc895f 0x2bf412940c784be 0x10c41ca86ce8d9b) (w 0xb742d946d988ba 0x142c06485e30bce 0x228c1198235024a 0x61c4ad86a300d2)) (q (w 0x49635088b70586 0x2b0a16ec23d11cd 0xa1427f450b842a 0x1bb62cf87d48dd3) (w 0x99237ec36714e9 0x162a386c023004a 0x231c44847479376 0x1e9e46185d68f1b))) (q (q (w 0xc8c3d5c30b14a5 0x13bc2c782f5078e 0x18dc4768643115e 0x1a64347855b0aba) (w 0xe9c23a86fb0d1a 0x1f343e2843308ba 0x13be0a487c10f96 0x26405580cd15e9)) (q (w 0x394142823d049e 0x167c43f40cd942e 0x190434a88ef08ba 0x1bb2066c765019a) (w 0x100c2b080cd0586 0x1d9c16186d8819b 0x1d742f287790ede 0x1e9e15787a68bcb))))) (q (q (q (q (w 0x163c17a87ab078d 0x15744768643115e 0x1a3434c868f0ab6 0xe9c4778aa30df6) (w 0x20cc440884908ba 0x1eae0a484330f4e 0x13bc3d583cb10d9 0x1f5c33a87cc8797)) (q (w 0xb0c1e544ef8f96 0x100c06685e509de 0xd9a066c6e9037a 0x157c51880e50132) (w 0xe9c14286fb0797 0x524201879108ba 0x1e3c3ac82c30866 0x1ba40de80cd0efe))) (q (q (w 0x8f4142824c819b 0x1f6a277c2cd0fb6 0x10cc1ca8945123a 0x1fec277828508ba) (w 0x20043b084031006 0x1ba40de80cd0f7e 0xe5645c8062819b 0x31c27882330b6d)) (q (w 0x29c04f88b70c86 0x51409d86cb0dae 0x10f43d385d7072e 0x2154574888b055e) (w 0xb0c437871b1046 0x100c43c87930f9e 0x6f406688050ee2 0x2c2204fc4070dd2)))) (q (q (q (w 0x1dc23c40a78a5a 0x14cc4dc8260818f 0x267c07240cd845e 0x33629680cc872f) (w 0x22fc3b545e584a6 0x1eae0c380628ceb 0x952252c1870949 0xa142a747bd850a)) (q (w 0x1f343ffc53b0f93 0x1ba43ae481588ba 0x2c6c005483d837a 0x223a427c24b01f6) (w 0x1c2c3e448538b3e 0x18c471858c8e17 0x27c3ff48578abe 0x1f2629c87c890b7))) (q (q (w 0x2be42eb485f912e 0x10c44d786dd117a 0xb0c14285610ef2 0x20f6374876d107a) (w 0x20f422e87ff0edd 0x1f5a41ec09f0dd2 0xfd60de86ed07ea 0xfd2080c1330201)) (q (w 0x20f404f81bd102a 0x2444055800e8267 0x394142823d049e 0xfd6161818710ae) (w 0x167c1fa87c91129 0x3941ca8a1687eb 0xb0c0c38285123a 0xe561fa845d0e16)))))) (q (q (q (q (q (w 0xb0c351868d11dd 0x11743ff888087eb 0x10cc3d3885f07ea 0x1daa1fac2c30292) (w 0x19d4179470b917a 0xfd443a8675855e 0x52409982c3072a 0x322099c09f107a)) (q (w 0xf2a1cac3a70756 0x10cc0a486fb0a3e 0x1e3c14282c30797 0x1174478879087eb) (w 0x1dfc41e828507ea 0x4ce04f81bd0266 0x1fea1fac5790e4a 0x203442d88030db2))) (q (q (w 0x13bc099880107ea 0x4ce09981bd0f7e 0xfd63dc82a30f41 0x13be2858a110fe5) (w 0xfda33ac1490ce9 0x2a6c4d746d9904a 0x1e8645b88ed04c2 0x172435b839d0b7d)) (q (w 0xabc17947f38a1a 0x92447347ff8292 0x1a8c4db8068902b 0x2d43de4825916e) (w 0xa72099c133107b 0x392080c2970202 0x2a6c2c6429d86ce 0x265242dc55f0a2a)))) (q (q (q (w 0xb7c4ad485f8e02 0x1b94365862910c7 0x219e22e86cf0d46 0x9522f2c8b70bc9) (w 0x26a4443486b9472 0x22ee0998ae89173 0x1faa461c4ff0ee1 0x230c21e8657123a)) (q (w 0xa1445c82851116 0x1f3c04f886f1176 0x4cc4028793037a 0xaac179409f907a) (w 0xa0449a41338292 0x12c20dec1bd013e 0xe342c741938326 0x643a3458f871e))) (q (q (w 0x178414d80a903fa 0x21406485e30bce 0x7f414d40a98b1e 0x147c1ca858b0bce) (w 0x2a62c780a90792 0x1af2064c0b31195 0x1ae21cac9111242 0xf2614089111242)) (q (w 0x54417a807b08f1 0x119e22f846682a3 0x2a612f80a904c1 0x9321e4c3c9013d) (w 0x11743598403014e 0x32435283cb08aa 0xa240b88921060a 0x29e0de82c3013e))))) (q (q (q (q (w 0x29c04f82890729 0x2ad41e340a78792 0xf1a064c69d0cda 0x149c54489910032) (w 0x5440fc80a90ba6 0x190c45b870d12a6 0x23b42c5858f0dae 0x28cc16185530d96)) (q (w 0x1a5423386d10cda 0x6621885d70daa 0x62054c0c90da1 0x19d400c41bd80f2) (w 0x233405343958586 0x248436240a7813e 0x29c04f82811222 0xf26257858a814f))) (q (q (w 0x2b121e5c23f0d89 0x248434445e189b6 0x179e14085e39222 0x21da3a3c2850bc5) (w 0x29c3a347eb91f6 0x201627f877a814f 0x3a22b0c4330ac1 0x142432d48b98066)) (q (w 0x22ee21e87a68a13 0x72461c77113a6 0x5c44f2401d8066 0x1c6616187189197) (w 0x1c0a465c8cb1359 0x231c3d74703814e 0x17142ad8a428f5f 0xe8433286630c8a)))) (q (q (q (w 0xdac1b780c8919b 0x130e25c84c28193 0x157415986350cc1 0x55a2aec55f0ab6) (w 0x3a22aec55d141e 0x1bc0e281c3144a 0x7a60f481e30086 0x2b0219bc3371199)) (q (w 0x9cc12746358022 0x2a2451742738476 0x6bc06d826491cf 0x239c4f940db8306) (w 0xbec19b41838dda 0x163c07483cf06da 0x60c2e943379416 0x22ac19b48ef8b1e))) (q (q (w 0x23c623c869f047a 0x14a425f83c5091d 0x12ec2ad847d0b16 0x2b7c2db86ab0cb6) (w 0x6bc0c3817f04b6 0x274052858f036e 0x1bb414189f3036f 0x264484824f1466)) (q (w 0xe7403b80e901ce 0x119c23c88f1160e 0x183c34a8a0b0d3e 0x23b4457869b0bda) (w 0x18f431f86410c86 0x8f40a782f50c76 0x1a34290821c878b 0x117c23380c10df6)))))))) (q (q (q (q (q (q (q (w 0x94558421d829e 0xcda25dc0230042 0x18fc47688af0bda 0x11e434f863b0c7a) (w 0x162c0fc88ee8a53 0x13ec24a455b802a 0x199c1d0897d10a6 0x22dc47346ab8b7e)) (q (w 0xdc43348673003a 0xd1c00ec36d06d6 0x174c31982b30d56 0x1bb42bc82130536) (w 0x11e429488c513e6 0x156a159c14f140e 0x3a41e7898d05f6 0x22dc47685c7115e))) (q (q (w 0xacc34686990d1e 0xa2c3828939029e 0xace1e28aff047a 0x1bec34788af1319) (w 0x1c9a1a3c45f08ce 0x2a04074436d8b3e 0x1ec03a85da88cf 0x2bfc1a3836d0566)) (q (w 0x71a03dc14f078a 0x174c0c1800106a2 0x1bb4118806303fa 0x26b4000c9090abe) (w 0x26405180a5013a 0x1a542c58a0b0a52 0x22dc31588ed0bda 0xe3431d863f0c82)))) (q (q (q (w 0x157c37d845f08b2 0x22b40f687b68567 0x129c25a885309f6 0x12040df839b064a) (w 0x1b7c049829308e6 0x1894311862d0c0a 0x60c3ee85b70c42 0x117422f838d0abe)) (q (w 0x20ba0c1c6490462 0x3d40c141ed8b3e 0x13a414d85d30bf2 0x117c22c838d0426) (w 0xbd4376820f13ce 0x60e4f981ed029e 0x394159855f0df6 0x264484809d014a))) (q (q (w 0x162a1a8c14f08f2 0x22dc31588ed0002 0x2744d683510d1a 0x11641c68099014a) (w 0x279c2af86fb08be 0x6072814f0566 0x28121a8c0ad0eed 0x17a445b862b11da)) (q (w 0x3d40c1803301d2 0x1bb41188973017a 0xa6c2fc89e708b2 0xe340a782f50426) (w 0xacc2af86fb08be 0x238c0314033829e 0x55c0fc81f50b16 0x1c14019877f06db))))) (q (q (q (q (w 0x157c37d845f071a 0x407282b305ea 0xce0a7847900f6 0xa0c382836d15dd) (w 0x117c1c680330342 0x279c17a855f0df6 0x1ec072814f0566 0x55c3c386ec8067)) (q (w 0x7e400a82fb0e0a 0x22bc2c580e9079e 0x1a3c45b88ed0b8e 0x4019868d0d32) (w 0x157c37d845f071a 0x3940a782b305ea 0x208400f400180f6 0x1bac37b82771222))) (q (q (w 0xacc4f380010976 0x603d80e5029e 0xe743768a33036d 0x1a540738479160e) (w 0x22bc34d85ed0c1e 0x18fc320864311da 0x86c17a863b0c7a 0x24244d689f3006e)) (q (w 0x560a780510132 0x17b434a80c701d1 0x542019c63f0c82 0x54019807308ce) (w 0x157c37d84590002 0x60a7807b01ca 0x13ec3c388f3163d 0x8c42af858503da)))) (q (q (q (w 0x1462cf8860802b 0x27cc25d8531002a 0x108c0a783970dda 0x2740528425085e) (w 0x2644d689090786 0x1ce3818001002b 0x1df401480ad0d05 0x287c007407b8eb2)) (q (w 0x7e63db80c78052 0xace072859f0ac2 0xdb63b180ad05f1 0x18bc42385ed1249) (w 0x157c2c584c70526 0x17741e0848e878b 0x3d41e286dd0d36 0x269c14d847d0bf2))) (q (q (w 0x157c212842f0866 0x2a8416443c590c2 0x13ec2cf83c50426 0x2f4298858509a2) (w 0x8c44b984bb0182 0x24244d686ed13e6 0x108c03982b3029e 0x1eda1e2c7030002)) (q (w 0xc7443f44678b3e 0xc762c2859f09ea 0x13d413c859f001d 0x119c18e85690ace) (w 0x18a13cc58d08aa 0x171c31480e9034e 0x1bb453682790dca 0x53c17a820f0e0a)))))) (q (q (q (q (q (w 0x29c0ac89f30abe 0x56c2cf8060834f 0x23b44a282790106 0x42405681a70c76) (w 0x15e4053808702b2 0x1572030c55f0516 0x7d40ab40838b1e 0x18a434a8063140e)) (q (w 0xbd404186e50dc6 0x20e0a784bb118a 0x11cc14d82270125 0x163c2c5858d03fa) (w 0x22dc31588ed00c6 0x30405e80830c76 0x2bbc11889730976 0x5c4141870506da))) (q (q (w 0x157c1e280610342 0x53c2bc80730566 0x109421784330846 0x5a2030c7030002) (w 0x16dc2fd823701ea 0x24244fc89230cb6 0x264052809d0786 0x18ac212842f0866)) (q (w 0x4a418e846680e7 0x29b40ad8531025e 0x24244d686ed010e 0x2c42041c28b0af2) (w 0x53c38a821b0bda 0x4a6056800e8127 0x5c40b4c5610b3e 0x20c04c809313e6)))) (q (q (q (w 0x108c030806d0566 0x638180a70002 0x1c143cf89c90d7d 0x15ac578899f011e) (w 0xb0c15e80e500c3 0x293a000c001056a 0x163c51788e70a42 0x53c1a385288107)) (q (w 0x3a0fac6410d2a 0x89e0b8859f06a2 0x17b44b3859f108d 0x53c10a82f50c7e) (w 0x26449c89f304f3 0x2042159c23d133e 0x11e42db829b073e 0x3d403985f70bf2))) (q (q (w 0x27ac2c780a5013a 0x1a7c31f85ed1416 0x7f414886410d2a 0x5942af88ed0b16) (w 0x252c0e288b700c6 0x18ec31586ed0462 0xc760a7829f05e6 0xcc01c88111245)) (q (w 0x3a42fc85fb0536 0x71418e80bd01ea 0x18c4a5829103fa 0x22dc37682310a2a) (w 0x162c4f5858f0c56 0x282c2af863b11da 0x1a5434f863f0bda 0x53c14f82f30c82))))) (q (q (q (q (w 0xace15980e50e0a 0x4cc019c03303e9 0xacc05184330267 0xb0c4e342b3829e) (w 0x1c0c00082b3063b 0x28c0a781328003 0xcc46a41338866 0x10cc05182bd029e)) (q (w 0xa451c82528067 0xd4611e87710567 0x1f3a000c00115d1 0x20c21e2c2c30e0a) (w 0x2e2212c1710506 0x9344d684678482 0x2302240c2830206 0x26c227ac553055a))) (q (q (w 0x15ea064c4d90192 0x134c054c30f0152 0x11e4064890d0742 0x199c21885530d3e) (w 0x104c48644fb8b7e 0x15ec07984d909a6 0x1a3c45788bd0d8e 0x174c2fa84fb0d1a)) (q (w 0x39a079c4310aa6 0x134c03b865b0196 0x1a7c23c84fb09b2 0x32e03d825280ef) (w 0x1b0a209c02913c9 0x10c403b4529815a 0xa44f2899e80ef 0xab4151873701ca)))) (q (q (q (w 0x1cda00cc0190a63 0xab453a86fd0826 0x23ac39c81bd0827 0x620dec6750e66) (w 0x6633a873307ca 0x643a5853100f1 0x9dc39c86750e66 0x660538755037a)) (q (w 0x104c39941bd8002 0x1c640de4413855e 0x24c19b41bd814e 0x22bc31d88ed029e) (w 0xcde31f85ed0c7a 0x2c1c596839d036d 0x29406d8083006e 0x1a6c2f6860f066e))) (q (q (w 0x18fc32188b711da 0x1a7c17a863b0c7a 0xde10e814f08f2 0x85410d82130c61) (w 0x142206dc21d006e 0x8d4119858b0b6e 0x22dc51780830a42 0x29445c41b791da)) (q (w 0x6dc57f8092873b 0x18fc2f6839d0a13 0x1ee410a82f50c76 0x21943958833029e) (w 0xa4294899e8a63 0x36c21785310a53 0x219439588330ef2 0x36e145814f0d3e))))))) (q (q (q (q (q (q (w 0x22444be801d0741 0x17142e98663118e 0x11e401b87b90426 0x10cc09983470126) (w 0x1cac41980db0146 0x16bc13b87d710ca 0x20a00ec14f0002 0x1422041c21b0426)) (q (w 0xe740418037085e 0x18fc45b88ed0bda 0x20cc00e88c50c76 0x9dc3eb88650e56) (w 0x760a7869f0002 0x18842f5839d0f0d 0x71c23f848e81b7 0xe841a5836f06d6))) (q (q (w 0x171433186c70986 0x1e3434d88af0c5a 0x86c10987b901b6 0x11e410e8037042a) (w 0x1a7c432872b1066 0xcc118855f029e 0xe740f485b08267 0x185c2f68515023a)) (q (w 0x18f431f88b70c56 0x854277829f0c76 0xe720f4c2310abe 0x18ec31f81b70bda) (w 0xf044a08292836f 0x11f411c85dd01ea 0x18b414d890d0bf2 0x238c4f540f58d36)))) (q (q (q (w 0x3d43c642938596 0x36c0db8aad0426 0x21943958833029e 0x1ee421782310abe) (w 0x18ea07ac2930066 0x26417a812f0bca 0x1b4049821b02b6 0x10bc04381e901ea)) (q (w 0x39401981330846 0x53c053869f003a 0x21943958833037a 0x16bc13b87d70f36) (w 0x20a00ec54d0002 0x190c2e38aad073a 0x1a3434c88b711da 0x237c4a44087829e))) (q (q (w 0x11740ea89cd01eb 0x4bc00e8880825f 0x1cac3cd87d7010e 0x413b81bd1066) (w 0x23340298076803b 0x130c2f6809d0af6 0x18fc19b88ed117a 0x11641c6863b0c7a)) (q (w 0x32437d845d08be 0x10c42a9814f08f2 0x1de10980f280a7 0x1e9c0298aad02a2) (w 0x117c1c688c10546 0x53c2a984310df6 0x2ab410d807680a7 0x1f4402986990c86))))) (q (q (q (q (w 0x117c1c685af118e 0x154c46082a30df6 0x13d43cf87c10dee 0x9dc0a784310f4e) (w 0x1eca029c2770efe 0x2bcc12940778876 0x1dc46387730052 0x84c27d823d077e)) (q (w 0x13d433a80370436 0x39437d845f071a 0x12ec2a988c10546 0xefc000828300a6) (w 0x10c40a7858705d6 0x83c268851a806f 0x162c556857b0a0a 0x19b447686430da2))) (q (q (w 0xdc51986690ce6 0x53c23c83990aa6 0x7e43bb40378862 0xa8c07284f50cea) (w 0xde01b85531182 0x1a3c04388af1465 0x14c25d8431006e 0xbac1df80010506)) (q (w 0xa0c065814f0b0e 0x39411e84f50cea 0xde2a988c10546 0x1dcc3d9802915e5) (w 0x8f401b824c80a7 0x154c46082a301ca 0x161c17583bf037a 0x1de4638b24806f)))) (q (q (q (w 0x1e7c064c4fb0faa 0xb142c3821b042a 0x1bdc141877f058e 0xb0c13b87c70f82) (w 0xdbc52f40cb829e 0x161c06441338402 0x1bdc0a782c7058a 0x1e7c16187c70f82)) (q (w 0x1bdc16382c50266 0x1a7c16187c70f82 0x326218814f08f2 0x32c0648b070f89) (w 0x32616182770862 0x161c3ea80f300ed 0x53c15e82c7058a 0xb0c3e387c10dee))) (q (q (w 0x175c156879f055e 0x22f437c82c30862 0x32434c868f0b8e 0xb0c14182770efe) (w 0x1de15e80e5047a 0x1dc064c2bd15ed 0xbac1df81bd006e 0x8c59340378b0e)) (q (w 0xcc591877880ef 0x1d5448e80e50197 0xefc0008037014e 0x1f5a079c58705d6) (w 0xa0c13b801d0586 0xefc000803701e6 0x172200ec58705d6 0x252c23981fb098e)))))) (q (q (q (q (q (w 0x26441e785270616 0x2c1c368866d0c56 0x162c22c86d50d2a 0x1b2c4768553057a) (w 0xaf44d784310bae 0x242404c891d01ca 0x23b43a183950e72 0x104c03c85d70d96)) (q (w 0xbac05386e70e7e 0x230201bc4310b0e 0x154c01b80c915f2 0x6ac0fa8aac806f) (w 0xb0c00c40c98126 0x161c05382770e72 0x6601b857905d6 0x1b1c0d5807701cd))) (q (q (w 0x171c3368a3b1496 0x175c36b86d10c86 0x1de0a7843100f2 0x1e7c3ae80ad0d91) (w 0x1dc15682af04a6 0x140c3e3877f047a 0x1de16182c5058e 0x12fc243836b06a9)) (q (w 0x162c51983cf08f2 0x23b445789130d22 0x3a42f485eb0bda 0x94c04c807b0192) (w 0xe3422c80e5047a 0x230427a86fb0546 0xa0c13b80770cea 0x1de0a784310aa6)))) (q (q (q (w 0x1d740148a1f0d7d 0x62079c79f00f3 0x6600e803700ee 0x2e201bc1791649) (w 0xda03bc08f077e 0x3f4086806109f2 0x8f412982b515e2 0x1dfc578825300ee)) (q (w 0x247414182770fae 0xad42c380e5047a 0x281a01bc2c3057a 0x6401b40618d2a) (w 0xbac2c380a7003a 0x161c0538a46806f 0x5a423a407785d6 0xc1435983fd08aa))) (q (q (w 0x12ec04380bb0d86 0x2bb41b689731326 0x14cc120823f0132 0x6412682550a5a) (w 0x394019814f006e 0x1de48e80770e0a 0x90411f82270d05 0xcc065824d04aa)) (q (w 0x247407280770e0e 0x641758587014e 0x29c00c870680ef 0xf3a065c2eb0b0e) (w 0x23b445780830036 0x2ab42f485eb116e 0x53c06481f501d2 0x76c3dc40838126))))) (q (q (w 0x6dc29488c5155a 0x20c219842f0ef2 0x8f412980990126 0x21c34f8865003a) (w 0x1f5c0a788330e56 0x1dc065803704ee 0x187c03140fd8032 0x2ab40d581a301d2)) (w 0x24c041842f036e 0x4360a780870d3e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5152358504695070872769140565221412),(1,14794586003383372529668),(5,128657491853459),(6,128657491853475),(7,16107454610),(10,344386858786046824658008585299866027204624),(12,8264713370900542169153),(14,8264713355506573910052),(15,10872832007),(20,102815948365981),(21,1108004270019068039),(22,1107986675685277831),(23,609136322690525066581593317528),(25,38386973823956482363990041),(27,8264713355506573910079),(31,9740205152083120300036),(32,124825317342716425280978979),(34,742796666782169733297973993489),(35,25942680003081725013854013281011702741382419578886),(37,212522434585259103273066868442397856799337966311882756),(38,4990007617582793537179848369430674),(40,2072655),(41,8412557552662201335836),(46,14942214005766452543494),(48,235851754364960),(49,1396185707433091110),(50,1581239),(51,117110539223197),(52,11437445230550092947478),(53,95668115996806),(57,37726371503356884294545615559358487759704723464198),(59,8264970077178813915201),(60,842273197486686236),(61,6899838970221339934748),(62,1062181872851422762905601449992),(63,554663635604186041877978603668),(64,101166412513432),(65,11601750957694206061624666914190056358001279926278),(67,480499805554402397260332219024734733672454),(69,15237393441090730926099),(70,609131789255712101706524459157),(72,16913277052),(73,29318849481630058291560465),(79,1008911880922800255),(83,139653010686105),(84,309521886043794948981476892708),(99,131953946108061),(100,172879561151477784534317602556615558594569),(101,8264713355506573910040),(102,93699942347398217105653815),(103,12550856873),(104,628941247846624910751009652919),(105,12550627475),(106,1053968221517553861),(109,566250961775072643648511187224545628200976),(114,1523770),(120,124826276785104381853261853),(121,842273189500649500),(122,1544804497485185075),(126,623989486545384371835009245225),(128,75565907348601459046580370),(133,8707655931443618734229),(134,95041543767368799955698304089902395587938819332276230),(135,128658230165717),(137,2555818842243952729146609094492166),(139,792376530320781445275872280607),(140,1585320401322631191),(142,28683330126454147512456834814838543505086860197911),(146,37728311696774038557440643815903342010556739682310),(148,131952268255381),(149,1062978170289602773),(150,1035930730243580061),(151,38386973832974676936548377),(152,14295646361),(159,95044101629417819400699933778277882118643209216573446),(168,106397278479194287239577617),(169,3568249913155088812065552434829159434683613190),(170,1013405584475791494),(171,193133457167108237248782532614),(172,1008911880453062808),(174,1711437685778645052),(176,11437229051169701388310),(180,9334782166356793729109),(181,129358678485806842428817443),(182,128654404575399),(184,1384611),(193,131653070555391383891218243849599287023638936719218679339240439812),(198,10847144907794660253730),(199,10847144912193109426215),(200,38388006945207401260097577),(201,1108012515215089827),(202,12953264276),(204,1040440377788924066),(205,12618036868861838114889),(206,14564081812),(207,14497013929),(211,1078502368931642681438699468527244143162592846326768569754676103421972),(216,540417582215828345356596821566431277760518),(220,11806353092076055748637),(221,4612235510914549817373),(227,15768827496442123310264593983873584913044992463107832351424518),(245,38388006913682204338290733),(246,2072643),(255,11474446824332170084374),(256,309517654397525855717827125280),(257,37782916742528135302717465),(258,1532073),(259,14295818424),(260,131403183644834),(261,38387453524891685003911241),(262,107599010100150317097525289),(270,314466089824105922208752459801),(271,12953395363),(272,314474552489441271388867846169),(273,84626615338612293112111126),(274,38388006945207401595723824),(276,9076770979996406825031),(277,1860053722890649650),(284,15385134050510079746067),(291,5071211533911136053717542293135494),(307,8377090783555639093826377032065094),(309,1085496718316232877),(310,1026939476592181396),(311,309521885896220999688992956457),(312,12953510036),(313,12282306708),(316,626426978727884051357345456148),(317,37782916796561984982482973),(326,1053962173263904832),(329,4685909876325365309465),(330,104466155389082),(333,14794640053176776130566),(334,12349243450),(345,67706745782438653120479260),(348,11806208974139200757801),(356,1396148323769245737),(357,1396148323769114649),(363,2555776747748960717202868393869318),(364,866587045224723671739441291287),(365,1139529467410686109),(366,139104731414715),(367,1711436584052031539),(368,842268249014116476),(369,29319919473864323361112089),(370,9297996750854388424749),(371,269901155030468521481902325803),(380,10872832067),(383,6287752498754880331020211216056324),(385,108312768168070),(386,13355991186),(387,116009349562502),(396,11953940561512800755716),(398,139096744271935),(399,15302492357),(402,179226167279687),(403,12987070831177568526368),(404,1753287),(405,1884359),(406,14497145016),(407,140204578537530),(424,1008909132478808092),(427,1126035161202704531),(428,112710814679174),(429,1135030266232471708),(430,1135036313747824796),(431,2089056),(432,1053962173263577112),(433,120407396073606),(434,129203489095814),(435,12550865044),(436,128657491853447),(441,1531270608053706772),(451,1585388571379613728),(456,75566940483363176556175494),(457,4685909891719199416349),(459,1212474),(462,10330559509787811454981),(464,1513254010118275088),(465,1513262256791060496),(471,262469585527588075253608267780),(475,38388006895679900658155549),(478,963886882651070610),(482,1008876141962338367),(484,115460939060741693392797735),(485,123157315993696),(488,125908645748947),(496,8117526748223207784582),(504,16175194341),(506,9297996777242667491372),(509,132506520682669),(512,106390084249006641368277017),(520,837764099160416317),(521,6789086434992314621976),(523,9076793500193768792262),(525,995415926722871430),(527,105563048902714),(528,4686035998007800373277),(530,123156644995168),(532,12987079838376621506589),(541,1876180),(549,99135754568056224639950865),(551,1080989263283986477),(553,1540278907021344790),(555,1540284404982276166),(560,2576128491667288936085706539925510),(561,31240779555874797202712214339394358102521114836996),(562,37783433282889047305846804),(563,954861537763459221),(564,12913288357932669026334),(565,12913288357932668993566),(566,12913288357382577635358),(567,1144037465621479582),(576,116559575187485),(580,1711436585059000380),(587,9298244510967307911292),(594,108202919607636520111366185),(598,138550814326908),(599,127006881472551),(605,279253415614423047),(614,9372054006909886062790),(615,15302434957),(623,14093884496544365240375),(624,15100993689),(626,8854901073974651068441),(628,65803276476886850673504582458736246790),(629,188030850342919),(631,792357794332039885884364267561),(632,8032626523057476888865985815355398),(633,1139541013557887076),(639,12349317273),(641,837769594772398143),(645,11806479192865823367209),(646,1648378493627318318),(647,1648386740300103726),(649,2576168106353008928520021565685768),(650,1396185707433091094),(652,14020088513049399926813),(658,31435871731112846156939289),(671,9076870049840950460480),(673,1582203757426076486034534661431300),(676,66498742336049359281422377),(688,1139496474142023765),(689,1711436584387567645),(690,17114824828),(708,1720444885033402462),(711,210015244378174),(722,89464347821972611783745544),(729,14499438098204019703812),(730,1825580282690812405835944039596036),(731,14647012050793696116740),(732,14610172612439680614406),(733,14794766178158820032578),(734,15089733908562725355524),(735,15089787958356128956422),(736,1589822351347335190),(737,3514709),(738,14351918195407746891782),(739,3547417),(740,33551602663466231138893870),(741,3350793),(743,1126004372997906579),(744,127243058301481241373081635),(745,14462598659850004201478),(746,124825206662251983023669283),(747,1711437685778513980),(748,129661795582611912733114394),(750,1878068121400131634),(751,1896082519909613618),(752,314474552636884616840235819040),(753,139650326012030),(755,139649319379070),(758,3449113),(760,3121433),(761,3121509),(762,3219739),(765,3350811),(766,3416349),(767,3547421),(768,945860546884928576610397478974),(769,3481929),(770,3481959),(771,3514711),(772,3350823),(775,3449129),(776,4828252910062378182784755912204668266573144070),(779,3416365),(780,3481901),(781,3547437),(782,1711436585125773371),(785,3449143),(788,3547447),(789,3383611),(790,3416379),(794,1582216129874555527191914881294342),(795,3383639),(796,10872832079),(801,3547457),(802,14499618272979467206722),(803,3252549),(807,76775054655265005635027096),(808,3449161),(809,15680200877151237996552),(811,37782732306603249683062825),(812,1582191373794443236556237485244420),(813,14610298737421724516418),(814,11806208975238712369193),(815,10872832072),(816,15053020595190753755202),(821,37782068178780597851987990),(822,3449173),(824,1531274456680013844),(826,4686035998006323953693),(828,1544788004811014176),(830,13245230659421577183240),(832,94568872820780),(836,139648849559678),(841,2892105),(842,3514721),(843,125355198398564),(846,3449189),(847,12987079838376621940768),(848,3383655),(849,124826276812127627341389865),(850,89070912028700),(851,137451705688218),(854,11437445230550361497641),(856,126454710026342),(857,117658617004118),(858,13540261456164526620678),(860,116559105376340),(861,37783433309914493360767026),(862,105563989098560),(863,100066430959670),(864,89070643593240),(865,138549337931900),(866,123156175143008),(867,1531274456545304595),(870,12886114368),(871,14093884498192760496190),(876,6288156110734699188960037119156279),(877,8191327264458147020934),(884,1286297),(886,16980033590),(890,554626153516774707917492453380),(893,38387896215219308503482400),(894,828743703685767229),(898,183),(899,10201563160),(901,15385156583352428888093),(902,170428463505415),(904,819684821747048457),(906,10330613552982870097937),(911,564532698138107373520033136656),(914,1015872),(928,1582191373794258791633498526580740),(931,17046904958),(946,16980279380),(949,14020097521897922068509),(960,15385147560759206051860),(966,1135039608859361380),(971,41875347376095511727238707221363146792),(976,68625776815248361142013335962019881010),(979,38388006873149807691825181),(980,425883413369146834369548369936),(981,11437553339481406758953),(983,1085493418639671340),(990,1253524),(993,2576128492272046993798200480104454),(996,15503917209),(1006,1582191373794258791636246970105860),(1007,837762447812599869),(1008,14430150840),(1009,172881887523589297107181947861687311925254),(1010,139104127590618),(1012,14757962764753532796958),(1013,1144049555551010900),(1015,1711436585058664493),(1016,120960709206164),(1017,151102985252886795056965713345359145844742),(1020,137455463973027),(1023,11806479210458210877469),(1026,1144015470690549788),(1033,13208332683067894841382),(1034,1139545959749345443),(1035,14430150825),(1036,1507475),(1038,3501600854952173199940238378237804597796372498),(1040,12349317267),(1042,68626385290013864731876420325049032745),(1043,3791507817615253956627998588333557120564887568),(1044,135255433724015),(1046,261367101221073773156704601784018908184635),(1050,16107634845),(1052,108202698242202934377373737),(1054,1745049),(1063,75565907425167600715538579),(1067,4685896367176019271718),(1069,63476924880561949431312838982076162103),(1071,7969952812128621723712),(1073,7708083209994724003471993428434985),(1075,21104029989330963879657678694093611049),(1077,1008907482473168924),(1104,2023608),(1105,886458763938104537795170590761),(1106,11437535316287005581337),(1107,1876077),(1108,2150158270771006118228631549427716),(1109,1458197),(1110,16980517093),(1111,3416405),(1112,3481957),(1113,1711436583984922653),(1114,2629929),(1115,3383607),(1117,38388006841624610300231709),(1118,3416445),(1119,3121473),(1120,309521885637894506920878243865),(1121,4543646026898238104785154333982745),(1122,11806353092076257116185),(1123,16175112365),(1124,12987070831177568092189),(1125,11342684184),(1127,14295646365),(1128,89464348038150891455676424),(1129,14020088513048594579485),(1130,11806208975238712238105),(1131,122060220833990),(1132,1445725307562475582),(1133,1126035161471426738),(1134,3449175),(1136,1108012515215204521),(1138,12987079838376689066016),(1139,534975389966743305964895399206687726419972),(1140,2576128492272047016320048250077190),(1141,1507511),(1142,3383679),(1145,2048768509300306193827614299308036),(1146,14295695507),(1148,135254225911961),(1149,16510525593),(1151,37782916774043986845630496),(1152,1013428677710069917),(1153,1855518784765788192),(1154,972894631593811989),(1155,16577274004),(1156,1499284),(1157,2150173131189928875084353894891550),(1158,2150158270771006118235229424582662),(1159,14093884496543291498551),(1160,1507491),(1162,1335444),(1163,777463219196379063835288641562),(1164,38387896273767753061204048),(1165,7859114700806403817619),(1166,1532088),(1167,12953264275),(1168,12349284499),(1170,84628386370172851560062996),(1171,125908645748885),(1172,14130777986340447813677),(1173,14020097521898190503981),(1174,1085468676877262984),(1175,16980418733),(1176,1062952328209211555),(1179,117110337847453),(1181,14093884496543493054526),(1182,9371810715761507786807),(1183,14056563113100126093320),(1185,1769655),(1187,37783433305408145155653652),(1188,1720444882952634419),(1189,94905362591999278646181930),(1190,12101532526851584983057),(1191,9076761955202013356184),(1192,1744450650320982405170890815881220),(1193,11806488200064943972400),(1194,89464311009554755215458312),(1195,1711436585126092860),(1196,15385071003414905503780),(1197,11437445230550093021225),(1198,2629913),(1199,3514649),(1201,13134568226422339739683),(1202,16980418765),(1203,10330505466592283009044),(1204,1144031961552691283),(1205,84628386370159656615223316),(1206,12544240884268099248148),(1207,102762421346442267177754644),(1208,135254360129689),(1210,13134568225872584286281),(1211,2695489),(1212,17047724158),(1215,257511175429753319072771342344),(1216,1581234),(1217,13208332683068834390054),(1218,11437373172956055093273),(1219,1466422),(1220,9076770979996205891679),(1221,1878051627853185044),(1222,1531291499445788692),(1223,11843201542577665228825),(1224,12544348973407935283220),(1227,1728660),(1228,118761551593620),(1229,8456503303),(1230,19647258394216945212899336),(1231,1532052),(1232,215421214167891416914088689689),(1233,12953395348),(1234,14020088513049399885853),(1235,72539460291987127899766800),(1236,15503917240),(1237,2941225),(1238,1384596),(1239,1720444885033271358),(1246,15385147558010427047996),(1247,786496),(1248,15839567941),(1249,1581182),(1250,995415926924337330),(1252,1126004372998037667),(1253,12349407272),(1254,12617996332616766644249),(1255,114860497212360430753120276),(1256,14564253849),(1257,1008892082800304153),(1258,170161456236168507727740851050985552158726),(1259,14093884482798926438459),(1260,10367525083570372157460),(1261,96716463916138436466352160),(1263,982950687764291910316884803588),(1265,2023550),(1266,89070979162136),(1267,11806488200064876650521),(1268,131956697014313),(1270,1531277205727518740),(1271,16912449590),(1272,1212563),(1273,16979918888),(1274,11275305000),(1275,1499157),(1276,1860086709849972795),(1277,210015244730447),(1278,1531276106215890964),(1279,10330604558978157584404),(1280,11806208974139200626713),(1281,186922681524244),(1283,193520556695584),(1284,9224480020230516654214),(1285,153933775577095),(1289,89070979162196),(1291,11806353092076257107997),(1292,10330469437794794242065),(1293,11437553315291882397731),(1294,118479416146543790589607942),(1295,1286291),(1299,10920940892388331905032),(1300,89464348029139843910148101),(1301,1135039612617457708),(1302,980472087565787576298069237766),(1303,51509167028041400470556865141441429508),(1305,186923151433795),(1306,864792294397812800),(1307,193520556802127),(1308,1008895386972848156),(1309,11806208974137992618001),(1310,554629177676250378731163729936),(1311,628911625031406149845175746576),(1312,7084378467458397741101),(1314,17047117950),(1316,11806488200064943906857),(1318,96717644530287597777657881),(1320,13134568228071808999492),(1321,33551602663466231138893873),(1322,1711436583582261277),(1323,1764762774112797123438590556241924),(1324,1876037),(1325,1035916984737120284),(1326,2535603290470620526492733315293209),(1328,1261108503125368840),(1329,1711493760871776316),(1330,1878126947084484668),(1331,71636123392348850305540116),(1332,137455464046739),(1333,3121481),(1334,4685909891718796730393),(1335,15237560105068705497138),(1336,12349530260),(1337,2150185509078721673959301611405318),(1338,837770694149808189),(1339,234973840395912376422046390803157348393671558875545618),(1342,135255433273383),(1345,11806353092076122742801),(1346,240188780772717486579109855257),(1347,973114565064546966433114931204),(1348,14499438109751106387972),(1349,609135416070086959987015729304),(1350,1720444884026376243),(1351,10330361346456203501573),(1352,8117540287063797284998),(1353,10872832064),(1354,11806353092076257116191),(1355,11806353092076122857503),(1356,1135009372893569078),(1357,7969961829220125237271),(1358,2231322579063310946032723608133657),(1359,75566940505900969258008722),(1361,31133308234815862561234985),(1363,37782510945688660698775612),(1364,1876053),(1365,103669189516137335135698985),(1366,11806353092076257017881),(1367,123315045777658493968957506),(1368,18740379517029239962648584),(1371,103374594981762692249215001),(1372,2576170576490284032236265043787782),(1373,990910679707459780),(1376,1582216129874555527191914881269764),(1378,38388006945207401595723808),(1380,972894629849669766),(1381,29319919527919614859804742),(1383,4237314471934450431324449309025285611068719110),(1384,19647332235236435579551752),(1385,314474552489441271389002104857),(1386,1843264),(1387,21103644591356310488466182758950109190),(1388,15101239479),(1390,123709555384477),(1391,118780098020886115820675078),(1392,17114333248),(1393,1032256),(1394,16107159676),(1395,14020097521898190544941),(1396,16980377696),(1397,106115087179830),(1401,1026909785482362908),(1403,1507386),(1405,14093884496543895527471),(1406,12886368320),(1407,1531925),(1409,14295572637),(1410,8117409651884117090444),(1413,13134568225872584187940),(1414,139650325954686),(1415,139649319411838),(1417,1144042962843959422),(1418,3800421132487614603289),(1419,16175161573),(1420,135803981602973),(1422,1144003376062832766),(1423,1400686560898859058),(1424,628940037776863938931837796478),(1426,9371972910221762240575),(1428,14295720093),(1429,986392784549593245),(1430,10330613552982870114321),(1432,1080990369708310633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16dc44d81750f19 0x13bc0a884e90f72 0x2194419872b029e 0x5f441488968267) (w 0x23b4031895b0b16 0x14ec099863b116e 0x39414982310abe 0x2b7c0b185dc8267)) (q (w 0x84c10d85d301b6 0x162a06dc2310abe 0x23b4039822b098a 0xf0c06d8aad0c76) (w 0x43404e80a50266 0x3942af82310526 0x21c097888101fa 0x1cac41988650fae))) (q (q (w 0x9dc01b8019003a 0x36e065814f00ee 0x1dc06d82770dd9 0x4be4c585ea81fb) (w 0x32404180e905f6 0x1eda041c14f0976 0x15840b4827905c2 0x26407e80830b3e)) (q (w 0x6400e823d04a6 0x32606d80cb006e 0x161c175865d034d 0x18c0d280e881fb) (w 0x18ec31f88b70bda 0x56408480ad01fa 0x1bb404184230a92 0x161c05383bf0132)))) (q (q (q (w 0xdc00c801d05d6 0x36c0a782770506 0x32c03b80c901ca 0x540c184788107) (w 0x2f44af810d073a 0x2ac40438627071a 0x86c0f6806310ae 0x2ab432e81ab0346)) (q (w 0x39400e86ed0976 0xa0c13b80db0192 0x32c0a78077006e 0x1fcc2fc881c802b) (w 0x29bc03940038006 0x27e400184790786 0x2f40bf81a501d2 0x27ec2c5839d0d3e))) (q (q (w 0x1454164806312b6 0x18ac47685ed0d2a 0x18ec31f8641116e 0x1bb425d8293002a) (w 0xcc0418253045e 0x36c06480e50abe 0x1dc13b8037003a 0x27d2001c0cb029e)) (q (w 0x1dc14180030032 0x99200ac3c50007 0x6631085eb0446 0x13c29783bb109d) (w 0x3ec03f8b05012e 0x40c15987b0803b 0x54000888b1186 0xc11e80a70e9a))))) (q (q (q (q (w 0xce2c382eb077e 0x7ac31e8a651109 0x85428582ad006f 0x444585530066) (w 0x161c0018015077e 0x10340e3403385d6 0x162c51d8089098e 0xb2c4a58291135e)) (q (w 0x23b432185150592 0x1b2c36b88b70c56 0x1ce11882a30aa6 0x243426988c71109) (w 0x28045248a3b1112 0xa8c411871b10aa 0x18ac08e851480ef 0x10ac03b863b116e))) (q (q (w 0x1de2eb857d0872 0x1c143e7823100e6 0x208c38d885502be 0x5446181030aa6) (w 0x39415180a70e9a 0xefc000888b0066 0xc3d8858705d6 0x1cc45b8a1a80ff)) (q (w 0x8c403b80738d96 0x28e448487cf00ef 0x1c6c42a87b100fe 0x230c08185531046) (w 0xa8c053874d002a 0x4445803301ca 0xc2c382eb077e 0x13bc10a803680ff)))) (q (q (q (w 0xcc07282a300fe 0x54000888b0aa6 0x161c17583bf0006 0x39415180768003) (w 0x208c38d88550052 0x154c3d887050f9e 0x1d3400a88c30206 0xbac2c380a70006)) (q (w 0x1d344618a1f0d8a 0x161c1758015014e 0x2ba444540158006 0x5600180150067) (w 0x85415688a70449 0x18c53e858a806f 0x18ec03bc8b711da 0xdc019407f8cba))) (q (q (w 0x5e444287050f9e 0x60018001002a 0x21aa00ac14b0ba5 0x29c14181710902) (w 0xefc00180010f26 0x1f3a000c58705d6 0x5f40314003819e 0xde233824c8067)) (q (w 0x20e20783ab01ed 0x15fa043c5a10001 0xe9c0cd40978856 0x32e21c86448193) (w 0x118206dc2af11a5 0x1a744ba40fb89b2 0x3f657384db0da2 0x9ba081ca59079d)))))) (q (q (q (q (q (w 0x436598888f08f6 0x38a08ec1411175 0x46c0a941338be2 0x18ec53a8a4905e6) (w 0x18c32b88b7087a 0x11c448e80e510ae 0xb0c43087270002 0x45c53b411b830e)) (q (w 0x18ec53a855302ba 0x10e4215862d0472 0x8c40398621116e 0x247407280630cae) (w 0x154c447810d08f6 0x61c41788610e4e 0xb0c44a811b023a 0xa3c173815c821b))) (q (q (w 0x18ec2858a750aa6 0x10e4215862d117a 0x195c1188621116e 0x121448e80e500c6) (w 0x1f541618187021a 0x23ac430882f112a 0x267a086c89b0f32 0x2a08bc12d14b6)) (q (w 0x242a08dc84f0ae6 0x30428384390856 0x1a42c5857f018a 0x22dc47686a3117a) (w 0x5462a9863b0c7a 0x22dc03480d908c9 0x10ac1d4857f0d96 0x1a8c16c806881b3)))) (q (q (q (w 0x12dc1924153916e 0x1a445184a9018a 0x1b9437086290c0a 0x243425f84c10b16) (w 0x1b2c0ae857f0872 0x192c34580d902a6 0xbcc51d813d0b7e 0x423881511492)) (q (w 0x3660c382c30aa6 0x3940968129133d 0x36415682a30f6e 0x1f54161811d0eee) (w 0x1c9c14282770ea6 0x43444a882f10c2 0x1ee03d899e81b3 0x6d206cc0d90f31))) (q (q (w 0x36444d410d807a 0x420487c881b3 0xa4579899e825b 0x6320a8c7730f66) (w 0x17220a9c28f02ca 0xa442c589af081a 0x22dc31588ed0592 0x1d4a0acc2310aa6)) (q (w 0x1314247412d825a 0x1adc18b817b0a1a 0x16fc2e988e70b16 0x84c45b88ed0d3a) (w 0x1b2c368813d0296 0x154c2be8ac5044a 0x28044d3415b8586 0x18ec2158a491476))))) (q (q (q (q (w 0x39403981590afe 0x136426987b7018e 0x154c447815b089e 0x1ddc41788610e4e) (w 0x3920adc2c3023a 0x8543db8073018e 0x1c9c2a9857d044a 0x229c3bb82c310c2)) (q (w 0x1f54161811d02b6 0x1dda039c49d0e0a 0xabc3db80e5018e 0x4b403982ad0546) (w 0x1ce44d80d90f32 0x2063c13d1459 0x1ce03980d98b52 0x36a096c8c70e6d))) (q (q (w 0x4ce0a080a30266 0x45e3ba81170f69 0x1e7a0adc67d1071 0x287c359415d918e) (w 0x5a62de8aae82cb 0x60e26c84d314a5 0x18a436f83c904c9 0x26ba0c6c67f11ba)) (q (w 0x1954372833f07ce 0x1ce04380728337 0x1f12043c7050fa1 0x55c17841a58e0a) (w 0x190c0a2813b15f6 0x1b2c36b87a711da 0x13fc3bb8a55087a 0x26a4423889501fa)))) (q (q (q (w 0x223c3a98a750812 0xaf444d872710c2 0x410280e50abe 0x3f603982830342) (w 0x26b209dc20500e5 0x1ddc094c1710252 0x4ec07282bd023a 0x1ce03980fd1136)) (q (w 0x1ca00ac13d0029 0x814072407381b2 0x42d0807281b3 0xa0c04040019552) (w 0x2060a887ec80e7 0x3f621c84d90af5 0x4764ff89fd104d 0xbda067c0cf0fa9))) (q (q (w 0x8fc467413b828a 0x5462768496828b 0xba0abc5390325 0x12d4252402f848a) (w 0x69e0148b208327 0x18d20dbc30111e5 0xb3442b406f80de 0x71e2138aa6837b)) (q (w 0x18420eac38f0fe5 0x151c01741db8972 0x86010806e805f 0xf3a037c3a90bb1) (w 0x54c03141e9862a 0xef20a9c2310abe 0x2a344c24095812a 0x1ada0f6c8b711da))))))) (q (q (q (q (q (q (w 0x131c0a9850d0c12 0x18c4a5858b03fa 0x8c445b862b11da 0x7d628b89c082a7) (w 0x960138025094d 0x117423a82670d19 0x10dc3f0874b0646 0x12dc2d4874d0292)) (q (w 0x29c2013c7530e86 0x1d240138733016e 0x138405340278002 0x9c0fcc58705d6) (w 0x12342f9857e804f 0x26a2111c4b508f6 0x161c17585af080a 0x24dc39942258af2))) (q (q (w 0x1d2c22e85530376 0x8942d4874d0fc2 0x8ec00087490ea2 0x27c2708027804e) (w 0x9e01381a105d6 0x93c112c0b10d81 0x8ae0138706844f 0x8ac29e88fb10e9)) (q (w 0x27a013c001004e 0x68417580270b42 0x253c11340278456 0x250c29e823b07fe) (w 0x9c00087490e6a 0x16a43a9402783f2 0x1d0c22e8aa283f3 0x89e16183ff0e96)))) (q (q (q (w 0x10dc1ee80b70e65 0x14ec3a588670846 0xb0c113854f0a56 0x104c0fc874d0e72) (w 0x1d4c463874e844f 0x2a5c5418737159e 0x190c45e850b1492 0x1d2c36786e50dba)) (q (w 0x89c3a889a907fe 0x1b9c20981f90e9a 0x1ce416187450e7e 0xe4c39d42278e0e) (w 0x1d2c4658733123a 0x1cd420283ff0e9a 0x2c64399422b844e 0x1b3c37286430ffe))) (q (q (w 0x1f842a7874d0e96 0x1ce416187530b52 0x1c1c11582270e6a 0x9e01380010e92) (w 0xbac05385a910e5 0x89e00080270b0e 0x89c20387291591 0x8540f5422b804e)) (q (w 0x27c2d4822a83d7 0x27e0d0802705d6 0x153a115c6f11591 0x2d4203822b120e) (w 0x9e0138227013e 0x1cea04fc28503f1 0x2b3a0fcc2a3133e 0x22f45418a971492))))) (q (q (q (q (w 0x89e37286dd0c86 0x14543a8826b0e75 0xd8436588b7104a 0x112422180bb0afe) (w 0x14ec3f883f70846 0x1d2c22a83ff0762 0x1b9c11386cf135e 0x1cdc2a987450e7e)) (q (w 0xb0c33a873303d6 0x1124221811a83d7 0x7e40f5401d803a 0x19d439980b70ea6) (w 0x46e3a687390586 0x22f40f5c8a70b05 0x10dc3ff822b8c7a 0xb0c05b8733055e))) (q (q (w 0x8be13b82850e72 0x1b3c09284b70e85 0x18ec31f88ed0c1e 0x1d1439f86e70a16) (w 0x1d343a8812d0586 0x108c16f87a0824b 0xffc1d887f10056 0x23b445e86cf0e96)) (q (w 0x1cdc285863b0c7a 0x1d4c0928539118e 0x46c3a7822f03f2 0xa0c39a809f0e9a) (w 0x9dc14287390586 0xa143a482850e0e 0x11ec58f895a813f 0x404f80268237)))) (q (q (q (w 0x112c4bb8a82804f 0x82c0e3850715ae 0x10d409f409f8646 0xc8c105809f0a0e) (w 0xf6a04fc2c5096e 0x14bc2b9857501aa 0x4b610d813a824b 0x133c18f837f03dd)) (q (w 0x4fe00088728277 0x7be4cf80291425 0x22dc0f684af04c9 0x16a409f41ed818a) (w 0xab426d8a5c83f3 0xd0c1198a72845f 0x116430088e90236 0x14ec05d80bd0a0e))) (q (q (w 0x2ac40c989af15f6 0x195435486e510da 0x76c58a81870656 0x206c4268713093a) (w 0x20fc25c8553007a 0x46e161814f0002 0x64e16180c50a25 0x954126823f1425)) (q (w 0x162c22c81828473 0x89c5698ac512fe 0x60e161814f0aa6 0x1f9a113c313067d) (w 0x60c0f7c2a303de 0x12e440d884d0e26 0x1eb416186750eda 0xf443a8553045e)))))) (q (q (q (q (q (w 0x11640b4424590de 0x2b445698ac5017a 0x7bc05ec2c3029e 0x46c122817b02ea) (w 0x1f2c16186750eda 0x154c11787ad0e0a 0x21c43c7886f007a 0x213440d883f10ea)) (q (w 0x9c0fc80010e26 0x5a615685e08237 0xb0c33a82390ed9 0x21d443787050f96) (w 0x46c14181f90002 0x39c0c089de8237 0x190c2e3898309e2 0xc4c36586d70d42))) (q (q (w 0xf42a982230bae 0x2b5c4d741ef8282 0x23b4251850708c2 0x60452b41f98d42) (w 0x182c54780e70366 0x10b421f81f90bd2 0x25fc109821b03de 0xf425a847b0282)) (q (w 0x136456b41818646 0x24da0d9c4891166 0x2b4a0f7c23b04ee 0x27e04f81f988ba) (w 0x1d9a111c1ef0ee1 0x276c4c1422f926e 0x1b2c36b86a10c86 0x16dc05f83ec848b)))) (q (q (q (w 0x136432d83af1556 0x15f424488b3090e 0x5d40bd8141048a 0x6cc2be42458646) (w 0x39c10d85eb117a 0x5042a98ad1133a 0x255445a82f28367 0x6043e6426b8586)) (q (w 0x9ac3e387c10dee 0x16da0c0c141007a 0x22dc32d825f046a 0x1364269863b1166) (w 0x61c56282f30dae 0x1f3438b82c303b6 0x6040ba817b0282 0x2c5437b824483b7))) (q (q (w 0x6060c0855303b6 0xe344288a9d0f8d 0x56c3e041db871e 0xf425a82fd05f6) (w 0x1f3c2028adc82b7 0x2c5437b875d013e 0x1dbc0a28164813f 0x76c0ad8181013e)) (q (w 0x27e01384b508f6 0x56e1ff853b1515 0x28ec52480fb135d 0x18ec36f857d0912) (w 0x188445b8623117a 0x210416180c500d2 0x27c40887090f8a 0x1274195870502b6))))) (q (q (q (q (w 0x9c2a9811b01ae 0x3ee1ff8942813f 0x2b420b2ca9b0365 0x21fc1618181818a) (w 0x60c43c42458faa 0x9ae3e688510e2e 0x1f3c06288550365 0x9ac0d9c4210e36)) (q (w 0x207c210882284df 0x1c5c05e887884f3 0x6cc149c7cd10a2 0x9e4137817b02ea) (w 0xf40a082450b52 0x4e408a41b38972 0xf8c267811484df 0x91405b84450272))) (q (q (w 0x10142d4803d0eee 0x60c3e941158366 0x1c8c42e882b110e 0x9e60a281988307) (w 0xfaa14fc1a10eba 0x136451e8461075a 0x52c524857d0912 0x1c6c31d86cb027a)) (q (w 0x64c0f68ad1031a 0x9ac14f82c3018a 0xf425c81830aa6 0x1f040c988228307) (w 0x2f43e9418d903e 0x2f6391885d110e 0x2dc4cf850315a5 0x7b63e7875d08ba)))) (q (q (q (w 0x7b40c982790ee1 0x5ec0ba8293017a 0x6cc08a818d0306 0xf40d085530652) (w 0x198451485bc817b 0x8cc11a88b314a6 0x1e8445e860f0b16 0x18ec31e863f11da)) (q (w 0xbcc26c84d3022b 0x218439382c3158a 0x154c0a087d5105e 0x63648087768307) (w 0xec401585a90306 0x6ea0c1c3ff0a76 0x1f0437b87cf02ca 0x59601e85530f8e))) (q (q (w 0x1c6c41188550229 0x19d417984d909a6 0x5040b282c3158a 0x9b208ac4b90aa6) (w 0x6ce3ae8165816e 0x2b420ddc1650ee1 0x7b60a78ad31536 0x4540d982c30376)) (q (w 0xec429d802b0306 0x12e438280bd07fe 0x27c013811b007a 0x4562d48846817b) (w 0x4544218421045d 0x3ec13b823b1082 0x5641cb41838236 0x18ec26c84d3016e)))))))) (q (q (q (q (q (q (q (w 0x19d44628ac50ece 0x211c2d48843029e 0x20440c187c50586 0x46c013809f017a) (w 0x2f6058800e813f 0x566444842110fd 0x118a0c1c1ef0eb1 0xe40d9c63b0c6e)) (q (w 0x134c0c4818b006a 0x149456882f309b2 0x31419182c3158a 0x1bbc3c287910efe) (w 0x6ee23d84b303b6 0x134c0c4818b0365 0x2b1429282f309b2 0xe406283230586))) (q (q (w 0x1f544178727006a 0x12cc0ed824510fe 0x1e620d9c5a908f6 0x14cc49b41db8b52) (w 0xa0c2d4818d0eee 0x6cc0a0840503b6 0x53c0dd4115822a 0xb0c33a41b38f26)) (q (w 0x24b20ddc7cd10f2 0x31456887b10062 0x10843e782c302d2 0xa0c0a081590376) (w 0x566581876e8063 0x1d720b4c4250ee1 0x19e161850300ce 0x19c0ac81f902d1)))) (q (q (q (w 0xc601380310506 0x1e22033c0270366 0x9c08a80670062 0x16a44d4889480cf) (w 0x4560ed84050506 0x1e443bf845d0441 0x45401881598f26 0x27c08d802700ce)) (q (w 0xa0c4d440318e0a 0xffc2d4879900cf 0x45606b815b0656 0x115445b80cd119d) (w 0x19d4569863b0eb2 0x1dfc0a782c305e6 0x4544d482830f26 0xc41ff815b0656))) (q (q (w 0x9c06b809f0e0a 0x2bc18140318236 0x23d4352409f87b6 0x11dc3498340819b) (w 0x115c2138678822b 0x8f4467876e82d3 0x8f446787668367 0x7e656e87768377)) (q (w 0x88615784050b52 0x1d9c3b8803d0325 0x6cc117cb290eba 0x88615785530442) (w 0xffc122c5a90319 0x96c0da426b8762 0x1e842f6860f01ce 0xb0c556863b0c7e))))) (q (q (q (q (w 0x180c11388e684b7 0x39c2f485ef116e 0x174c22a86db0176 0xb0c2a9821d0df6) (w 0x12e412d821b0426 0x73c09d4227807a 0x89c2118abb1522 0xf425c825b041e)) (q (w 0x1bac3b1875b0ed2 0x1d743b389d30ee2 0xffc29d83b10056 0x233c06b815b0642) (w 0x1c14110823d04d6 0xabc156811b004e 0x4ee01882a301ca 0x8f4126828300f5))) (q (q (w 0x89e15782ad0443 0xc415180e50276 0x1f4459281808063 0x2b4209dc14115b2) (w 0x1f4459280c504de 0x11141f184cf15b2 0x101409d8773016e 0x9c01e887b0b0e)) (q (w 0x64c043413b908a 0x21ec2a9813b110a 0x21e4228027007a 0xa8c15682af0101) (w 0x16a44474081810e 0x108449b8772810f 0x21c44282830476 0x21ec08d80810f2a)))) (q (q (q (w 0x4ec5928ad28277 0x21c442845d0b0e 0x1f7a09dc87b004e 0x2043ca813b044e) (w 0x5943b940818236 0x21c44281ed055e 0x161c01e80fb164a 0xffc4228721004e)) (q (w 0x21e08d80810762 0x20404388170f29 0x1b0a018c11b0062 0x7fc452408191ea) (w 0x24444580878326 0x1c143eb82c3018a 0x21240138881007a 0x5c4040413b8062))) (q (q (w 0x46c09d879b0506 0x22dc42d40818062 0x241419f413b91da 0xf42f68651124a) (w 0x12fc0d1895882cb 0x2ec2c58ab10032 0x23a436d8ab908fa 0x11d423c84550736)) (q (w 0x12e401e82c3043a 0x6610d8213029e 0x133c18f84f703e5 0x1ee400c84231576) (w 0x1b7c556820f042a 0x226c0b2863f0d22 0x224425c80911116 0x1cac41988650e5a)))))) (q (q (q (q (q (w 0xb0c1ff83b11092 0x3ec0ad83210fae 0x35c08d80810062 0x19c3cd4019804e) (w 0x3ec0ad832b0032 0x35c018808107fe 0x18200cc11b004e 0x27ec42a86e3029e)) (q (w 0x27c1ee40318aa6 0x19e21d801880c3 0x19a040c45511ad 0x504481409f95b2) (w 0xec429d818d104a 0x61c161852510fe 0x211c44a87d5096e 0x14d208dc799080a))) (q (q (w 0x12641e983d9024a 0x101429c823d133e 0x6c208dc11b024b 0x210440f865b096e) (w 0xb7c06283790816 0x1a42838191046a 0x183c31e88bd12b6 0x163c45b870d0c7e)) (q (w 0x8544a9863b11da 0x16a408d40698586 0x6cc1d882448237 0x45c03d8405162a) (w 0xabc07981bb024a 0x9c04f811b055a 0x21fa08bc0670032 0x61c58a81bd0102)))) (q (q (q (w 0x225419587d5108e 0x279c0fc40818b52 0x16a43ea80770c76 0x10142a980810a72) (w 0x39404f81db057a 0x2060338027022e 0x101414188a10a9d 0x2982040c0670102)) (q (w 0x2364179409f807a 0x45e2a98141055e 0x82c1cd839f0fc5 0xc8c25b8169022a) (w 0x15d406a411588ba 0x126408dc4c90a6a 0x14e4255849507a2 0xf40a781150fa6))) (q (q (w 0x1bdc3e687cf047a 0xb143bf87c50f82 0xc419482c3058e 0x2c54443412587fe) (w 0x56e42188790f9e 0x1a8445180690f5d 0x2314569863b116e 0x1a6420887d096e)) (q (w 0x21fc03482af0365 0x56c09280698f9a 0x8ba0b4c3ff0e0a 0x5a422e8ad3055e) (w 0x4941ff855302b6 0x92408d41698e0a 0x66424a849907a2 0x1e5a08dc5390956))))) (q (q (q (q (w 0x46c06b812502d2 0x46e1ff83290e0a 0x2b443218a590335 0xa8c15e814111aa) (w 0x221c25b8223007a 0x2492092c84310f2 0x11742f6884113ee 0x4944628ad30c7e)) (q (w 0x2102092c2a3057a 0x23b42f689d7013e 0x53c462863b0c7e 0x141408b82bd0446) (w 0xaf419481250956 0x60a08bc53d0546 0x45c3c98791076e 0x1ab443e4117857a))) (q (q (w 0x18ec22e88b70f9a 0xaf40ad88c515a6 0xf5c12941258546 0x12c40cc849902de) (w 0x45c0ac81250a72 0xca408d80e50546 0x19c00c802707fe 0x15d446d41178102)) (q (w 0x145c288849301aa 0x90c29e84ab0b5e 0xf40a781148237 0x1bdc3e687cf0fa6) (w 0xb143bf87c50f82 0xc601882c3058e 0xc43cb806902b5 0x5743ea406981ae)))) (q (q (q (w 0xab43148607156e 0x24ec56986e50dc6 0x56c2a9806908ba 0xc606b80310f2e) (w 0x14e425583f10b5d 0xbac194803100d3 0x43a018c9430b0e 0x8f429a85730aea)) (q (w 0xc601883b10a76 0x34420a841d048d 0x14f41d8802b11ae 0x564034812481a3) (w 0xa8c2c382eb0652 0x1e4c03f87b080d3 0x7b203fc2bd0f9e 0x1dc3bf87c5007a))) (q (q (w 0x231c03f88c50c76 0x193c015832b0b5e 0x250c03483b10a76 0xc407282bd0546) (w 0x35c2c382eb022e 0x19c2a98019004e 0x249c48440318102 0x249c1284069833e)) (q (w 0x20841e58250821f 0x18ec4f38771016e 0x8c44c288b70506 0x45615e88790f9e) (w 0x22dc3e6803300e5 0x2314569863b08ba 0x205c15e80d7022a 0x81407287df00d2))))))) (q (q (q (q (q (q (w 0x9c03380810062 0xce04880318032 0x9dc13385e914c1 0xc8c25b8b150fae) (w 0x1174424803d029e 0xbac08d40679102 0xb0c0628ab08103 0x12c40be80810fae)) (q (w 0x53c03388970a72 0x22041948849007a 0x161c00088751116 0x39453689ee80cf) (w 0x222c00c888100ce 0x19e01380310066 0x15cc2ba81510255 0xec444d823d0a6a))) (q (q (w 0x20629d800110ea 0x18ec2778a2b1135 0x21d41ff83b10276 0xaf438287d70002) (w 0x1e6c033808101ca 0x19e018872d0032 0x206000806910e9 0x7fc039817d04c9)) (q (w 0x2043eb82c3018a 0x20644580d71102 0x204000881710e9 0x64018803300ce) (w 0x29ac2be4019804e 0xc618684d9067e 0xce21583a908c9 0x19e26e84d70cc1)))) (q (q (q (w 0xc7400c40818b06 0x45600087648123 0x21fc01e80c5010d 0x1c1437688890f32) (w 0x21e2cf88470b42 0x1dbc3ae8b150ee9 0x640438026822f 0x7bc3ea40878122)) (q (w 0x22241c98a6d0eee 0x168400c411b90fe 0x94c40a8390824b 0xec4015823d0ad6) (w 0xb72095c3ff0a76 0x56629d813f0762 0x18fc05d822902c9 0x1ddc1508a1715a2))) (q (q (w 0xec429d803d1112 0x56e1ff82db13a6 0x18ec07d813b0f89 0x56c4218767142e) (w 0xffc1d882db0056 0x3944f4853b027e 0x24400c812502b2 0x642cf8027010e)) (q (w 0xac4f980188057 0x64456813e8057 0xcb406840fb8056 0x1f52068c3ff04ee) (w 0x1044462863b00ee 0x193c195892f00fe 0x4ac072855f01a2 0x35c2c382db0b42))))) (q (q (q (q (w 0xffc2cf80270122 0x14ec015801901f6 0x45400c402b810e 0x5c405e836680ef) (w 0x46c072407f8506 0xac03b85a100fe 0x642cf80270032 0x1dc01582830fc2)) (q (w 0x261407a8ab68033 0x252448b402783fe 0xae2af80ed08be 0x9a03bc455070d) (w 0x1962013c0c508ba 0x97c130818b0312 0x2444490800e80ff 0xfd415682e4810f))) (q (q (w 0x8dc0e1894a8123 0x3b604c827281a3 0x3d64fd855310c9 0x1eda04bc557012d) (w 0x3ee3dd87b10b3a 0x28cc2aa83750b75 0x22bc2bf8583137a 0x20ba08ac8bd012e)) (q (w 0x1bd408dc8370b3a 0x1bda092c2331512 0x3ca095c2d71212 0x175445440f39212) (w 0x28ea09fc09705be 0x7220acca1912ba 0x6b4020896309a6 0xd241d040418356)))) (q (q (q (w 0x100423c80c508da 0x17ac34780e312ce 0x56400c84310f02 0x15545318af282b7) (w 0x5aa0aec15f0912 0x15fc28e898d0b86 0x5740e4890d0872 0x259c0d588110cb2)) (q (w 0x17430980e9073a 0x12545794165812e 0x15542be84d11262 0x10e44e741698912) (w 0x5a60b4816b921a 0x5942f588af1406 0xa2c12e825901f6 0x83c04b820500f6))) (q (q (w 0x280c0b480fa82cb 0x59407185eb115e 0x5aa0b2c097041e 0x38c1ce865902ba) (w 0x18fc45785ed1406 0x25c0b282f70c7a 0x1714331815b133e 0x1ec0ac829b0d0e)) (q (w 0x57657f8019040a 0xa5c46385711139 0x59611e85d1037e 0x120c01983731219) (w 0x2bcc0b2851d0a46 0x196407d815f0082 0x280c12e82590356 0xbdc07180e9073a)))))) (q (q (q (q (q (w 0x190c2e3866d0d3a 0x57436586d70da2 0x184c331815b133e 0xa6c02e85c50d0e) (w 0x81403d81590516 0xce57f8019056a 0xcc39785970e4d 0x2b400f40338032)) (q (w 0xb5c37986eb0052 0xa2c0ac80330256 0x64102807b15fe 0x155c215806e8067) (w 0x1e0434783268083 0x3ec382807880df 0xb04093806f0032 0x692019caff0066))) (q (q (w 0x1ec079809912ce 0xbdc31f85ed040a 0xce01981f7057e 0x1e6099851f0cd5) (w 0x1d4008837b0095 0x171c2ff80e9020e 0x36c2c1898d0ce6 0x1e4011843d0146)) (q (w 0x441bb804a80f7 0x3a408383cf00ea 0x1b442e385ff0cda 0x10f4051807b0dae) (w 0x36a008c0790046 0x18f445788bd131a 0x28c008804b85ee 0x15443534011887a)))) (q (q (q (w 0x22f408280db01d6 0xca03ac43d0bfa 0x28c03a40118022 0x440fb82f680eb) (w 0xad401980750c7a 0xce08d88228023 0xe067859d0005 0xc3c9859d0f31)) (q (w 0x28fc2cb89a68007 0x1ee10c87ef00eb 0x2b7c09284830bbd 0x28e2067c0a50786) (w 0x1e7206dc2530b32 0x19640af80db00e6 0x3a401081e70026 0x4e0df80d701c6))) (q (q (w 0x12f42aa816d019e 0xcc14b866100ce 0x10c40eb823d056a 0x16fc2e984390856) (w 0x22342d4889c8043 0x22a067c57100e7 0x266c010829901d6 0x10c4067823d056a)) (q (w 0x1b442e3861b0043 0x10e403d86cb0dae 0x7dc10c80190856 0x38e1608011042a) (w 0x12f40b688ab0025 0x186c2e381d70cc2 0x57c06d40138b7e 0x266c2e980330b66))))) (q (q (q (q (w 0x33c14c80eb0116 0x3a6365823d056a 0x3a4079c0a503d1 0x1b4433686d70026) (w 0x33c14b80331336 0x4e039823d056a 0x4a074c16704c5 0x3ac235804100ce)) (q (w 0xcc2df82990d16 0x8f415a80cf1336 0x165c43f40138daa 0x227208dc5930a82) (w 0x46e268811b0a36 0xcc2df80970101 0x79a040c99b0026 0x82408d86bb02c6))) (q (q (w 0x2b7c5608a8902be 0x27b42ab83a9014a 0xe64345846d0692 0x11e42df85d308aa) (w 0x1a545058a33064e 0x1b542e3861b0cda 0x75c15a86d70da2 0x13742c1411b837e)) (q (w 0xa5a03dc09700f6 0x4c11e82b50236 0x496141879c8237 0x26408d8571049e) (w 0x16fc345846d13da 0x8f40098a0b064e 0x1b4433686d70b8e 0x150a009c6d50d2a)))) (q (q (q (w 0xfb41e380e7014a 0x4c1d380c50ce2 0x1b4431b85c70cda 0x38c03d86cb0dae) (w 0x86410780190582 0x4e008821503ee 0x1ca06dc23d01b5 0x1ca001c4310006)) (q (w 0x44c19340e386be 0x1b542e386951416 0x63c09f41138dae 0xce419884a303b2) (w 0x1824357803f0a1e 0x28cc03386450b96 0x171c45789bd01ce 0x1a3c04e80a50d42))) (q (q (w 0x1004037868d0d32 0x77402b8123024e 0x160c03d851d09ba 0x44c04b87ef0afe) (w 0xa2c00c800301c6 0x4410a81f70432 0x1c143ec40038026 0x1dc201fc35f0027)) (q (w 0x1b403580f90b32 0x1c14c85ed0042 0xa5c03980db03a6 0x8611e82b5019e) (w 0x10c1e6801b03c1 0x137428f88a9014a 0x8447f857f0102 0x6fc04580db02be))))))))) (q (q (q (q (q (q (q (q (w 0xcc14c829701d6 0xad4067899b00e6 0x185c31f863b047a 0x22f43f78097115e) (w 0x4400182f70c7a 0x6e16082bf0032 0x10c419381150fd1 0x1a5400c82c10036)) (q (w 0x18f445e80970c82 0x1fa200dc00305ee 0x10c41938115024e 0x1a5400c801b007e) (w 0x18f445e80970c82 0x45200dc00305ee 0x1a1c17e86450872 0x31423484530d0a))) (q (q (w 0x6401f82c1139a 0x1e02010c8bd012e 0x8f400d80211156 0x22f43f7863b0c6e) (w 0x4400182f70c7a 0x243445581588037 0x8f400c80330043 0x25c21c82c1057e)) (q (w 0x22f44cd801b0fde 0x4400182f70c7a 0x137401040438032 0xafc160804311fe) (w 0x266c00d87ef012e 0xbdc31e88bd0066 0x8f400c80110006 0x23fa010c019007e)))) (q (q (q (w 0x289a021c43909ba 0x191c18c803d066a 0x136c03385bd0cb6 0x11e43638a33137a) (w 0xe7401084310402 0x17b4457801b1416 0x190434a863f0c1e 0x18f445e87ef012e)) (q (w 0x44001804305ee 0x1a1417e86448007 0x2734062846908a6 0x80a00dc0190582) (w 0x77c2e985f50106 0x17fc0828107023e 0x7dc21e80a30dae 0x1ec09180788043))) (q (q (w 0xa2c00c899b0042 0x7dc10c8003087a 0x10f4051804b0022 0x8403d40438006) (w 0x8c17b821903ee 0x1bc03c863d024e 0xa2c00c80430f02 0xc21e80a30022)) (q (w 0x20dc2cb882e8007 0x79400b81e28023 0x1b5c045861b0b6e 0x32c2c140218d96) (w 0x10e01080970fde 0x19c04b80410da9 0x6fc0af80430083 0xa6414b80db01d6))))) (q (q (q (q (w 0x8f4067801100e6 0xa6c343846b1336 0x1dea025c99b0b7e 0x15e2b8879d161e) (w 0x266c063804b0029 0x5040a7814b027a 0x2a240b0404b8032 0x31c00a80170042)) (q (w 0x186c27581e503c6 0x1b2c36b88b70c6e 0x160c21c80748043 0x4f401080970fde) (w 0x8600c80110296 0x2b7c54480e90d75 0x542ab842b014a 0x2734275801b023a))) (q (q (w 0x22dc31b85c70cda 0x52c36586d70da2 0xe9c1f282bf029e 0x16a451e4015818a) (w 0x135c00a8097134e 0x3ac0df802109ba 0x8f40088299052e 0x15c0a7814b027a)) (q (w 0x3141f280190282 0xc17782bf0096 0xd4c00a4011856a 0xbf434384690692) (w 0x273427584530536 0x4f400c86cb0c6e 0xf9415f814f0296 0x5c0244015818a)))) (q (q (q (w 0xfa00bc1e503c6 0xc0a780190022 0x175436989568023 0x5fc0f186150c32) (w 0x104021823302e6 0xa6414b80eb037e 0x33c4cd823d0066 0x16fc2e9868708d6)) (q (w 0x6e4cd829b0b72 0x98c00b817f0395 0x15f42c185210872 0xcf440840178fde) (w 0x209c17e82fb01be 0x5c26e80670746 0x18a430d88af0c06 0x19fc33b867b0b8e))) (q (q (w 0x17343318469139a 0x17142df86870c26 0x25c062829b00ba 0x173c54f40178fde) (w 0x1cbc4f185711656 0xf9400a80170dd6 0x641df82bf0036 0x50411e828b056a)) (q (w 0xbbc0a7814b027a 0x6401f80110006 0x2822008c003029e 0x16643b8871d0b9e) (w 0x564e4823d0a82 0x543b785cf0d65 0x1a2200ac0fb1392 0x1eec3bd89c90b9e)))))) (q (q (q (q (q (w 0x23c3444015802a 0x111c02781a70222 0x1eec3bd8b130052 0x15c42b98575111a) (w 0x6e4f18534802f 0xa6400a83e5012a 0x6409c814f002e 0xad400181410022)) (q (w 0x2432001c3bf047a 0x52008c81f0e2e 0x5615682af0032 0xf9404a80190035) (w 0x8f415a83bf0532 0x5615a8003002a 0x1a9200dc10904a5 0x86156875b1392))) (q (q (w 0x5540e6801b0529 0x1cc444687bb0ef6 0x6400a8571002e 0xab4157823d056a) (w 0x74c34040158006 0x8f42e78297055a 0x171c1ce85b2802f 0x264433486730116)) (q (w 0x8f41108535074a 0x278c3d286f315be 0x57c035806d0ba6 0x5c34086f3000e) (w 0xbb400c82bf0582 0x3ac00a82ad055e 0xc14c80f90b9e 0x1e7a00bc23d056a)))) (q (q (q (w 0xc15680170e0a 0xc240978924802f 0x42c11683fb0cbe 0x6e04c82eb09fa) (w 0x14c32f89d91249 0x17c1b480990036 0x10c411e89e31412 0x267c00c8221040a)) (q (w 0x2cac00a82ad055e 0x7340e889c90b9e 0xc14c8297002e 0x8200ac23d056a) (w 0xa6406982b5055e 0xc00a823d056a 0xa450f8688802b 0x15c43dd877b002f))) (q (q (w 0xc15782ad002a 0x166443440038032 0x22ac03740158032 0x6e0a7838d055a) (w 0x6c3d489c91411 0x16402a823d0b9e 0xd3c1a6834500b6 0x278c43485710e1e)) (q (w 0x6e00a88550032 0x1da415780a300dd 0x5442a814f0036 0xe15a8003071a) (w 0x1c1415b85970fa9 0x4a00ac00301ca 0x39415b80150032 0x214400840038006))))) (q (q (q (q (w 0x2a2407485dc8023 0x165c572401395be 0x41200ac0030032 0x2c54424401b8866) (w 0x227c2cf8ae48043 0xc00c80150067 0x1004060846c8007 0x45434a82610d0e)) (q (w 0x18ec31e8641116e 0x230417985210aae 0xc00c814f0862 0xbcc290898e802b) (w 0xfe001814f1182 0xb8a020c5970eed 0xc00a8389071a 0x165c3ea8889002b))) (q (q (w 0xfc44440438b32 0x10c2cc85970faa 0x1fa021c5650e0a 0x5201ac039006a) (w 0x16540214015807e 0x13cc271888e8073 0x64572403f8fca 0x6d40c28a568087)) (q (w 0x167c44f4049944e 0x16a444680150097 0x5600c80390fb2 0x227c31e80ed0f01) (w 0x54001859f05e6 0xe42d4888d029e 0x17b404f404f8032 0xc179863f1096)))) (q (q (q (w 0x16a4446814f002a 0x13c3ce80190072 0x6444e80190072 0x5c3dd40158072) (w 0x281c18882fe802f 0x22bc3488991079e 0x17a42f585ed116e 0x53c001809312ce)) (q (w 0x264056865f0862 0xe611380148007 0x1f540148003133d 0xe43db83510eee) (w 0x5415682af0b32 0x165c00a82a301ca 0xe2ca85650e0a 0xe615782a30ebd))) (q (q (w 0x5444f82ad002d 0xc4bc80030032 0xabc01940178032 0x6400b877b002a) (w 0xa8c01940178006 0xc00a80170fea 0xccc1d040038032 0x5e11e8534802b)) (q (w 0xa0c0b880bd04a9 0xce001859710e6 0x13e01985970f31 0xadc2b188bf0ffd) (w 0x76125801c80a7 0x15e1c786b50a1d 0x8ec50482770059 0x1e8c15387da805b))))))) (q (q (q (q (q (q (w 0x1ab202ec091101a 0x5e43c1405f856e 0x267a033c8070f46 0x2bc00e406b8162) (w 0x1b625c820c803b 0x78a037c5730201 0x11c039c1c10422 0x1b5c2ff861b008a)) (q (w 0xa9426d85590b02 0x1fea023c143086e 0x25ac3b0407592d6 0xa3c0fd858a80f3) (w 0xc3ab407b859e 0x2a203fc01910ee 0x4842c6408189b6 0x273a041c2d10522))) (q (q (w 0x201a045c8af117a 0xc243fd830f0932 0x23e051843d079e 0x224070801507d9) (w 0x199434280f708da 0x155433086450bf6 0x48403883710a3e 0x29543b580970afe)) (q (w 0x17fc368801b020e 0x232404786730cda 0x19dc2f5868f08f2 0x28c3fe87f70116) (w 0x15ea00ac143087a 0x202a00dc55509a6 0x2b8405340718b52 0x265c136407180e2)))) (q (q (q (w 0x23e26584948117 0x3540478afd0a69 0x23e1ee83df0882 0x3542648b150a7d) (w 0x126424a87fb0652 0x23c1d983b11006 0x1efc3c1808b0a96 0x1cf442f82770506)) (q (w 0x8fc549408b80e2 0xf7420c88db0482 0x2c5c24c80d50766 0x15e404585870b5e) (w 0x1c9442f854b15c6 0x26bc22a86d88117 0x23b429d83ff0762 0x20b43658803116e))) (q (q (w 0x1efc16687a31256 0x24653687be811f 0x12840e288e90681 0x162c4d78035093e) (w 0x1944031828f00f6 0x22dc31588ed02a6 0x10c42eb86cb0da2 0x1e0c40b88010ff6)) (q (w 0x154c37f87fd0fee 0x1efc16682310e4a 0x1c439e80911006 0x172201ac9bf15c6) (w 0x10340e285b501e6 0x3442c589af0d8e 0xb244ad8291051e 0x18ac476866d0596))))) (q (q (q (q (w 0x175c36586d1116e 0xb3411885530862 0x2dc2f4807880c7 0x22c3fd87a10132) (w 0x23c1ff83b1100e 0xb34118805d0e02 0x1f6c04888030f7e 0x18a03cc0a70e7a)) (q (w 0x18e37f87f7002a 0x1c9403180791001 0x1efc2cf805d0f46 0x165c56a80a70e7a) (w 0x26fc57187db1016 0x1743ed87a3006a 0xd6382880b0b3e 0x2dc3b0843703d5))) (q (q (w 0x94c04c810280bb 0x10c42eb86d10cda 0x2b8c4df87251002 0x22a031c035047a) (w 0x8f405b89370a9a 0x23e0ce808a80f3 0xa0c2e380750f05 0x26402e824d0dae)) (q (w 0x18c03c8761011e 0xd411e89bf0e4a 0x6da02ec0710e7a 0x2a3c01880e7010a) (w 0xf44b5806d0852 0xc843c187fb0972 0x2394401864f102e 0x5421b81431002)))) (q (q (q (w 0x1cf42a986ff0ffa 0x1b5c2e3825700e2 0x1b5434a86d10d3a 0x27543fd40639256) (w 0x1bfc3fe87f70f06 0x5c451a406d900e 0x2ca4400806d0506 0x17440380630ec2)) (q (w 0x2b8c3928553137e 0x202c2cb80350f46 0x17638287bf15aa 0x22bc4c880a50025) (w 0x19fc33b85d30c52 0x273416a82d3029a 0xe9c01380c5150a 0x4e218855308ba))) (q (q (w 0x26424a8a670931 0x9e400823d04a6 0x201c03380810ff5 0x154c4008431004e) (w 0x1af2013cb290f46 0x9c14181711482 0xd402e82b10ec2 0x2b8c39289bf0f46)) (q (w 0x51400e86bc804f 0x73409a82e8803b 0x3fc20d89c51236 0xf7c1ae837d051a) (w 0xed447a854d1522 0x8f438086bd0162 0x5a01ac071003a 0xf6a00bc3b30aea)))))) (q (q (q (q (q (w 0x13dc0f88381070a 0x404037852f051a 0x9342a5854d002e 0x7411e8009039e) (w 0x165c2cf803500e2 0xffc045826c802f 0x4ec365401d8762 0x7405b87610ac6)) (q (w 0xb3440183ff0762 0x1c0400b87db0122 0x9c57189bf0e4a 0x1c439e87050f7e) (w 0x194a00bcad51016 0x1e0c337803d0972 0x201c141896d061e 0x1fec19588c71352))) (q (q (w 0x23419080710e7a 0x200c29d8431004e 0x1efc00b88010026 0x202c038873d0e0a) (w 0x1bfc39289bf15c6 0x7604c87f70ffa 0xdc05689110d79 0x1f0c4d740358a9a)) (q (w 0x3f400d82cd0592 0x1f6c3c188070e2a 0x22dc47685c70da2 0x19b40148171118e) (w 0x2e435e86690ce6 0x741d283b91322 0x9c2a98099006a 0x200400988030862)))) (q (q (q (w 0x1cf438287bf002e 0x26fc571880b00e2 0x1fdc3fe86ff0e4a 0x54154841e8027) (w 0x287c3b040158e7a 0x1af40388801002a 0x26fc00b8013122a 0x12dc08640138e4a)) (q (w 0x5e2af84de802b 0xf6a00ec2cd0275 0x340058303060e 0x24a4367402786d2) (w 0xde12086b0806b 0xaa02ec5971129 0x5e4023402b85a2 0x244401b824c808f))) (q (q (w 0x18e2af890e806f 0x226201bc27f006d 0xdc404801900ba 0x21fc27287d4806f) (w 0x234202ec7530f32 0x2d40ca4067807a 0x1be13f825480db 0x165c39880191525)) (q (w 0x163948007000a 0xda003c49d0655 0x14e401b40758956 0x2062a2803680f3) (w 0xda045c197006d 0x26a401b408f8332 0x24e26680368123 0xda017c02f006d))))) (q (q (q (q (w 0x127408b409582ae 0xde4708036812f 0x197a026c04d07f1 0x1b5c04c85c7124a) (w 0x1b14228856307c2 0x7bc19785990d4a 0x15e41ac8363005a 0x1a244f180030d72)) (q (w 0x132016c0050032 0x2c54047404d87fe 0x1a2402781a10cbe 0x644f1804d0d66) (w 0xc1c06b80030d72 0xb400286bf060a 0xb600c8689009e 0x1a2401685950d85))) (q (q (w 0x16ac049402d8032 0x1efc575875c809b 0x8e0118950811f 0x106a049c00506b1) (w 0x14183409d800a 0x29e0028364814b 0xc0a054c00506c5 0x1454840ad800a)) (q (w 0x2e60028390815f 0x182060c00507c1 0x1400e4061800a 0xec40408534800b) (w 0x73c0148100803b 0x247c00740098012 0x64027889c8053 0xa1c144880b0ea6)))) (q (q (q (w 0x6444640818342 0x31e4448597137e 0x32e03c88db0011 0x148c1c5838f0945) (w 0x33e31b86a107d2 0xf425b83410c9a 0x3461c6838b0712 0x34e43480190ff9)) (q (w 0x2b2a06dc5990b5a 0x21440638431074e 0x101c2018409109a 0x37e1c6838b0712) (w 0x1a3443488ed01e9 0x10c43fe8a370b36 0x36c06385790006 0x21a42cd87fc81c3))) (q (q (w 0x281c07a80e9829e 0x18dc46e868d0dbe 0x1f1a075c0db018e 0x3ac1f780c5006e) (w 0xe2c10387e110a2 0x213201bc079071a 0xde2bc803701c2 0xe2419e81f510c1)) (q (w 0x281a076c03d0716 0x23b4348858901d2 0xe341c7864d0ca2 0x31a06dc0db018e) (w 0x16b406340e9880a 0x3d620480c681e7 0x31a07bc5a9018d 0x11c41ad40c7888a)))))))) (q (q (q (q (q (w 0x3ee238846e81f3 0x114207ec4710899 0xab452640ff88e2 0x19e25b80668203) (w 0x1ea041c55f0105 0x166c026407b8abe 0x9341208638809b 0x643fe827f1222)) (q (w 0xe341c580ce8207 0x3cc1af80d2819f 0x3142e08a06820f 0x9dc3fe87c7029e) (w 0x41c1c6838b04fe 0x9fc2cb80d28213 0xffc2a780d390c2 0xdc067868c8217))) (q (q (w 0xf406e878b140e 0x219406d83890682 0x1d1408480eb07de 0x42c428805111f6) (w 0xe341c581071076 0x1a42598858819f 0x3143e38865006e 0xe2c02880eb07de)) (q (w 0xde4288745071a 0x12e438f80ed00e9 0x33c01b878b01a2 0x23ec3a2810901b6) (w 0x15408588510652 0xd341a2805b00b2 0x20ec0288865069e 0xdc08189e2806f)))) (q (q (q (w 0x278c06f854e806f 0x38421887451232 0xe341c78389020e 0xdc426805110ca) (w 0x25c4008406981a6 0x147c2a98acb13c6 0xe2407080690e8a 0x16402a838d0716)) (q (w 0xd3c1a6834500b6 0x144432843101a6 0x4601b884d020e 0x2c00680ad0931) (w 0xde4b285690ace 0x16e2028c0110cb1 0x443a040558022 0x16e00885d280b3))) (q (q (w 0x1912034c0110b7d 0x4448640cf8022 0x34e0088a1c81a3 0x275206dc011145d) (w 0x4452b40dd8022 0x38600887dc81bf 0x122075c01114e5 0x4402340498022)) (q (w 0x11e00c87828023 0x3b64f188fb0875 0x153c1e3840312d1 0x136c2c186d10cda) (w 0x3dc2cf8433113e 0xaac44e830f13c6 0x40e4f187eb100a 0x224a07ac0f50a9d))))) (q (q (q (q (w 0x3b6076884b0206 0x26e077809b0209 0x5dc108821700a1 0xf403380150b4a) (w 0x247c35c40ef830e 0x41e13f88188207 0x260a084c2bb1529 0xa9c30e410b9356)) (q (w 0x4461408920821b 0x1d5c00189c3101d 0x23d458641138bce 0x44e141811310ee) (w 0x45615b82311341 0x51403083b50d11 0x1ba43bd406181d2 0x3a60a781490eae))) (q (q (w 0x3a44f1828501e9 0x1dec063806081eb 0x3d43ab807f0282 0x9041ab406181d2) (w 0x3a63a3807e818f 0x1a5a066c9110199 0x27c406040f59242 0x45e1da80a48183)) (q (w 0x2a404980ff004d 0x9d42f140a7814e 0x50c49f876a8237 0x1eec00c87a2823b) (w 0x23ea08fc5970b56 0x47c3db412193c6 0x48e0a08a8e823f 0x15c357845b019d)))) (q (q (w 0x128c0fe87c30a1e 0x9623d80251026 0x18f445b88bd10c5 0x84c02440578c76) (w 0x2fc2db80c300aa 0x1540c2810a80ab 0x12dc0ba817b01be 0x2141898023007a)) (w 0x39c5288b0b12c6 0x1b442e3869d124a 0x12e426984890dae 0x156068814f007a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8523522113),(1,5704785945),(2,124829560837039681943593015),(3,1630311),(4,9224353924389826568355),(5,128657491853459),(6,128657491853475),(7,16107454610),(8,1393934065102628239501694128520255545387679750),(9,1572928),(10,89464311009550906924777497),(11,1720444884026351671),(12,1040449),(13,1711436585059000412),(14,1126018118638256230),(15,10872832007),(16,76166901892170512041582617),(17,212945636025510547506212257796),(18,3991977687542609303729692403436924130296348688),(19,8634067138275356352716),(20,131954348671129),(21,945881095376780154737839562781),(22,89070240276505),(23,7896035226495378194534),(24,2535603289261842334881037848903688),(25,140199074471961),(26,314474552637028746872188534829),(27,16980599013),(28,837755300987019325),(31,139104127500388),(32,17114038300),(33,16107143233),(34,742796666782169733297973993489),(35,105564391596072),(36,3300651863962746514136990435403236947538280452),(37,139654150996092),(38,1108014164482728038),(39,140192094945305),(40,163424709612943488351884935172),(41,4612122903329330618397),(42,51427190367318438191221926061995462129650088652761914228990935046),(43,794795287953520738085720481833),(44,163424709428498565612926271492),(45,1765436344710070278),(46,8855401025767675723879),(47,11437445232199628939305),(48,139646432976929),(49,1720444882952609847),(50,1581239),(51,89464311009554755215458329),(52,1841997538375368710),(53,14295720083),(54,14295769241),(55,1581204),(56,12886155328),(57,742796666782232786991896141860),(58,135255903748198),(59,1585389679212765216),(60,2023526),(61,115464000900465517767573551),(62,1062181872851422762905601449992),(63,139652205051969),(64,16107643049),(65,115464000900465517767573535),(67,16107634841),(69,100616522457190),(70,609131789255712101706524459157),(71,100059853537308),(72,14497022054),(73,13758644370),(74,108862993883238),(75,529893348694783285178199670809),(77,703177749821822151431014260755),(78,121510733242538),(79,10331000880144083845145),(82,14161297554),(83,76170296588517272074731617),(84,14698168466),(86,13221773458),(87,990910679573217442),(92,9224480039473044013205),(94,131955690848405),(96,120960574570644),(99,137455464013971),(100,12618036868861838139465),(101,75565722881160722152448102),(102,117110337667100),(105,14462819345579271913478),(106,1053968221517553861),(108,1384506),(109,6287710403957583072697317876432900),(110,20771662138204163540961468759979401222),(112,163424709428498568361369796612),(113,1032288),(114,1523770),(116,139652204838977),(117,262473817026188621641226010630),(118,9371774735896984166445),(119,49183545469678380495379195807093956631),(120,124826276785104381853261853),(121,1581152),(122,1026921880983117924),(123,1974368),(124,1135028616360591457),(125,1144036915529629793),(126,9298154428528259072097),(127,9298154428527721807969),(128,96718677692073662367473689),(129,954869234747514964),(131,1581203),(132,11806353092076122890271),(134,1711436585125765165),(135,1031443625975152818),(136,11342651539),(137,17047036030),(138,26296534923596183718068249),(139,14295916706),(140,1585320401322631191),(141,139650258903166),(142,2576175533992248354471762892849160),(143,1409068),(144,14295441534),(145,10330469437795062718469),(146,139650392899624),(148,16107511965),(150,11806208974137992650769),(152,14295646361),(162,14295523485),(168,1085497817693896828),(220,11806353092076055748637),(227,4612122917624860950588),(234,18445188629502782599727253331441336326),(259,14295818424),(271,12953395363),(274,959355791273533464),(277,1445781382856671292),(284,12349317204),(312,12953510036),(317,37782916796561984982482973),(334,12349243450),(348,11806208974139200757801),(367,1711436584052031539),(380,10872832067),(386,13355991186),(404,1753287),(431,2089056),(435,12550865044),(459,1212474),(523,9076793500193768792262),(532,12987079838376621506589),(541,1876180),(598,138550814326908),(646,1648378493627318318),(652,14020088513049399926813),(658,31435871731112846156939289),(689,1711436584387567645),(690,17114824828),(729,14499438098204019703812),(739,3547417),(746,124825206662251983023669283),(758,3449113),(767,3547421),(769,3481929),(775,3449129),(781,3547437),(789,3383611),(795,3383639),(815,10872832072),(822,3449173),(836,139648849559678),(842,3514721),(846,3449189),(848,3383655),(850,89070912028700),(857,117658617004118),(862,105563989098560),(864,89070643593240),(865,138549337931900),(870,12886114368),(893,38387896215219308503482400),(894,828743703685767229),(898,183),(899,10201563160),(901,15385156583352428888093),(904,819684821747048457),(914,1015872),(949,14020097521897922068509),(981,11437553339481406758953),(990,1253524),(1008,14430150840),(1016,120960709206164),(1020,137455463973027),(1023,11806479210458210877469),(1036,1507475),(1040,12349317267),(1050,16107634845),(1054,1745049),(1109,1458197),(1112,3481957),(1115,3383607),(1118,3416445),(1122,11806353092076257116185),(1123,16175112365),(1127,14295646365),(1133,1126035161471426738),(1141,1507511),(1142,3383679),(1146,14295695507),(1148,135254225911961),(1149,16510525593),(1156,1499284),(1160,1507491),(1162,1335444),(1166,1532088),(1167,12953264275),(1168,12349284499),(1170,84628386370172851560062996),(1173,14020097521898190503981),(1182,9371810715761507786807),(1185,1769655),(1187,37783433305408145155653652),(1189,94905362591999278646181930),(1190,12101532526851584983057),(1201,13134568226422339739683),(1205,84628386370159656615223316),(1207,102762421346442267177754644),(1208,135254360129689),(1210,13134568225872584286281),(1212,17047724158),(1215,257511175429753319072771342344),(1216,1581234),(1219,1466422),(1220,9076770979996205891679),(1228,118761551593620),(1230,19647258394216945212899336),(1231,1532052),(1233,12953395348),(1234,14020088513049399885853),(1238,1384596),(1249,1581182),(1252,1126004372998037667),(1253,12349407272),(1256,14564253849),(1265,2023550),(1266,89070979162136),(1268,131956697014313),(1272,1212563),(1295,1286291),(1314,17047117950),(1322,1711436583582261277),(1332,137455464046739),(1347,973114565064546966433114931204),(1353,10872832064),(1356,1135009372893569078),(1364,1876053),(1394,16107159676),(1403,1507386),(1418,3800421132487614603289),(1422,1144003376062832766),(1428,14295720093),(1430,10330613552982870114321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xb5406980e1150d 0x30e2648074817f 0x33e11882cd1295 0x208404980a901f9) (w 0xf54053409381f2 0x24e48880928153 0xefc12a82390151 0x2444079809311ea)) (q (w 0x14c440409384fe 0x2a60a781150ede 0x1cf2068c7110efd 0x165c3a9407180e2) (w 0x34e03880190eae 0x2a63aa80a90fad 0x2e40e7809d0011 0x2e611e899f0ae2))) (q (q (w 0x1cd206fc0930025 0x2b44cc404f809e 0x51450f82390a9a 0x1f52070c3bf016e) (w 0x8ac0dc40f980a6 0xf544a140fd8546 0x1ddc02987d51212 0x2e407280e115ca)) (q (w 0x37c00c89e30b2e 0xe0c1c281f08173 0x29c0e7809d01fe 0x2764cf806b07aa) (w 0x1d3a053c8c7023d 0x2e408f40df8006 0x53c062899c8173 0xb34153803481c3)))) (q (q (q (w 0x3fe00c8012806b 0x16ac439410b913a 0x9f44888028824f 0x10dc02b87fe8257) (w 0xadc49e4057855e 0x4ce48f86c2825f 0x211c4b7843b111d 0xc40580f3077e)) (q (w 0x362051c7530146 0x28c33686d114aa 0x28e3a980030e4a 0x49c10f80bd1345) (w 0x4a40518776817b 0xa2051c0bd01ae 0xa60518753043e 0x10e01480431015))) (q (q (w 0x25d400d836f0049 0x1b44064894d0676 0x18dc35086031162 0xf1c334866f0cda) (w 0xe9c218830f0966 0x2aa4447401b8646 0xd7c43f88470036 0x20bc02180290216)) (q (w 0x202c019875312e2 0xa408580810a6e 0x254088800e8037 0x1d4c00d809113a2) (w 0xa4085880b0066 0x23e4439400f8102 0x1d4c29b8081001e 0xa4405810b0066))))) (q (q (q (q (w 0x11e40a38068801f 0x131c28681d50d6e 0x33c03d8083002e 0x18ac47680f10d2a) (w 0x10cc11886cb0daa 0x6e079810a802f 0xa14043402586be 0x202c43980030ea6)) (q (w 0x1eac00b40298b36 0x3c3cc882f0e4e 0xaa42b186cb116e 0x1f5441a877715ee) (w 0x2274085827f00ca 0x21cc44d80250052 0xce0f8811e802f 0x1402021c1cf023d))) (q (q (w 0x272408f406983ae 0x26004811e80f7 0x47a040c0cb023d 0x43924083813a) (w 0x10c019400195ca 0x9c2bb837f0702 0x9e29783db015e 0x6e1af80f70035)) (q (w 0x202019c0df100d 0x8444040438ae2 0x21e2ca85648043 0x24601680b113e1) (w 0x24406080b50449 0x25615181148123 0x102021c23f0085 0x3e2020c091028a)))) (q (q (q (w 0x104043801b0b2e 0x24601686c08083 0x15c402181170a69 0x278c02080e5047a) (w 0x21c2bc80b90032 0x164400e40418036 0x244045802f04d2 0x278c09889090162)) (q (w 0x10413b823b0032 0x1d9c04b8732803b 0x1f5c0108754805f 0x1f5c54c89a48043) (w 0x18f445b88bd00be 0x71c02a40418c76 0x34425a83230062 0x1f3439c87d10f8a))) (q (q (w 0xae42ac86f70f82 0x2a40dc812d0212 0x13c0178041005e 0xc62b788da805f) (w 0x392005c00b0121 0x2408b402f805e 0xe401040418a5e 0x172010c02f009e)) (q (w 0x7400d8021014e 0x1c04640218b2a 0xbe1d887f107fe 0xe62b880410a69) (w 0x2e400e802f0041 0xc401c801b0b2a 0x3c382801913c6 0x7609888cf0b2e)))))) (q (q (q (q (q (w 0x8fc120883d0121 0x644bc401d803a 0x2543ec4021803a 0x10444180e50e0a) (w 0x18429983b30762 0x20f43ab8021113e 0x2492017c01d0032 0x18fc2f6884b1156)) (q (w 0x6c175812f118a 0x44c3ce883d0eae 0x74010889f0546 0x15cc01340318032) (w 0x1ac04186890012 0x6c01880e51652 0x6438287d90042 0x645224009803a))) (q (q (w 0x2bc20c8534804f 0x7401780270012 0x15a017c01913c6 0x15d4040807b056a) (w 0xc402980e48063 0x2401781450ef6 0x6c010889f004e 0x1c143ec81130f3a)) (q (w 0x1462004c01d0032 0x514040877b0aa2 0x39c2f588bd047a 0x254072803d018a) (w 0x212c58a80610036 0x44c3ce87050fb2 0xffc441883d0eae 0x74010889f0012)))) (q (q (q (w 0x1ac01640278032 0x220c04a80e5004e 0x1c143ec800907fe 0x227c030883d0eae) (w 0x2600c801d0042 0x8fc00ec9810025 0x2400940218012 0x1bec22e86b2804f)) (q (w 0xffc2af8437059a 0x2bc34486c3130e 0x33429982250286 0x8e447a883d04aa) (w 0x9c13f80931302 0xefc00d80e50042 0x8411e801c8043 0x2400985a30012))) (q (q (w 0x8fc2cd86bc8043 0x8605880210012 0x2601080090039 0x26004806f004d) (w 0x1c1a00ec01901d2 0x1d0a010c0030f7a 0x1b9c151855901ba 0x841cb80030e7e)) (q (w 0x37432f40278036 0xbe400f80e50ab2 0xa1449083670dfa 0x6c48a8021004e) (w 0x26b43de8734803f 0x7e3668003003e 0x21dc010c5970051 0x1b3400f80190012))))) (q (q (q (q (w 0x9e004843a803f 0x21d43b6843701f9 0xa606980030f96 0xa450f89150121) (w 0x242436680090036 0x1fc2ca899f01ca 0x21c2014c6cd0012 0x7c00480290066)) (q (w 0x9c48a80f48053 0x1bc00f8029050a 0x24440488a92803f 0x1b02013c81901ae) (w 0x18a014c911020e 0x23b429d84031312 0x29544a386cb0d66 0xc1405286a50552))) (q (q (w 0x2c7448f855f0d86 0x24444f280290206 0x2400d859b0b46 0xa6013801f0132) (w 0x16540048597002d 0x9c0148071003a 0x261c4c0401d95ee 0x46c3ec4027803a)) (q (w 0x25c43e640298032 0xabc48e8a99128e 0x278c47587cb0eba 0x6c01380710032) (w 0x2cc06b80990012 0x2ac256801d003e 0xa4038401f803e 0x7400f85a30b2a)))) (q (q (q (w 0xc39c401f81ae 0x9c47587bf0f96 0x76004801d003e 0xa1413f807f0025) (w 0x240108009003a 0x2e006800a8013 0x4a006c00f0f31 0x3b4004401d8b56)) (q (w 0x16ac0098019050a 0x27c3ec401f8b2e 0x85431f80e10bda 0x44c3ce803d0202) (w 0x212c156814f0032 0x227c03f87e11106 0x643ab80f70b3e 0x740048597003e))) (q (q (w 0x1fc403b83f6803b 0x2ec44183b107fe 0xf434a899d01c2 0x1f64080884b0c82) (w 0x2dc3ce8215055a 0x227c089800904ee 0x278c03f801d0b3e 0x7c00c8757029e)) (q (w 0x3dc2d580130b2e 0x6bc0b980508043 0x267406d8059057e 0x53c01e807d0246) (w 0x18ec45b8641042a 0xb7c31f860f0bda 0x10dc080863d117a 0x2441b884b0556))))))) (q (q (q (q (q (q (w 0x12c00c82770fb2 0x3dc00f8757003a 0x4c00c80210ef6 0x6409285970b56) (w 0x165c00e85ab0026 0x125200fc777003b 0x8603c804d0186 0x2d4058802d0449)) (q (w 0xa600e889c804f 0xa2016c7f90159 0x9fc0238783009e 0x7a017c9cb050a) (w 0x2dc00f4031919e 0xce00e800c803f 0xe623e84d50915 0xfe01f81511135))) (q (q (w 0x27a2020c4b7108d 0x6a40f14043803a 0x70c11b89630baa 0x21ca023c17908fe) (w 0x74417404b803a 0x13e00e8752809b 0x1c9a028c3d30935 0x744234053803a)) (q (w 0x15e00e800e80ab 0x17201fc485007d 0xabc13d400f801e 0x17625b80ee80b3) (w 0xa202fc56d0051 0x165401440618ade 0x4dc2c380fa8053 0x85c03e406387f2)))) (q (q (q (w 0xc025403b8076 0x1be488813280d7 0x35c120823f0121 0x223a03bc25300e3) (w 0x10c006407b803a 0xc603880308087 0x2e030805f0015 0x1f5202fc01d002d)) (q (w 0x20f402f4061803a 0xc4025405f809e 0xe02f80130006 0x2410a84db00b1) (w 0x38c03d80130006 0xc600e889a8007 0x15c014802f0006 0x1b400b40039386))) (q (q (w 0x15e13e806e8053 0x64009801d0255 0x1cc02d40598006 0x26c00880a10b66) (w 0x10dc0a180470056 0x17fc36588ed0c56 0x5e402286d10d3a 0x24ac36b861b09b6)) (q (w 0x4603d80030562 0x21fc36583ff0009 0x18401a810d0a66 0x7c138829d049e) (w 0x1c942bc84db002e 0x64009827f00f6 0x1c92002c01d0006 0x3aa015c0030032))))) (q (q (q (q (w 0x41408e84290112 0xf401c89630922 0x1a5402a80430132 0x1b541b385ff0d3a) (w 0x1dac07286d70da2 0x136c15884370022 0x5e400281430056 0x13c00e800d04fe)) (q (w 0x4c026805300b2 0x94001807b0032 0x18c1f94003803a 0x8d405f4005882e) (w 0x22006c26304ca 0x4624a80038006 0x661d98a690059 0xa012c31b0005))) (q (q (w 0x139c001402b8932 0xe606a8002806b 0xa021c43b0005 0x840014037806e) (w 0x11608780028043 0xa01fc03f0005 0x81c010400380a2 0x31c016402184fe)) (q (w 0x2c03a83290762 0x4401280690992 0x4c07f801d0056 0x1e447d80210012) (w 0xd400c80388017 0x2c01b80110056 0x32005c04300f2 0x1b5c45b85c7165a)))) (q (q (q (w 0x3600581870d96 0xffc002808d07b9 0x21fc002c53b0762 0x13c292801d002e) (w 0x1c175808f030e 0x15401984b70af2 0x1c2c30640118016 0x7740068582802f)) (q (w 0x19c00a805d02ee 0x1840278187002e 0x24158804d00a6 0x4421b803300aa) (w 0x74014400d8016 0x36079800d0af2 0x3cc00080050095 0x1c01885a7001e))) (q (q (w 0x4aa000c00b001a 0x3400080570b4e 0x3fc000c0651386 0x1e0008012800b) (w 0x3e00f800d80ee 0x46402480850045 0x1a5401d896b00ba 0x5cc0bb85ed0c1e)) (q (w 0x26744bf863f0c82 0xaac0a784370202 0xf40038009042a 0x1142a740098016) (w 0x4600289e30506 0x134020800900a9 0x44017800f003a 0x26005800700e2)))))) (q (q (w 0x1fe446d803f0005 0x9c00e889b006e 0x144f18009001a 0xe027800700e2) (w 0x1c001806b009d 0x3fc09040038036 0x2180010006 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h56 h58 h59 h64 h66 h82 h90 h94 h100 h113 h116 h122 h124 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4070,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1161 71),(R u124 Z2255 124),Z3469⟩,⟨⟨(R u71 Z366 71),Z4145,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u90 Z1434 90),(R u57 Z2503 57),Z3733⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1678 1) 37),Z2803,Z3910⟩,⟨Z921,(R u101 Z1938 101),(R Z3183 u58 58),Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4088,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1210,Z2325,Z3574⟩,⟨Z451,Z1503,Z2613,Z3784⟩,⟨(R u7 Z720 7),Z1765,(R u57 Z2925 57),Z3928⟩,⟨Z970,(R Z2034 u56 56),(R u128 (R u124 Z3302 124) 128),Z4001⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4106 u100 100),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R u121 (R u90 Z1271 90) 121),Z2356,Z3618⟩,⟨Z499,Z1559,(R u37 Z2706 37),Z3841⟩,⟨Z770,(R Z1843 u44 44),(R u121 Z3037 121),Z3947⟩,⟨Z1025,Z2122,Z3333,Z4036⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4124 u56 56),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1364 u28 28) u59 59),Z2394,Z3670⟩,⟨(R Z568 u44 44),Z1592,Z2780,Z3884⟩,⟨(R u1 Z814 1),(R u101 Z1896 101),(R u57 Z3123 57),Z3965⟩,⟨Z1097,(R Z2168 u122 122),Z3413,(R Z4053 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4074,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1171 71),(R u124 Z2268 124),Z3506⟩,⟨⟨(R u1 Z398 1),(R Z4149 u56 56),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u124 Z1440 124),(R Z2562 u58 58),Z3756⟩,⟨Z679,Z1712,Z2821,(R Z3915 u100 100)⟩,⟨Z932,(R u37 (R u7 Z1962 7) 37),(R (R Z3232 u59 59) u64 64),(R Z3987 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4092,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1222,Z2333,Z3579⟩,⟨(R Z461 u26 26),Z1510,(R Z2620 u59 59),Z3792⟩,⟨(R u71 Z733 71),(R Z1813 u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3932 u56 56)⟩,⟨Z977,(R u57 Z2070 57),(R u128 (R u124 Z3307 124) 128),Z4006⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4112 u100 100),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u121 Z1279 121),Z2373,Z3645⟩,⟨Z515,Z1564,(R u101 Z2729 101),Z3868⟩,⟨Z774,(R u37 Z1875 37),(R u121 Z3041 121),Z3951⟩,⟨(R Z1047 u5 5),(R (R Z2140 u44 44) u58 58),Z3351,Z4040⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4130,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1389,Z2406,Z3707⟩,⟨(R (R Z572 u28 28) u44 44),Z1604,Z2786,Z3896⟩,⟨(R u1 Z830 1),(R u101 (R Z1904 u69 69) 101),(R u121 Z3137 121),Z3969⟩,⟨Z1102,(R (R Z2191 u44 44) u59 59),Z3432,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4079 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1183,(R u37 Z2296 37),Z3515⟩,⟨⟨(R u65 Z424 65),Z4156,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1470,(R Z2567 u58 58),Z3760⟩,⟨(R Z702 u94 94),Z1727,Z2833,Z3920⟩,⟨Z945,(R u101 (R u71 Z1988 71) 101),(R u128 Z3241 128),Z3991⟩⟩,⟨⟨⟨Z141,(R Z4096 u56 56),Z141,Z141⟩,(R u57 Z1248 57),Z2341,Z3599⟩,⟨(R u90 Z476 90),Z1520,(R (R Z2644 u113 113) u116 116),Z3822⟩,⟨(R u71 Z742 71),Z1822,(R u121 Z2941 121),Z3938⟩,⟨(R Z992 u28 28),(R u121 Z2093 121),Z3318,Z4010⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4116,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2379,Z3654⟩,⟨Z538,Z1569,Z2753,Z3876⟩,⟨Z778,(R u37 Z1883 37),Z3105,Z3955⟩,⟨Z1058,Z2145,Z3382,Z4044⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4134,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u90 Z1421 90),Z2435,Z3713⟩,⟨Z609,(R (R Z1628 u28 28) u64 64),Z2792,Z3900⟩,⟨(R (R Z859 u82 82) u113 113),(R u37 Z1909 37),(R u121 Z3144 121),Z3973⟩,⟨(R (R Z1127 u82 82) u94 94),Z2200,Z3437,(R Z4061 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4084,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1196,(R u101 Z2310 101),Z3531⟩,⟨⟨Z440,Z4161,Z440,Z440⟩,(R Z1496 u94 94),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3764⟩,⟨(R u7 Z710 7),Z1735,(R u128 Z2900 128),Z3924⟩,⟨Z964,Z2011,(R u128 (R u124 Z3296 124) 128),(R Z3995 u56 56)⟩⟩,⟨⟨⟨Z159,Z4102,Z159,Z159⟩,(R u57 Z1254 57),Z2346,Z3613⟩,⟨(R Z488 u66 66),Z1555,Z2663,Z3830⟩,⟨Z758,Z1834,(R u124 (R u121 Z3027 121) 124),Z3943⟩,⟨(R (R Z1018 u82 82) u116 116),(R u121 Z2106 121),Z3323,Z4015⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4120,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1353,Z2385,Z3663⟩,⟨Z547,Z1581,Z2770,Z3880⟩,⟨Z807,(R u101 Z1890 101),(R u57 Z3112 57),Z3960⟩,⟨Z1080,Z2161,Z3388,Z4049⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4140,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u124 Z1429 124),(R (R Z2461 u44 44) u64 64),Z3719⟩,⟨Z628,Z1659,Z2796,Z3906⟩,⟨Z877,(R u37 Z1913 37),Z3158,Z3978⟩,⟨(R u7 Z1139 7),Z2220,Z3446,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4071,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1163 71),(R u124 Z2259 124),Z3477⟩,⟨⟨(R u71 Z368 71),Z4146,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u124 (R u90 Z1435 90) 124),(R u57 Z2506 57),Z3739⟩,⟨Z652,(R u101 (R u65 Z1692 65) 101),Z2804,Z3912⟩,⟨Z922,(R u101 Z1939 101),(R (R Z3184 u58 58) u64 64),Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4089,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1212,Z2329,Z3575⟩,⟨Z453,Z1504,(R Z2615 u59 59),Z3787⟩,⟨(R u7 Z722 7),Z1773,(R u57 Z2926 57),Z3929⟩,⟨Z971,(R Z2035 u56 56),(R u128 (R u124 Z3303 124) 128),Z4002⟩⟩,⟨⟨⟨Z259,(R Z4107 u100 100),Z259,Z259⟩,(R u121 Z1274 121),Z2362,Z3619⟩,⟨Z500,Z1560,(R u37 Z2710 37),Z3854⟩,⟨Z771,(R Z1844 u44 44),(R u121 Z3038 121),(R Z3948 u100 100)⟩,⟨Z1028,Z2124,Z3337,Z4037⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4125 u56 56),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1365 u28 28) u59 59),Z2395,Z3689⟩,⟨(R (R Z569 u28 28) u44 44),Z1594,Z2781,Z3885⟩,⟨(R u1 Z821 1),(R u101 Z1898 101),(R u57 Z3124 57),Z3966⟩,⟨Z1098,(R Z2169 u122 122),Z3424,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4075 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1172 71),(R u37 Z2278 37),Z3508⟩,⟨⟨Z410,Z4151,Z410,Z410⟩,Z1447,(R Z2563 u58 58),Z3757⟩,⟨Z683,Z1723,Z2824,(R Z3916 u100 100)⟩,⟨Z935,(R u37 (R u7 Z1971 7) 37),(R (R Z3233 u59 59) u64 64),Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4093,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1224,Z2335,Z3589⟩,⟨(R u90 Z469 90),Z1514,(R (R Z2641 u113 113) u116 116),Z3794⟩,⟨(R u71 Z736 71),(R Z1814 u100 100),(R u121 Z2937 121),Z3935⟩,⟨Z982,(R u57 Z2074 57),(R u128 (R u124 Z3308 124) 128),Z4007⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4113 u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1280 121),Z2374,Z3651⟩,⟨Z519,Z1565,(R u101 Z2734 101),Z3873⟩,⟨Z775,(R u37 Z1876 37),(R u128 (R u124 Z3085 124) 128),Z3952⟩,⟨(R Z1049 u5 5),(R (R Z2141 u44 44) u58 58),Z3359,Z4041⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4131,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1390,Z2407,Z3708⟩,⟨Z599,Z1606,Z2788,Z3897⟩,⟨Z833,(R u37 Z1906 37),(R u121 Z3138 121),Z3970⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z2193 u44 44) u59 59),Z3433,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4080 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1187,Z2299,Z3524⟩,⟨⟨(R u65 Z430 65),Z4157,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1473,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3761⟩,⟨(R Z703 u94 94),Z1728,Z2837,Z3921⟩,⟨Z947,(R u101 (R u71 Z1997 71) 101),Z3263,Z3992⟩⟩,⟨⟨⟨Z155,Z4099,Z155,Z155⟩,(R u57 Z1250 57),Z2342,Z3602⟩,⟨(R u90 Z478 90),(R Z1525 u26 26),Z2650,Z3823⟩,⟨(R u71 Z745 71),Z1825,(R u121 Z2944 121),Z3939⟩,⟨(R Z994 u28 28),(R u121 Z2096 121),Z3319,Z4011⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4117,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z2381,Z3656⟩,⟨Z540,Z1571,Z2758,Z3877⟩,⟨Z780,(R u37 Z1885 37),(R u57 Z3106 57),(R Z3956 u56 56)⟩,⟨Z1060,Z2152,Z3384,Z4045⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4136 u56 56),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u90 Z1422 90),(R (R Z2456 u44 44) u64 64),Z3715⟩,⟨(R Z620 u5 5),(R (R Z1629 u28 28) u64 64),Z2793,Z3901⟩,⟨Z865,(R u37 Z1910 37),(R u121 Z3149 121),Z3974⟩,⟨(R (R Z1128 u82 82) u94 94),Z2217,Z3439,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4085,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1199,(R u101 Z2311 101),Z3534⟩,⟨⟨Z441,(R Z4163 u56 56),Z441,Z441⟩,(R Z1497 u94 94),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3776⟩,⟨(R u7 Z714 7),Z1755,(R Z2908 u116 116),Z3925⟩,⟨Z966,Z2022,(R u128 (R u124 Z3297 124) 128),Z3997⟩⟩,⟨⟨⟨Z160,(R Z4103 u100 100),Z160,Z160⟩,(R u121 (R u90 Z1265 90) 121),Z2347,Z3614⟩,⟨Z493,Z1556,(R (R Z2668 u56 56) u60 60),Z3833⟩,⟨Z761,(R Z1839 u44 44),(R u124 (R u121 Z3028 121) 124),Z3944⟩,⟨(R (R Z1020 u82 82) u116 116),(R u121 Z2109 121),Z3324,Z4016⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4121,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1355,Z2386,Z3665⟩,⟨Z548,Z1582,Z2771,Z3881⟩,⟨Z809,(R u101 Z1891 101),(R u57 Z3116 57),Z3961⟩,⟨Z1087,(R Z2164 u122 122),Z3390,Z4050⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4141,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u90 Z1431 90),(R u57 Z2490 57),Z3721⟩,⟨Z631,(R u37 (R u1 Z1666 1) 37),Z2797,Z3907⟩,⟨Z880,(R u37 Z1915 37),(R (R Z3179 u58 58) u64 64),Z3979⟩,⟨(R u7 Z1145 7),Z2221,Z3449,(R Z4067 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4072,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1167 71),(R u124 Z2261 124),Z3481⟩,⟨⟨(R u1 Z389 1),Z4147,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u124 (R u90 Z1436 90) 124),Z2541,Z3752⟩,⟨Z675,(R u101 (R u65 Z1698 65) 101),Z2806,Z3913⟩,⟨Z924,(R u101 Z1940 101),(R (R Z3209 u94 94) u122 122),Z3985⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4090,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1220,Z2330,Z3577⟩,⟨Z455,Z1508,(R Z2616 u59 59),Z3789⟩,⟨(R u7 Z723 7),Z1787,(R u57 Z2927 57),Z3930⟩,⟨Z973,Z2064,(R u128 Z3304 128),Z4003⟩⟩,⟨⟨⟨Z261,(R Z4108 u100 100),Z261,Z261⟩,(R u121 Z1276 121),Z2368,Z3620⟩,⟨Z503,Z1562,(R u37 Z2712 37),Z3861⟩,⟨Z772,(R u37 Z1873 37),(R u121 Z3039 121),Z3949⟩,⟨Z1032,Z2126,Z3338,(R Z4038 u100 100)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4128,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1366 u28 28) u59 59),Z2401,Z3690⟩,⟨(R (R Z570 u28 28) u44 44),Z1595,Z2783,Z3886⟩,⟨(R u1 Z823 1),(R u101 Z1899 101),(R u121 Z3132 121),Z3967⟩,⟨Z1100,Z2170,Z3425,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4077,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1174 71),(R u37 Z2291 37),Z3509⟩,⟨⟨(R u65 Z415 65),Z4152,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1468,(R Z2565 u58 58),Z3758⟩,⟨Z685,Z1724,(R Z2829 u56 56),Z3918⟩,⟨Z940,(R u37 (R u7 Z1973 7) 37),(R (R Z3234 u59 59) u64 64),Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4094,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1233,Z2339,Z3591⟩,⟨(R u90 Z472 90),Z1515,(R (R Z2642 u113 113) u116 116),Z3816⟩,⟨(R u71 Z739 71),Z1817,(R u121 Z2938 121),Z3936⟩,⟨Z989,(R u57 Z2076 57),(R u128 (R u124 Z3309 124) 128),Z4008⟩⟩,⟨⟨⟨Z287,Z4114,Z287,Z287⟩,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2376,Z3652⟩,⟨Z529,Z1566,(R u101 Z2742 101),Z3874⟩,⟨Z776,(R u37 Z1879 37),(R u128 (R u124 Z3097 124) 128),Z3953⟩,⟨Z1051,(R Z2142 u58 58),Z3372,Z4042⟩⟩,⟨⟨⟨Z334,Z4132,Z334,Z334⟩,Z1391,Z2408,Z3710⟩,⟨Z602,Z1609,Z2790,Z3898⟩,⟨(R u65 Z849 65),(R u37 Z1907 37),(R u121 Z3142 121),Z3971⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z2194 u44 44) u59 59),Z3434,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4082,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1193,(R u101 Z2304 101),Z3527⟩,⟨⟨(R u65 Z431 65),(R Z4158 u56 56),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1494 u94 94),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3762⟩,⟨(R Z704 u94 94),Z1730,Z2856,Z3922⟩,⟨Z952,(R u101 (R u71 Z1999 71) 101),(R u128 (R u124 Z3291 124) 128),Z3993⟩⟩,⟨⟨⟨Z156,Z4100,Z156,Z156⟩,(R u57 Z1251 57),Z2343,Z3604⟩,⟨(R u90 Z482 90),Z1553,Z2651,Z3824⟩,⟨(R u71 Z748 71),Z1830,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3940⟩,⟨(R Z995 u28 28),(R u121 Z2100 121),Z3321,Z4012⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4118,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2382,Z3660⟩,⟨Z541,Z1572,Z2760,Z3878⟩,⟨Z788,(R u37 (R Z1888 u5 5) 37),(R u57 Z3110 57),Z3958⟩,⟨(R Z1072 u69 69),Z2156,Z3385,(R Z4046 u56 56)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4138,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u90 Z1423 90),(R (R Z2458 u44 44) u64 64),Z3716⟩,⟨(R Z621 u5 5),(R (R Z1631 u28 28) u64 64),Z2794,Z3902⟩,⟨Z868,(R u37 Z1911 37),(R u121 Z3150 121),Z3975⟩,⟨(R u7 Z1135 7),Z2218,Z3443,Z4064⟩⟩⟩,⟨⟨⟨⟨Z61,Z4086,Z61,Z61⟩,(R Z1205 u56 56),(R u101 Z2316 101),Z3545⟩,⟨⟨Z444,(R Z4164 u56 56),Z444,Z444⟩,(R Z1498 u94 94),Z2594,Z3778⟩,⟨(R u7 Z716 7),(R (R Z1760 u66 66) u100 100),(R u57 Z2923 57),Z3926⟩,⟨Z968,Z2026,(R u128 Z3298 128),Z3998⟩⟩,⟨⟨⟨Z161,(R Z4104 u100 100),Z161,Z161⟩,(R u121 (R u90 Z1268 90) 121),Z2348,Z3615⟩,⟨Z496,Z1557,Z2700,Z3835⟩,⟨Z764,(R Z1840 u44 44),(R u124 (R u121 Z3029 121) 124),Z3945⟩,⟨(R (R Z1022 u82 82) u116 116),Z2112,Z3327,Z4034⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4122,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1358,Z2388,Z3666⟩,⟨Z551,Z1590,Z2773,Z3882⟩,⟨Z810,(R u101 Z1892 101),(R u57 Z3117 57),Z3963⟩,⟨Z1089,(R Z2166 u122 122),Z3397,Z4051⟩⟩,⟨⟨⟨Z360,Z4142,Z360,Z360⟩,(R u90 Z1432 90),(R u57 Z2493 57),Z3722⟩,⟨Z635,(R u37 (R u1 Z1672 1) 37),Z2798,Z3908⟩,⟨Z917,(R u101 Z1936 101),(R (R Z3180 u58 58) u64 64),Z3980⟩,⟨(R u7 Z1148 7),Z2222,Z3452,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4073,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1169 71),(R u124 Z2265 124),Z3485⟩,⟨⟨(R u1 Z392 1),Z4148,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u124 Z1438 124),Z2560,Z3754⟩,⟨Z678,(R u101 (R u65 Z1703 65) 101),Z2817,Z3914⟩,⟨Z926,Z1958,Z3211,Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4091,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1221,Z2332,Z3578⟩,⟨Z458,Z1509,(R Z2618 u59 59),Z3791⟩,⟨(R u7 Z725 7),Z1791,(R u57 Z2928 57),(R Z3931 u56 56)⟩,⟨Z976,(R u57 Z2067 57),(R u128 Z3305 128),Z4004⟩⟩,⟨⟨⟨Z264,(R (R Z4110 u56 56) u100 100),Z264,Z264⟩,(R u121 Z1277 121),Z2370,Z3635⟩,⟨Z509,Z1563,(R u37 Z2716 37),Z3866⟩,⟨Z773,(R u37 Z1874 37),(R u121 Z3040 121),Z3950⟩,⟨(R Z1046 u5 5),(R (R Z2138 u44 44) u58 58),Z3339,Z4039⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4129,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1388,Z2404,Z3696⟩,⟨(R (R Z571 u28 28) u44 44),Z1603,Z2784,Z3895⟩,⟨(R u1 Z827 1),(R u101 Z1901 101),(R u121 Z3136 121),(R Z3968 u100 100)⟩,⟨Z1101,Z2188,Z3427,Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4078,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1182,(R u37 Z2294 37),Z3510⟩,⟨⟨(R u65 Z418 65),(R Z4154 u56 56),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1469,(R Z2566 u58 58),Z3759⟩,⟨(R Z701 u94 94),Z1726,(R Z2830 u56 56),Z3919⟩,⟨Z942,(R u37 (R u7 Z1974 7) 37),(R (R Z3236 u59 59) u64 64),Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4095 u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1235,Z2340,Z3593⟩,⟨Z473,Z1516,(R (R Z2643 u113 113) u116 116),Z3820⟩,⟨(R u71 Z740 71),Z1819,(R u121 Z2940 121),Z3937⟩,⟨(R Z991 u28 28),(R u57 Z2080 57),(R u128 Z3314 128),Z4009⟩⟩,⟨⟨⟨Z293,Z4115,Z293,Z293⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),Z2378,Z3653⟩,⟨Z535,Z1568,(R Z2748 u113 113),Z3875⟩,⟨Z777,(R u37 Z1880 37),(R u124 (R (R Z3102 u116 116) u122 122) 124),Z3954⟩,⟨Z1054,(R (R Z2143 u44 44) u58 58),Z3373,Z4043⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4133,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1392,Z2432,Z3712⟩,⟨Z605,Z1614,Z2791,Z3899⟩,⟨(R u65 Z851 65),(R u37 Z1908 37),(R u121 Z3143 121),Z3972⟩,⟨(R Z1125 u82 82),(R (R Z2195 u44 44) u59 59),Z3436,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4083,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1194,(R u101 Z2307 101),Z3528⟩,⟨⟨Z436,Z4160,Z436,Z436⟩,(R Z1495 u94 94),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3763⟩,⟨(R u7 Z707 7),Z1732,(R u128 Z2887 128),Z3923⟩,⟨Z958,(R u101 (R u71 Z2000 71) 101),(R u128 (R u124 Z3295 124) 128),Z3994⟩⟩,⟨⟨⟨Z158,Z4101,Z158,Z158⟩,(R u57 Z1253 57),Z2345,Z3610⟩,⟨(R u90 Z485 90),Z1554,Z2657,Z3825⟩,⟨(R u71 Z749 71),Z1831,(R u124 (R u121 Z3026 121) 124),Z3941⟩,⟨(R Z996 u28 28),(R u121 Z2102 121),Z3322,(R Z4013 u56 56)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4119,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1341,Z2383,Z3661⟩,⟨Z546,Z1579,Z2762,Z3879⟩,⟨Z799,(R u101 Z1889 101),(R u57 Z3111 57),Z3959⟩,⟨Z1076,Z2158,Z3386,Z4048⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4139,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u124 (R u90 Z1424 90) 124),(R (R Z2460 u44 44) u64 64),Z3718⟩,⟨(R Z625 u5 5),(R (R Z1632 u28 28) u64 64),Z2795,Z3905⟩,⟨Z876,(R u37 Z1912 37),Z3155,(R Z3976 u56 56)⟩,⟨(R u7 Z1137 7),Z2219,Z3445,Z4065⟩⟩⟩,⟨⟨⟨⟨Z88,Z4087,Z88,Z88⟩,Z1209,(R u101 Z2320 101),Z3572⟩,⟨⟨Z447,Z4167,Z447,Z447⟩,Z1502,Z2601,Z3780⟩,⟨(R u7 Z719 7),(R (R Z1761 u66 66) u100 100),(R u57 Z2924 57),Z3927⟩,⟨Z969,Z2029,(R u128 (R u124 Z3301 124) 128),Z4000⟩⟩,⟨⟨⟨Z164,(R Z4105 u100 100),Z164,Z164⟩,(R u121 (R u90 Z1270 90) 121),Z2349,Z3616⟩,⟨Z497,Z1558,(R u37 Z2703 37),Z3837⟩,⟨Z768,(R Z1842 u44 44),(R u121 Z3036 121),Z3946⟩,⟨Z1023,Z2117,Z3328,Z4035⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4123,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1363 u28 28) u59 59),Z2392,Z3668⟩,⟨Z557,Z1591,(R Z2776 u56 56),Z3883⟩,⟨Z811,(R u101 Z1895 101),(R u57 Z3118 57),Z3964⟩,⟨Z1092,(R Z2167 u122 122),Z3401,Z4052⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4143 u56 56),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u124 (R u90 Z1433 90) 124),(R u57 Z2497 57),Z3724⟩,⟨Z644,(R u37 (R u1 Z1677 1) 37),Z2799,Z3909⟩,⟨Z919,(R u101 Z1937 101),(R (R Z3181 u58 58) u64 64),Z3982⟩,⟨(R u7 Z1149 7),(R u124 Z2252 124),Z3458,Z4069⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
