import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2375156 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102265856147496) (lf 155653) (lf 155653)) (lf 11068316684945203691532) (lf 123709622509781) (lf 3187075)) (node (node (lf 253969) (lf 13422362691) (lf 253969) (lf 253969)) (lf 1126004372998078634) (lf 53332690034775) (lf 3506473)) (node (lf 7896026202252887867526) (lf 55530236715013) (lf 128108608659657) (lf 3359067)) (node (lf 8265006124671624773784) (lf 14832738501) (lf 679987) (lf 11543085063))) (node (node (node (lf 9592613182895642705925) (lf 11543273516) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 12819243183) (lf 136904298930329) (lf 3178761)) (node (node (lf 2214731789) (lf 16912449603) (lf 2214731789) (lf 2214731789)) (lf 4362592315) (lf 53332690051105) (lf 3391803)) (node (lf 1270064574955216914) (lf 12027628456416746422278) (lf 16040960235) (lf 3309923)) (node (lf 11611218085) (lf 6510223437) (lf 16577781975) (lf 14362001415))) (node (node (node (lf 1630343) (lf 13893025846) (lf 1630343) (lf 1630343)) (lf 3691405331) (lf 14967070931) (lf 3277079)) (node (node (lf 1269907) (lf 15302516836) (lf 1269907) (lf 1269907)) (lf 105015911309487) (lf 1859683) (lf 3227973)) (node (lf 6375596059) (lf 8560262142083443769540) (lf 8389501005) (lf 3359091)) (node (lf 127005875364007) (lf 6107586579) (lf 16980599019) (lf 105563317338136))) (node (node (node (lf 110512261177481) (lf 125356808634426) (lf 110512261177481) (lf 110512261177481)) (lf 1396149973036613654) (lf 139103053766869) (lf 3293473)) (node (node (lf 30238247673875) (lf 15436873824) (lf 30238247673875) (lf 30238247673875)) (lf 140750441808032) (lf 130307766132933) (lf 3440973)) (node (lf 53328528793625) (lf 1794243) (lf 1135037413930598572) (lf 3441021)) (node (lf 1044928033423917192) (lf 990910679573217476) (lf 139105000063196) (lf 12483526714)))) (node (node (node (node (lf 1106053) (lf 109962437656616) (lf 1106053) (lf 1106053)) (lf 97318390292621) (lf 136904298930391) (lf 3252619)) (node (node (lf 9961593105864873607174) (lf 14227767363) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35738222026797) (lf 53332690001951) (lf 3309867)) (node (lf 153933775577110) (lf 97926090784102505085681668) (lf 128108608430249) (lf 3211615)) (node (lf 6644080675) (lf 15906480269) (lf 2023635) (lf 12483354682))) (node (node (node (lf 13221601413) (lf 116559775957036) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 9150593986187708924056) (lf 3211535)) (node (node (lf 5436088337) (lf 117661166649416) (lf 5436088337) (lf 5436088337)) (lf 34638576148527) (lf 1585320401457348640) (lf 3277117)) (node (lf 120409073885339) (lf 8486430125394151096454) (lf 16846282987) (lf 3457381)) (node (lf 125905424130181) (lf 6510223377) (lf 3080313) (lf 15301640199))) (node (node (node (lf 40133852209157) (lf 125356540198966) (lf 40133852209157) (lf 40133852209157)) (lf 1532083) (lf 53332555817045) (lf 3424537)) (node (node (lf 1286291) (lf 16913129596) (lf 1286291) (lf 1286291)) (lf 1581121) (lf 15504023779) (lf 3375433)) (node (lf 86441664369572614550798358) (lf 8560262142083443769480) (lf 68726792429613) (lf 3375481)) (node (lf 1384489) (lf 14430134419) (lf 16846119099) (lf 10201194520))) (node (node (node (lf 7379454313395251101828) (lf 12885450816) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1107989974220161174) (lf 123709890863261) (lf 3227941)) (node (node (lf 47832447000599) (lf 16644882552) (lf 47832447000599) (lf 47832447000599)) (lf 680003) (lf 1044961022799544484) (lf 3342673)) (node (lf 53330676293649) (lf 1679437) (lf 1957999) (lf 3359103)) (node (lf 58827026571307) (lf 1540282755446358086) (lf 25636487230) (lf 13423050824)))) (node (node (node (node (lf 1597587) (lf 123156577386536) (lf 1597587) (lf 1597587)) (lf 1062944631225090188) (lf 136903762043033) (lf 3326211)) (node (node (lf 1695889) (lf 15033172035) (lf 1695889) (lf 1695889)) (lf 1423172670715281452) (lf 6376087583) (lf 3522861)) (node (lf 10805780631) (lf 125908377215173) (lf 136904835670185) (lf 3375457)) (node (lf 55528088969251) (lf 909391) (lf 2056371) (lf 1105987))) (node (node (node (lf 1105927) (lf 15436447788) (lf 1105927) (lf 1105927)) (lf 106114751783081) (lf 6241869851) (lf 3326223)) (node (node (lf 11879456905) (lf 136352864600136) (lf 11879456905) (lf 11879456905)) (lf 4228341791) (lf 141302345490593) (lf 3408193)) (node (lf 14832345243) (lf 44535120437257) (lf 8389501035) (lf 3195245)) (node (lf 1026915284316102788) (lf 941365585509941392) (lf 3080313) (lf 16644104312))) (node (node (node (lf 40134926016521) (lf 105565599039546) (lf 40134926016521) (lf 40134926016521)) (lf 12550824083) (lf 68725987057749) (lf 3195163)) (node (node (lf 1253509) (lf 15436775508) (lf 1253509) (lf 1253509)) (lf 1441187619047702560) (lf 55531981545509) (lf 3490121)) (node (lf 10671579287) (lf 876635) (lf 139104127639781) (lf 3473785)) (node (lf 1333088032240467976) (lf 1531274456545771588) (lf 208915598770268) (lf 123155503644696))) (node (node (node (lf 42334217674757) (lf 13893107776) (lf 42334217674757) (lf 42334217674757)) (lf 1531963) (lf 139103053652125) (lf 3227943)) (node (lf 84023517546408279781031942) (lf 1728707) (lf 128108608413863) (lf 3424597)) (node (lf 106113677910173) (lf 6241755205) (lf 131407344681134) (lf 3506559)) (node (lf 10994520702001000833058) (lf 119311441748167) (lf 141304224751809) (lf 14362574934)))) (node (node (node (node (lf 2483101701) (lf 138549740404776) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 119311307448473) (lf 3449251)) (node (node (lf 1695903) (lf 1884227) (lf 1695903) (lf 1695903)) (lf 1564735) (lf 1008928926708908190) (lf 3473719)) (node (lf 1269787) (lf 125908377182341) (lf 7315742763) (lf 3514795)) (node (lf 55528088969221) (lf 1958095) (lf 1126035161941164210) (lf 1105999))) (node (node (node (lf 581639) (lf 105565330604086) (lf 581639) (lf 581639)) (lf 797232803100295312) (lf 14967087323) (lf 3391763)) (node (node (lf 1204243) (lf 14362992726) (lf 1204243) (lf 1204243)) (lf 106115691405487) (lf 9445746397716005191840) (lf 3522881)) (node (lf 2214846487) (lf 1477224663142137864) (lf 68726792478765) (lf 3441009)) (node (lf 10846892702916925472774) (lf 6107603027) (lf 140754200477928) (lf 92369177608216))) (node (node (node (lf 110511187370117) (lf 13893058618) (lf 110511187370117) (lf 110511187370117)) (lf 34638307581975) (lf 12839492374438441861196) (lf 3359007)) (node (node (lf 1745029) (lf 125358687682646) (lf 1745029) (lf 1745029)) (lf 106115624206496) (lf 1603336999258325028) (lf 3244363)) (node (lf 14966579351) (lf 1794253) (lf 139104127590573) (lf 3219847)) (node (lf 97318121824421) (lf 186923151433796) (lf 141304224768237) (lf 138548666662936))) (node (node (node (lf 112711552966797) (lf 125357211287616) (lf 112711552966797) (lf 112711552966797)) (lf 11584834534455803985946) (lf 9298167940976811278492) (lf 3375401)) (node (lf 118209782145171) (lf 55530505183301) (lf 9076843046387410583718) (lf 3359063)) (node (lf 123708011454621) (lf 100344827939109294114897932) (lf 24696963152) (lf 1277959)) (node (lf 129205167038635) (lf 9076798002144061571222) (lf 141304157634752) (lf 16644276344))))) (node (node (node (node (node (lf 286725) (lf 105564391079976) (lf 286725) (lf 286725)) (lf 11068532857727317475340) (lf 119311441764553) (lf 3195139)) (node (node (lf 385041) (lf 13423370312) (lf 385041) (lf 385041)) (lf 1126004372998078618) (lf 6510338139) (lf 3522857)) (node (lf 1253401) (lf 55531042086981) (lf 128108608659625) (lf 3178845)) (node (lf 8265006124671490523280) (lf 15906480325) (lf 203416228479026) (lf 11543830572))) (node (node (node (lf 1122437) (lf 13087637548) (lf 1122437) (lf 1122437)) (lf 16040468655) (lf 136903761928345) (lf 3326217)) (node (node (lf 5435957261) (lf 16913031292) (lf 5435957261) (lf 5435957261)) (lf 4362592311) (lf 53332689952801) (lf 3178813)) (node (lf 1270064576834289691) (lf 12027664488512300269574) (lf 15906726115) (lf 3342691)) (node (lf 125905692598437) (lf 6510223433) (lf 16577781943) (lf 14362402902))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (lf 3959840803) (lf 14967070875) (lf 3326231)) (node (node (lf 1728659) (lf 1884239) (lf 1728659) (lf 1728659)) (lf 105015911309471) (lf 7181475939) (lf 3211591)) (node (lf 4228112407) (lf 7969930299079227113608) (lf 8389500973) (lf 3391859)) (node (lf 819750800968704134) (lf 102157552558725185994768402) (lf 16980599003) (lf 10201096216))) (node (node (node (lf 110512261243017) (lf 15436562490) (lf 110512261243017) (lf 110512261243017)) (lf 105015642742935) (lf 139103053766813) (lf 3326241)) (node (node (lf 47830433718291) (lf 138553498501216) (lf 47830433718291) (lf 47830433718291)) (lf 1597507) (lf 130307766132901) (lf 3178833)) (node (lf 35736342700049) (lf 1925315) (lf 1067481769849749676) (lf 3473789)) (node (lf 1044931881915957384) (lf 1761367) (lf 140754468831452) (lf 12886179904)))) (node (node (node (node (lf 1204357) (lf 13892911144) (lf 1204357) (lf 1204357)) (lf 130303739125901) (lf 123709622509721) (lf 3260675)) (node (node (lf 1187975) (lf 14228676692) (lf 1187975) (lf 1187975)) (lf 68723839311931) (lf 6510338079) (lf 3326251)) (node (lf 153933305790472) (lf 97926681079912863791333380) (lf 136904835899593) (lf 3277151)) (node (lf 2886000675) (lf 663631) (lf 2023603) (lf 12885426183))) (node (node (node (lf 1351813) (lf 117659287601196) (lf 1351813) (lf 1351813)) (lf 16040452263) (lf 1794139) (lf 3244303)) (node (node (lf 10035389081661512712200) (lf 123158724870216) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 34638576148511) (lf 1585320401457250336) (lf 3309885)) (node (lf 120409073868947) (lf 8486466157489704943750) (lf 16040943787) (lf 3359083)) (node (lf 11611185285) (lf 101553310987325458780586000) (lf 3080313) (lf 15301927012))) (node (node (node (lf 40134925950981) (lf 15436529718) (lf 40134925950981) (lf 40134925950981)) (lf 1466515) (lf 68725987057755) (lf 3473689)) (node (node (lf 1745043) (lf 117661971955796) (lf 1745043) (lf 1745043)) (lf 35738356260897) (lf 15772459235) (lf 3408201)) (node (lf 10805829787) (lf 876621) (lf 59930162339885) (lf 3408249)) (node (lf 22542605918217) (lf 8043744303020015894674) (lf 1135045110511911098) (lf 13892780056))) (node (node (node (lf 1155085) (lf 13087801408) (lf 1155085) (lf 1155085)) (lf 1107986125593821334) (lf 139103322218653) (lf 3309861)) (node (node (lf 47832446984211) (lf 16913318012) (lf 47832446984211) (lf 47832446984211)) (lf 811075) (lf 1062975421309026468) (lf 3277139)) (node (lf 10625612834976808763408) (lf 5436448837) (lf 909419) (lf 3383707)) (node (lf 32438613270563) (lf 1540282755446358038) (lf 25636356158) (lf 1278031)))) (node (node (node (node (lf 106662426886276) (lf 125355600674856) (lf 106662426886276) (lf 106662426886276)) (lf 1062946280693858444) (lf 123709622493385) (lf 3350935)) (node (node (lf 1302663) (lf 15033983072) (lf 1302663) (lf 1302663)) (lf 1423205656265465914) (lf 6376054815) (lf 3359031)) (node (lf 119307280507017) (lf 117111478853765) (lf 1049465172316979368) (lf 3408225)) (node (lf 55528357404707) (lf 1712335) (lf 1859795) (lf 1597575))) (node (node (node (lf 73735) (lf 136350985551916) (lf 73735) (lf 73735)) (lf 106114751766697) (lf 6376087635) (lf 3457297)) (node (node (lf 14026940553) (lf 138551887888456) (lf 14026940553) (lf 14026940553)) (lf 4228309039) (lf 123709890961569) (lf 3440961)) (node (lf 14832378013) (lf 1477224663142154308) (lf 7315742765) (lf 3285391)) (node (lf 1368103) (lf 1008921229322190992) (lf 141303956299993) (lf 16912449543))) (node (node (node (lf 40134926082057) (lf 12482797626) (lf 40134926082057) (lf 40134926082057)) (lf 1458340) (lf 68725987057741) (lf 3244315)) (node (node (lf 1745049) (lf 136353669906516) (lf 1745049) (lf 1745049)) (lf 175926223028256) (lf 59930162274341) (lf 3539273)) (node (lf 12819095707) (lf 12175328519692063703106) (lf 130307900350637) (lf 3506553)) (node (lf 1333088032240467976) (lf 186923151433810) (lf 208915598770236) (lf 125354526933016))) (node (node (node (lf 1207006482650996740) (lf 116561118134336) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 34638710399019) (lf 9298167940976811344076) (lf 3260711)) (node (lf 118207768879251) (lf 1859779) (lf 9076870068535266394310) (lf 3473749)) (node (lf 123708011454623) (lf 7315497029) (lf 7449976913) (lf 3539327)) (node (lf 10994736874783114616866) (lf 119311441649815) (lf 141304224555201) (lf 15033663584)))) (node (node (node (node (lf 4630585349) (lf 100067101294636) (lf 4630585349) (lf 4630585349)) (lf 7449600047) (lf 136903762026649) (lf 3482023)) (node (node (lf 927837191354318982) (lf 1884355) (lf 927837191354318982) (lf 927837191354318982)) (lf 35738356244535) (lf 1004422578034032798) (lf 3506487)) (node (lf 50031738740763) (lf 7822338331541218279556) (lf 7449960547) (lf 3539297)) (node (lf 55528357404677) (lf 1712209) (lf 16712130791) (lf 1695879))) (node (node (node (lf 1122439) (lf 12214362166) (lf 1122439) (lf 1122439)) (lf 864788446912544912) (lf 14832853203) (lf 3490067)) (node (node (lf 1812127763) (lf 15033172047) (lf 1812127763) (lf 1812127763)) (lf 106115691405471) (lf 9445746397716005126304) (lf 3547567)) (node (lf 4228128799) (lf 128107668906183) (lf 8389501029) (lf 3457393)) (node (lf 10846928735012479320070) (lf 5704933395) (lf 140754200477912) (lf 94568200896536))) (node (node (node (lf 110512261111941) (lf 116560715481146) (lf 110512261111941) (lf 110512261111941)) (lf 1396149973036711974) (lf 12839492372788973043788) (lf 3522847)) (node (node (lf 954848893111255172) (lf 15436791894) (lf 954848893111255172) (lf 954848893111255172)) (lf 140750441922736) (lf 13134568224772871192612) (lf 3260747)) (node (lf 14966841503) (lf 1925325) (lf 130307497500845) (lf 3375485)) (node (lf 128104447402149) (lf 119311307530437) (lf 139105067180253) (lf 11275567144))) (node (node (node (lf 918820095555379332) (lf 15436611648) (lf 918820095555379332) (lf 918820095555379332)) (lf 11584825526706189451290) (lf 9298154428528259072156) (lf 3408169)) (node (lf 118209782210711) (lf 42336097181701) (lf 9076870068535266164902) (lf 3408215)) (node (lf 123705863905425) (lf 14027432133) (lf 24696946768) (lf 1278087)) (node (lf 128654538801323) (lf 9076770979996205891734) (lf 141304157438144) (lf 16912711804))))) (node (node (node (node (node (lf 286739) (lf 11274838056) (lf 286739) (lf 286739)) (lf 11068532865973856010252) (lf 136903762043093) (lf 3219847)) (node (node (lf 385055) (lf 1597519) (lf 385055) (lf 385055)) (lf 1126004372998013082) (lf 53332690034719) (lf 3195179)) (node (lf 18143619768329) (lf 46734412128261) (lf 136904835915977) (lf 3277149)) (node (lf 2617548835) (lf 13758931085) (lf 2056439) (lf 12214255623))) (node (node (node (lf 13221568645) (lf 109962706092076) (lf 13221568645) (lf 13221568645)) (lf 11745452199) (lf 8265118743802991411352) (lf 3178765)) (node (node (lf 2214731785) (lf 13422420040) (lf 2214731785) (lf 2214731785)) (lf 4362592303) (lf 53332555735073) (lf 3195197)) (node (lf 102815008792731) (lf 127008023060679) (lf 15906726059) (lf 3391845)) (node (lf 11342749829) (lf 53331750363153) (lf 16577650871) (lf 15033171975))) (node (node (node (lf 22541129293829) (lf 117659958689846) (lf 22541129293829) (lf 22541129293829)) (lf 3959840787) (lf 9224371956933029675162) (lf 3375385)) (node (node (lf 10403111059) (lf 16644694136) (lf 10403111059) (lf 10403111059)) (lf 864796144299262110) (lf 6778806307) (lf 3227975)) (node (lf 6375596055) (lf 8560226109437932765320) (lf 7315497005) (lf 3539315)) (node (lf 1035923583082487942) (lf 14430150867) (lf 16980598971) (lf 13087473688))) (node (node (node (lf 6198790635083801870468) (lf 136351925076026) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 855784546461073558) (lf 139103322218709) (lf 3178789)) (node (node (lf 30238650343447) (lf 15436906596) (lf 30238650343447) (lf 30238650343447)) (lf 565315) (lf 1062977070778040516) (lf 3211601)) (node (lf 53328528744465) (lf 1925339) (lf 1135037413930401964) (lf 3506557)) (node (lf 1044931881915941000) (lf 47834326425623) (lf 7449862207) (lf 1278019)))) (node (node (node (node (lf 1597573) (lf 116559507521576) (lf 1597573) (lf 1597573)) (lf 130304007577765) (lf 136903762043081) (lf 3285391)) (node (node (lf 1302673) (lf 14362001475) (lf 1302673) (lf 1302673)) (lf 68723570860077) (lf 6376087639) (lf 3391789)) (node (lf 1261025489527685128) (lf 117111747322053) (lf 136904835899561) (lf 3318163)) (node (lf 1351717) (lf 647239) (lf 2056419) (lf 12886007872))) (node (node (node (lf 1613957) (lf 123156845821996) (lf 1613957) (lf 1613957)) (lf 16040583343) (lf 6376104027) (lf 3260687)) (node (node (lf 11879456909) (lf 125357748158536) (lf 11879456909) (lf 11879456909)) (lf 4228341815) (lf 1585320401323032608) (lf 3350935)) (node (lf 981871590655615122) (lf 1646665) (lf 1941613) (lf 3391851)) (node (lf 15369347237) (lf 123709085556937) (lf 3080313) (lf 1884295))) (node (node (node (lf 22541666230281) (lf 136351656640566) (lf 22541666230281) (lf 22541666230281)) (lf 12550856883) (lf 68725718605909) (lf 3490073)) (node (node (lf 1286297) (lf 123159530176596) (lf 1286297) (lf 1286297)) (lf 1441187619047702560) (lf 15772475619) (lf 3424585)) (node (lf 10805829783) (lf 876623) (lf 68726792233005) (lf 3424633)) (node (lf 1333088032240467976) (lf 1744981) (lf 2072701) (lf 116558433779736))) (node (node (node (lf 24740152582149) (lf 109964048269376) (lf 24740152582149) (lf 24740152582149)) (lf 1107989974220062870) (lf 139103053717709) (lf 3326245)) (node (node (lf 47832447049751) (lf 138555109113976) (lf 47832447049751) (lf 47832447049751)) (lf 1614019) (lf 1062977070777794724) (lf 3375445)) (node (lf 10625756950164884619280) (lf 6241787981) (lf 7449960495) (lf 3408255)) (node (lf 58826892337187) (lf 1540278906820018198) (lf 210014103650366) (lf 1695900)))) (node (node (node (node (lf 1089541) (lf 15436415016) (lf 1089541) (lf 1089541)) (lf 7449468971) (lf 136904298930389) (lf 3416479)) (node (node (lf 1433735) (lf 15301640259) (lf 1433735) (lf 1433735)) (lf 1423205656064114732) (lf 105784551419033653416149022) (lf 3408183)) (node (lf 10805780617) (lf 125907571875973) (lf 1925227) (lf 3440993)) (node (lf 24741763391493) (lf 1695943) (lf 1859763) (lf 13422362631))) (node (node (node (lf 188423) (lf 138550008840236) (lf 188423) (lf 188423)) (lf 106114751766673) (lf 6376087579) (lf 3490065)) (node (node (lf 11879587985) (lf 14227767375) (lf 11879587985) (lf 11879587985)) (lf 4228309023) (lf 141302345441441) (lf 3473729)) (node (lf 990879889489084556) (lf 1477220814650114056) (lf 68726792478821) (lf 3375473)) (node (lf 30239321546787) (lf 1728595) (lf 141303956185305) (lf 16912539772))) (node (node (node (lf 79791760533807327459983364) (lf 13087752250) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1499191) (lf 68725718556749) (lf 3277083)) (node (node (lf 1286277) (lf 138552693194836) (lf 1286277) (lf 1286277)) (lf 175926223011872) (lf 1603340847750594628) (lf 3162443)) (node (lf 14966579355) (lf 1695949) (lf 139104127639725) (lf 3539321)) (node (lf 162730472685576) (lf 186922681647172) (lf 208915598639164) (lf 15436283928))) (node (node (node (lf 95118293082253) (lf 117660629778496) (lf 95118293082253) (lf 95118293082253)) (lf 11584834534455804051498) (lf 8265136760400524181660) (lf 3309863)) (node (lf 100615985504407) (lf 1613893) (lf 9076870068535266394278) (lf 3490133)) (node (lf 106113677893785) (lf 5167947789) (lf 202317522370640) (lf 10200743943)) (node (lf 10994736881380318601250) (lf 9076798002144061571270) (lf 141303956119745) (lf 15302099044)))) (node (node (node (node (lf 4630618117) (lf 102266124582956) (lf 4630618117) (lf 4630618117)) (lf 11879702699) (lf 136904298930377) (lf 3514795)) (node (node (lf 1187857) (lf 16643981379) (lf 1187857) (lf 1187857)) (lf 35738356244527) (lf 1843297) (lf 3522871)) (node (lf 50031738707987) (lf 8412670172895966150788) (lf 7449960491) (lf 3195235)) (node (lf 10773096719422698307588) (lf 53331750395977) (lf 16712130775) (lf 14227767303))) (node (node (node (lf 1237127) (lf 13087719478) (lf 1237127) (lf 1237127)) (lf 3959873587) (lf 16846135515) (lf 3211543)) (node (node (lf 10109185075051814371347) (lf 15034081376) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 106115691372719) (lf 9445746397715736690848) (lf 3178821)) (node (lf 6375612447) (lf 128107668971721) (lf 7315693645) (lf 3482023)) (node (lf 100617059377319) (lf 6107619411) (lf 136905708339416) (lf 100065759117336))) (node (node (node (lf 92919001391241) (lf 117660227125306) (lf 92919001391241) (lf 92919001391241)) (lf 1396149973036711958) (lf 139103322218715) (lf 3178785)) (node (node (lf 1237015) (lf 136353804124246) (lf 1237015) (lf 1237015)) (lf 140750441922720) (lf 1603340847750348836) (lf 3293515)) (node (lf 1318945) (lf 1794255) (lf 139104127393965) (lf 3391869)) (node (lf 792726454291169416) (lf 14832836821) (lf 140754468946156) (lf 11544002604))) (node (node (node (lf 918828891648401540) (lf 136352327729216) (lf 918828891648401540) (lf 918828891648401540)) (lf 11584834533905444192282) (lf 9298167940976408625308) (lf 3424553)) (node (lf 6715326495144419672198) (lf 55531042054213) (lf 9076870067985174806694) (lf 3424599)) (node (lf 123708011454617) (lf 14832771277) (lf 811091) (lf 11274616839)) (node (lf 1417261) (lf 9076798002144061472918) (lf 141303889002688) (lf 94569274638376))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087604776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318390292645) (lf 123709622509769) (lf 3227907)) (node (node (lf 647215) (lf 1695939) (lf 647215) (lf 647215)) (lf 1126002723126591642) (lf 6510338135) (lf 3260715)) (node (lf 1261025489527685128) (lf 55531042021381) (lf 136904835915945) (lf 3162463)) (node (lf 2885984291) (lf 15906611405) (lf 2023651) (lf 12214919222))) (node (node (node (lf 11074117765) (lf 11543371820) (lf 11074117765) (lf 11074117765)) (lf 12819226795) (lf 9150593986187843240088) (lf 3162383)) (node (node (lf 5435957257) (lf 116561655005256) (lf 5435957257) (lf 5435957257)) (lf 4362592287) (lf 1585320401457348688) (lf 3244349)) (node (lf 102814874558611) (lf 7896134315035445444742) (lf 16040943843) (lf 3424613)) (node (lf 15369314469) (lf 5436416017) (lf 2039929) (lf 15033491552))) (node (node (node (lf 22541666164741) (lf 123157516910646) (lf 22541666164741) (lf 22541666164741)) (lf 1499315) (lf 1810525) (lf 3408153)) (node (node (lf 1253523) (lf 16912449615) (lf 1253523) (lf 1253523)) (lf 860289795624386718) (lf 13060772240729089523746) (lf 3342663)) (node (lf 6375858207) (lf 8560262138234951729288) (lf 68726792429645) (lf 3252619)) (node (lf 1035927981531652230) (lf 14698602707) (lf 16846250171) (lf 109961363914776))) (node (node (node (lf 7379382255801213173892) (lf 138550948364346) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1107989974220161190) (lf 139103322218701) (lf 3195173)) (node (node (lf 47830836387863) (lf 138553766936676) (lf 47830836387863) (lf 47830836387863)) (lf 581699) (lf 1062977070778040484) (lf 3244369)) (node (lf 53330676293657) (lf 1053962173398220994) (lf 1135037413527748780) (lf 3539325)) (node (lf 1400875) (lf 52232641372183) (lf 25636487262) (lf 1597596)))) (node (node (node (node (lf 1204359) (lf 117659019165736) (lf 1204359) (lf 1204359)) (lf 1062946280693907596) (lf 119311441666201) (lf 3293443)) (node (node (lf 1433745) (lf 14362894422) (lf 1433745) (lf 1433745)) (lf 68723839311917) (lf 52232909938719) (lf 3457325)) (node (lf 153933775577096) (lf 125907840344261) (lf 128108474212521) (lf 3342687)) (node (lf 24741763391523) (lf 778319) (lf 2056403) (lf 1597447))) (node (node (node (lf 13221798021) (lf 125355869110316) (lf 13221798021) (lf 13221798021)) (lf 106114751783085) (lf 6241869907) (lf 3293455)) (node (node (lf 10805715081) (lf 15436677192) (lf 10805715081) (lf 10805715081)) (lf 4228341807) (lf 141302345490641) (lf 3375425)) (node (lf 981886983952621714) (lf 44535120453701) (lf 7315742821) (lf 3441003)) (node (lf 15369281669) (lf 123709085524113) (lf 3080313) (lf 16643981319))) (node (node (node (lf 40133852274697) (lf 138550679928886) (lf 40133852274697) (lf 40133852274697)) (lf 12282388627) (lf 53332555767885) (lf 3522841)) (node (node (lf 14295474329) (lf 125358553464916) (lf 14295474329) (lf 14295474329)) (lf 175926223028284) (lf 1876069) (lf 3457353)) (node (lf 12819112095) (lf 876611) (lf 110016824868412175078228012) (lf 3449251)) (node (lf 162730472685604) (lf 51132995625029) (lf 68726792364093) (lf 117657945423896))) (node (node (node (lf 42334217707533) (lf 12885549120) (lf 42334217707533) (lf 42334217707533)) (lf 9076653868811560468630) (lf 139103053717661) (lf 3211559)) (node (lf 84023517438318590189256710) (lf 1630403) (lf 128108608643239) (lf 3391829)) (node (lf 10625756967207516225552) (lf 7315529805) (lf 909359) (lf 3441023)) (node (lf 58827831877675) (lf 1540282755446259734) (lf 141304224751841) (lf 14228357204)))) (node (node (node (node (lf 872488965) (lf 136350717116456) (lf 872488965) (lf 872488965)) (lf 4228243495) (lf 136903762026697) (lf 3424517)) (node (node (lf 1433759) (lf 15302418532) (lf 1433759) (lf 1433759)) (lf 1423205656265465900) (lf 123710025162911) (lf 3424567)) (node (lf 972865490711134344) (lf 125908377247941) (lf 7449976939) (lf 3490145)) (node (lf 55528357437477) (lf 1827023) (lf 1728691) (lf 13422878792))) (node (node (node (lf 319495) (lf 102266795671606) (lf 319495) (lf 319495)) (lf 106114751733905) (lf 12765570287955625000986) (lf 3358995)) (node (node (lf 14027202705) (lf 14228774996) (lf 14027202705) (lf 14027202705)) (lf 106115691405495) (lf 8302034753247350751392) (lf 3506497)) (node (lf 2214846491) (lf 1477224663142154248) (lf 59930565189677) (lf 3408241)) (node (lf 30239724216359) (lf 5839167571) (lf 1153058410315186392) (lf 10470227992))) (node (node (node (lf 79791760605864921497911300) (lf 109963645616186) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 34638307680279) (lf 12839366271999406669900) (lf 3326235)) (node (node (lf 1745053) (lf 123159664394326) (lf 1745053) (lf 1745053)) (lf 141300197744801) (lf 1603340847750594596) (lf 3195211)) (node (lf 12819095703) (lf 1679555) (lf 139104127590605) (lf 3187075)) (node (lf 162730472669192) (lf 1531274456545771588) (lf 1711436585126035516) (lf 136349643374616))) (node (node (node (lf 95118293049477) (lf 123158187999296) (lf 95118293049477) (lf 95118293049477)) (lf 11584834534455804051482) (lf 9298167940976811344028) (lf 3326247)) (node (lf 118209782161559) (lf 46734412161093) (lf 8781695141208057757862) (lf 3539285)) (node (lf 106113677893777) (lf 7315628109) (lf 24696963180) (lf 10201653272)) (node (lf 102816082665643) (lf 8191327264458147414166) (lf 141304157634784) (lf 1884316)))) (node (node (node (node (lf 4630814725) (lf 105564659515436) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 123709622395033) (lf 3547567)) (node (node (lf 1140957193) (lf 16644595832) (lf 1140957193) (lf 1140957193)) (lf 35738356244511) (lf 53332690051153) (lf 3359035)) (node (lf 1270046982769172498) (lf 1630279) (lf 13355938164705535475754) (lf 3228003)) (node (lf 10773348923200854310916) (lf 5436448841) (lf 16712130743) (lf 14228185172))) (node (node (node (lf 1368199) (lf 109963377180726) (lf 1368199) (lf 1368199)) (lf 3691405347) (lf 14832853147) (lf 3227927)) (node (node (lf 1237139) (lf 15301640271) (lf 1237139) (lf 1237139)) (lf 106115691372703) (lf 9445746396616225063072) (lf 3195205)) (node (lf 2080595991) (lf 128107132035209) (lf 7315693613) (lf 3539313)) (node (lf 127005875314855) (lf 5839151123) (lf 140754200363224) (lf 102264782405656))) (node (node (node (lf 110511187435657) (lf 123157785346106) (lf 110511187435657) (lf 110511187435657)) (lf 1396146124410372118) (lf 123709890977949) (lf 3211553)) (node (node (lf 17044108140563) (lf 138552827412566) (lf 17044108140563) (lf 17044108140563)) (lf 1153027620231053472) (lf 130307497681093) (lf 3342667)) (node (lf 35736342749209) (lf 1925327) (lf 1135037413930598604) (lf 3416479)) (node (lf 1044931881915957412) (lf 14832804037) (lf 140754468946140) (lf 12215091254))) (node (node (node (lf 139271) (lf 138551351017536) (lf 139271) (lf 139271)) (lf 855786745484361882) (lf 1826911) (lf 3457321)) (node (lf 7895918115861830975622) (lf 46734143692805) (lf 136904835916005) (lf 3490135)) (node (lf 123708011454609) (lf 15906513101) (lf 811059) (lf 11275395112)) (node (lf 59926403915789) (lf 9076798001593970114710) (lf 3162371) (lf 100066832859176))))))
set_option maxRecDepth 524288 in
private def p2375156 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11f61d1857a88ef11f41ac847693c7016c4f14a6d91f61752535c789013529a606e847f07f1299e03081e294cb0ef424083e88bff1d5c2ff80068d831d1c360474d8e9a1d3c39c4a6381ba0c7c1f64a6181c2042a4b7c96f07a104561fd83fd078e1262057c0af004604540334a5f88120fe236fc6df06a517ee2fd85ba94bb06cc1374a5b8a5a178252cc3a5066d295e2c984fc94ab0e8c4bdc5b112f61d32529c3b705fa0f544c384d494a3162c1294a4b88a20f4a166c29b047a0b3448dc91b148d0d261a484fb0086292a527c0e501c2243a526c4090b75292e0d981d49493174c4a4857a948f03a412e4993846a08bc04d472989aa264c394464f8a76174a324c74f0c91187e30f864e8c5318a40444a4582aa04ba4cfc5050b6d19fe4cf867e8c37186c33f4a4381121b8c3ab86269483247c2d74a3f837e099a51ec10f021201343024a3b8be216e21bec37f06fa178a4d0c1cf134219fa51cc59104a528de48881d68cfb1d3c33e4a358b2226a21c2c38509d5253e4a784ac9223244433e46ef874612b230ac61505fa1bba392c0f904d51b6636c83528ddf1bbc3928a1a9467059c518c053145f075c0878a2d8cfe1cf432546478c8e1bba515c97d0cf528a622385e2944f06341294a078b8216342c28a06944b03dc1fd4a238a22288621185bc943f12840844a1d85fa13720a8c1670211031606281509437136450cc57d07a9285e17e8978942b0bf41ec4a1381ee09a2508c2f507b1283e28585b6941b014c0874a0b884216ea504c5f10bc5281e27c84f3045615c2502c50309cd280e108811903ce09ea500c47f097527fe0ca81d693fb0a2416746db8e0a18361a9860d0db5181611e80e101ca001c30186050c5202240db82a904b505460a8812e93f3014c2d889f9021527ee2d8810913f31d4c326c7190c990c5618a84e893ef244432449dd8af20ccc2b4831f09f900964ee81a903c2139c2748383004a0c6a4fac3a3066d27ce07b826a93e313242d083250a0213e20c1c59b0a0a060a4dec2ad137a174a16fc08f046a0b1c16f49ef924a0b3a4f6c035006e097a36ac3a107520d4c03986d50eae189237cc76b0df127ae12682b7050527a6060843f0259279e124825293cb14ec47e49e3835207824f0c0b50135277e26483110a0213a24eec1a9063213a24edc0f50135276606987ee86270a8c167405980b20c4c1a346018c021b541a949d7875215ea4eac32b0a120c9a0c1c325133a164c27c4181830202340c149d38a2e146c26a49d182aa110c24c49cf876e0faa378c74f0de1270e156825c8587270c04d812505860a0a4e1c1f713850f5e1dc844d07ad27362d2826893970c941ff49c988d61eda4e3c7cd138b035c3db46d78dae0d4a4e1c2c10501270632183530c27184c36f4989857226224dfc4870bd526d60a58283050e053c4da41bd837a0b0413242018402081428c81f4875b0eb425f49bd8bd6251c3ad49bb88a212b24dcc2b704d126de2cf85bc936b089c04d49b3899213924d8c1ad135f156427349ad899213a230cc6190e9a16a24d5c1bf03c126a60d38252934f10844b549a593060d1c1a4830f0765268e39489a18b56267e30d8750933b0c942d083fa933715242e949998d720b524c8c59b0b3a0caa1bdc99106f5265e13489958b0a0a0a347c2050d1e174a4c9c73d0ec526461a48347061a0eca4c7c17d0842045a4c6c01313170bb4177834693130aec04d49878e521cf437949858b1609b24c1c393072a0d22347c7630e7a1a3a47bc8f70e492606118809a92ff15ec26e873712fb1d7c392437b86920d1c1bd831c92f712b430c871492f30edc1ea49778b5624a648982d28d731ae449485aa92eb0c9427c49738c7a19463ac86508d1b1d7c346494d929a1bba4b8c23303420772342c7590d0925be483874a92db0684417488b9116004a4b5c5ef0b7d25a63cf88b701351c9e3a7872690ab21543c480128d0f1ccc34349678846103c46e46738e6619ca4b2c769059d258e2cd84ff0b6d25864a3871092bf1654274495d923219e24adc59d080a16ea4acc2ad0bd51a4e349876b0c89255e04483530c521d6436b495584ce09ac0ab80fe92a7166c27f85b892a3249416a494f8d6e1c5e38c87168ebb1d744a6c75f0e25252e1e283fa9293248c39b4931928e1cd23b4c5e912621da249dc6b9127617aa34ec61f0d39251e3b58768928b091c13449438b8a16624a0c74f0e9924fe0a880c501f924f623f85e69277187c3b949398ede1a5e3a78696926f091c0df826709f213ec266822d0ae11bf63b7874f0df924d629685dc9267059c16949318ed61aba497c3c507e9191e3af86468e831d042c1492d8112015c31387570c4124ae36386318112184c31849298c3e1d5237ac4111151187630e86f4924f059c16885d5124b1ac4491c75f0eb9248620d85ba923f24643a4491d81d2042a48dc6af12331dac3494917817e09aa48ac00b0361244e3a689118e9e1aca487c0070112180c3ac86288c13001c303c6090c0d243639e87289217187c35c490987fe037412e49078ebe1bba482c00706a6181c3a386d892070edc2d7874b0c2a1bbc1e9447b86ca11ea480c74b0b5923fe00386130c2123f62e988fb8b5623e63ae88f78ebe1d2a47ac1a104a523ce0fd836386c6004a478c0e907d923be1f5858104b9) (q (ReplayFast.packedGroup 6 0x270c41e87e29547214443588669543014c4ca493785521e6a166c7f9111e24dc20e840d0fc21fcc3f88167059924de44787e1047a0a6c16786af1232291c3f884090fe6221e0b3888683d708f413a82770bd607ac21a86068fcf1f9c49b4a9f80221cba52fc5f10bde21da527c7fb138717c43f149b5836a27a24d2c52d0bc524de49b87f8932b042c349899093170bfc1ec49378fc61fec2f88806925715ec33e8738913f014c33c86c9113e0cdc19c82e7071a0bfc4f488a3836e075244fc1b5031e074a44dc38d12560c8a3f3c7df111e1f9a44bc47f0bd5223e3ee82890fc11f9e44787e10ff21edc11e829b059e1abc48c8a470fe21f9c3fb48938b36167446d488f8fba1f843fc87b70fb61fa4144829b00a60b3c359867d0fee075c0c681970fea13fc264888b89d2139c1c1831a910f221c14d885700a60b544fb810e910f0b4435786b312321924084810f008e014c0268881114a215c3cd823d13d206d412d48858bde12fc4b1839b0fa6220e29f857a90d717c441ec2dd05c208841638823811a08e2403c5df0b0a16ea3f3c99104b603740d981828f8b065c0eb479b847a06dc12d46eb85c61bac487479384660b620e2c24d04ca09a42d181c48f1f0fdc1fc85a106511dee26585988eef17243ab82828ed7130c3a0475f8b1626521e1c483090e1b7c30683c311fe1d66262874089ef13dc2c384fa8eaf04ac1b0474f80221cf23a3c0110e55181601a860486f726941bd47458b4624da3a1c0931369004e3d380128e671ed439947318eee1cc2397c7b10e5d1cb63c3872c8e571e34395473d8f3e222a390c7a30e411c7e3d6871e8e3b1dec38e47198f561c62386c77f0e191c1e3c187068e031e5c380473b872a270a1b3c79b06cd1bae3cc86ea8d5b00c435642ef80820bba171c79105c515c61ca857086570e541954327872a0c9a194c39506511bfe3cd86fe86470e341914321871a0c82191c2e706450c86173832086cf1e4c1b3400d801a0d9a008c01106cd004e44980128e67228c00947318f8a004a397c89f00251cb641e80128e5721ac0094721911e004a38fc89b00251c763f380128e33225c009470d900e004a383c82300251c0644180128dff221c00946eb910a004a356c78f00250d861b0801285df0bbc00942e385c6004a178c2f100250d5e1ab801285db0bb400942f385e6004a33bc6ad0ced19b6356866c8cc71ab433146578d5a195a321c6ad0c85188e356862286a71c341a940898e1a0222003c70d000d198638686608c171ccc30546378e8e18da338c7470ce119a63a386688c7f1d1c31f46c58e8e1b1231ac7590c691b5e3ac86d68c071d6430146e18eb21cc235fc7590d7d1a963ac86a48c2f1d5c30b46bb8eae1c1a0a4c6bb02911a0e35d86828d231aec34840218e9e0082366c74f0d9919663af86588c731d7c31c462b8ebe18aa350c75f0d4118be38c862e8c4f1c6431346dd8e321bfa368c7190da102ae39e80aa8d9f1cf439d465b8e7a1b3a31dc76b0c7510de3b584368c671dac31940bd8ed602f22c1c7450b0519663a185828a3f1cbc28f463b8e56147a31cc72d0a3d131e39084c68c6f1c7c26346358e3a131a21bc701086d0f0e37583c286f31b841bc43538dba0d4a0a4c65b029118ce32c8148817b18dc05e462f8c7602f2315c639017902ae31980aa8c4f18d405540898c5e022230bc6270111183e31580888043185c01040078c1e001a305c60b000d0dee4c5837a930300f44c049e9806a293a36ac38b0da90096006802485bf023416f42c3849a0b0a4dac099136924b6019892c932f09344cb49d58b3a297a0c1c40d0305016620c805893870bbc4ea41bd849a06f24c8c23d138506ee01b81ba837300dc0dc43c385d20f0a263c2eb098d0c2e172830a892b0e3c24a430985ca0c2202bc03300ad01560198054864700e4191432180720c821d5c38b075503c601a80f081df00d407749458b3e25122b8c2ef13210c6e176831a80d300ec034406580760192033c03b00cd0ec61c983b087670e4c1d940ff807a03fa07ec03d01f9071601f81c4838700fc0e141c7807e071a24cc39709310f2e17883ca87330e642b8449b872e126a195c2ef06550c9e177832686530bbc1944101807a0402057c03b015d04c609889e893a30e5c4e8493f807a24fa25bc397072612da54ec3ff11712a6e2d0832509e52a661db80e907d52a5e28b85e6850b0a140444a95823204d2301c603000d12de25b88bc95270bf419a4a9188a22a1a547c751121a137234fc76b0d3d280e50181348e831dac3a04723824209ea308c007098e184435687228ca7171c14046078242001c30386528d17251c3a4461383e60d4c309868a951b048400281f29517169407d826894d721645354a89849a171c0fc8280950f16ac47cc8f90ba12a16249848d12ad197632e8088865f129c19783e8950713242d084fc82d702240b5865d8c4e1d5c32e43fd811e023416343f787ee16241fe46678cde1d64333462d8b420c941fe42858e6618b213fc2850b2209fa21ec43d087e0a0a540c85f090e217218ec2ed063925be1db896f0b5929fe1db83d294fb06cc0ef4a7b87320e5427d4a798ad217a249ec5691279260616e82e102ae260253bc2bf057a026a53ac2f5068129ce11b898094e31be43a4447b86b611ea537c3b707d9) (ReplayFast.packedGroup 6 0x1da603e8ab0896f17bc42f816705460b4c35786b3128e1924506886310ae166c28285eb0bd211fc5408569081a2af2062c0c5075b03541cbc0c90e6104be03e8ab4818b031406a85ef053604bc166816705a61abc48c82cd02ce0a6c169823d148e1acc3248a0d072a10340648720872b032438042cd8192004a0f5c0c90e7904be2f781fd025e0a6c34a86990d36246434b86a10c36196c36e86af0ede07ac14d85e90bd624cc16643938242038408442cd87220a6c3d288910ade15ac169815f02c6022414286310d121c2c36382cd092a1b7c1db80e907da0c8402982f7073e0ce2166c23d086a09f40f981b5030e073a0f5c933119904be14d823d148e17bc4c8825b13da037407281b3036e04bc0f58933047a0a6c12d81b70366264407280dd13da291c44888bb11ae23840c188ab05a6014c0b18aad050a226c17f870b066a1b243658947120e17ac1ec842d092907ae44986af0d661ad44a386490d9e17a42f5856908fe07ac0b38483059a17842c6858f07f2236c50684f50a0a22a2166c391112614b42b582cd111a15ec4eb832b8742255a166c3f707f2010450741eb912617bc3d388d7141e0fe2097c8cd119623440b3818305a6229c35786b300a6251c36685eb13ea11fc18f83f6818b177c2f1858d0b1e16142e085c30a5a15740f5807d025e03120f5c29b047a0e5c1c98395097622f40b382d30d5e24644c88a4701ba2a72097c29b002204bc177823d1322291c12d80dd0e421c7c0d9840907fe13f424c80970731031614d823d018a0e5c1ca84b707ea059c45c891b05a5031614d8011018a04be34c89190d2e1b3c357876f0af60b4c2f5839b02ce11fc25d8012818b08f45238aa681231f843db80910bde0a6c11e87f302ce0b4c35786b312321924523899104b628343f887f701ba06cc0c187e8800f1474003868903e5024600a87ed155601f62ef85e30b82170c2ae800c802b01f406a87e100fa005404887b68133166c4cf40918fba0a6c4fe86af128e1a7c48c823d111e26444f680e101ca1f940f5407d859a03141aa809101320d7403e8135019204ba062c0c5065620743df82a30ed217bc42f816705a61abc35989470c92283442b840d07591da62ef85e30b82170c557855706fe0e244308135032e032409781550976217c0b38a3305a6215c357840d128e0eb654085ea865708f414d87690f761f0c3ba89fd0d5e24644a383ad0bde0caa1d6c29b13fa1abc4a3869f12320a2411e85e30a5a0eb44c88887017604fc0ca81ea8ed3031414d87890bde1da435786b30d6a24644a3864914d21e6c412882d110b059c506479b85361e6c11e8a47132227b42f485eb01c2039452947898536177c2f185c10b861e2448c86970d5e1dbc4fe85eb08fe22141bf84bb0ed1221600887068f130a6c11e8a47132227b412d80e101ca06dc3c4882b081220b40b3840d0ed22094359864914191e264fe86af0d6a251c2f48a530bd5031644280c5007a00fc02087830f120a2411e829b059e1abc35989190cfa291c3d188930f5a060c1fd87970b2e014c51381d6910b1eec3df8289047a0a6c16786af0d6a24644a386cf0faa2214195c7d1132217ac1d68145090e120c05d812112e603ba062c0c50bde0cac42f816705460b4c35786b3128e1924431859b141a215c28285eb0bd211fc5408569157b0c9455dc4f30b260fd2195c29b0ed21abc35a8919128e0cac534c29b047a291c4c889ed04b617a42f580dd01c203940d981b714a620ac0c1883094a70e441d68119086a04d4090806b0caa19441428709009a058c05583a909290cae14d87690d5e24641954a2b8a5a15ea3b4c9fd126620b2195c29b047a264452380dd11261da4415832b11ad1da63b48a0f87920bc249fc053143a28ac0eb488785120eb416781190d6204d4346806b04091da61fd80c905dd0eb614482cf04ee1a84358432b8512221a062ca6904aa177c2f1858d0b1e16142e085c30b6e0a8c062876910ae014c195885d01d20eb434d864d02150eb62f1852d148e15fc431896314a62182195cabb127e056406480fc818b283c282856307060dfc1d68389026a0324062812f13a20fe4046832b00ca0d0a3b4c2a304aa1da448c86970d5e1dbc2f5847f097224fc55e848713fa20b255ec93311ad24fe2f183f907ea24fc194813512c60e242b14769847a0a8c523899104b603740d98abb10560c9c46d828909fa0b3c2b487689577178c1fd83f90652258c2b1837f071212fc4e8813494d3216c414823d05120a6c2ef82cf0b1e16143578919128e291c4c885eb14d2232a166c25505992ae62ef85e30b82170c2ae8a9e956f16ec2cd88ea955b0ab411e8991136a096a555caad0ff21edc3fd87e1047a0a6c55585ef0fe6059c16986af0d6624643248a47141a1fc420687e8955b1fe455687b6956b177c2f185c10b861574559c0110e612ab655687e09563177c2f185c10b861574557c01110a92ab611e829b0ff62aac2f787f302ce0b4c35786b31232251c3668a471322096c2f587f10fee03740d9847f03060fdc3f4831f13852aae2ef85e30b82170c2ae8aa980221c72553c5df0bc6163c2e085c30aba264400880dd0e420bbc1fd49c380a627d23f3c5df0bc617042e1855d0e9d0b363ed87df0fce1edc16689c30ff126d60db89b4954b1c2c24a49c38ff6))) (q (ReplayFast.packedGroup 6 0xa644a2891b01f200ac42a40278be200540108349107221ec52f85f107e221d401389bf0532251448d802b017e1caa013ca5f090e091c2cf85f10ee21b744e780dd04d209ac11482c502a61f8c09a891b004e1e6e064872a87e325cc2cf85f103fe0fc4029886c87e3297c2f8859f03fe21b41d183f110f20bf419c86cb0c37241c4be8a1a87e3297c2f8859f03fe21b41d182470f1a21c426484ff0f3616f41f983f104d61b4c0d9868303a10d261a4859b0b3e212a1a4c021069223844b9861a92ff23640cb882a9277132427f84e68c3725fc150861b1276141412389a50d5e1acc37c89470cfa28cc1db85e90ad2073c0d9826b14c613da519c2470f46073c0d9891712a924ee2f788a9127622aa515c1af062924ee1508487127626924bfc97f11c325cc15082470bde269435986490cfa073c0d9826b01ba05444704a0f8a1610342de497f92e625fa442c6b30c9222124bfc5ef0be2186c4bf85051156091c0b382a105a61acc324867d039e06cc503c26b135b03740a8497f83fe25fa30dc05303ae186c35a82a1134b17bc1698167133f1fcc06a82cc92ff22ac1238167054216f416986b30cfa073c0d9826b04ce03ec1f982c5045a13da4b9c18d1237091c12948e7835a094a1a4c5ef108e059c15082d30d5e1acc35a89470c9219f43678a0d109620fc1a489bf10890d26282840d064a0d2429685e10b1a170446bc4f309f208ae1158398869315dc2bd856907360d22460c325099227c445ec4f30456070a45dc53f074625fa45cc449089e1b7a44fc02b09c606c2432c39b09750e761d2839d00e1008601087bc907b15ac36b4021848e094c01580208f3713fc26482470b3e281c27c84f30b3207041cc83c905e214840d784e687e30c7c1f883330b320bd42ec84e4872f0c7c19941ff881a01b628285bc80430e5c3db4015802a07fc46a87d910ce23b4010806c8e8f183c364c6c506411a6e366873883070bf450d406d90ce060c03688e283070ab40c185bb0972167423f88df0d3317ac37e8a988307102420e88df116603a4550406d90ce21fc12a806d03fa20f2036c2ad047a231c3d9883510ca291c55b88df11d610344a988b311ce014c3cd83a306721b24365865b128e241c3a385eb09422852010c8ed10fe08f415688870bea238c46388a10f6622e434c8a471322096c46f88eb01ba03840d981b5030622cc1d1869b128e17ac2f484830ad60084036854500e11a6e322806f113d1a6646388a10f661a6434d86970d9e19343b7806f0bd617a42b580710a8a0e842bd48b990fe17d447182ad047a231c3d9883510ca291c4c8825b11be23ac06e81b3030622cc029879b07460ce436486cb0cb6251c48387470bd612841ec4865847a0ab4443869b0d2e19343b7806f0bd6122c30b8089050a1a8c3448655052e22ea0ffc01504aa07fc42888650be21da45514891801a2aba0ffc1ff0f4d0de62e185de860b003454f40ab918a01f455c40718906122c4ab406f809a05940874021932203840368aad032a0082036c04d02ca0ea4087864b015601bc0368904804326440728aad0c62011c36f83a1089e01c4182802106f121de02981d690df295c1ff482d821e042402689e8893f127c2bd41ff802a07fc41640bd8776038405e47e7916e01f43f344b7809a075a251c5df0b86230403e80110e310e4e1dd83d283ff0ab41c9825510d60e4c0ff8877096e08f42518a4710ea102425f84b9134a0e6c23f857b126217aa251c6990d2e1b3c3b785eb08fe12ec1cd8a2b0bc507fe40f84a30f1608f444381fe8d430044006872a896f08f42f88a5f0f16207c44384a303ff1a84523899104b621d443d80dd0366060c4368053074612dc3a3861b0d9e02ac0eb81ff0af51d1e3258a0c8d431a6c34b864d0ede28342f585e910da11fc243856910ea224c43d840d064a141455d44a3847a221c43788690f1605840b286310946291c4c8825b155a21d444d887b01ba04140d98195030621b44fa81d70d061b4a251c86f10d21a6434b86cf0ede17ac2f48483094615ac36f85450af50e4e15681fd041a17c41c98872841b178c2ef85910d420b8410682528d43177c2e185e30aba1554438807d0e8d0e4e2f88a5f112222f411e888710de21a43c587e30726291c4c8825b10ea21ec06e81b3030621b402983a3096e2834322864b0d3e02ac13b806b152912de029899101ca226c25b4393847a1a5434d869711721a84326876f0caa09dc2f58141086a0e4a45ec23d110e21bc3c5816102ca0a1404486310caa1a2436388bb148e264412d8875064621ec06e80e1020a06cc0c1886d13ea1b2434f894704ee17ac21a812091771a5434b86a10ede09dc13a85eb0bd210d428e8a8c912308f42f8888714be21bc3c58891052e08f4443886f10d21e2c35386a90d8a22e4523899104b621d4191887b01ba03840d981b50c12060c023886d096f043c25b89f491731a6c34b87170ede17ac2f4848b090615ac142860d0752113c256489182c2059414b86a50c51221e0db856f04b624e42f4482d84aa1f042f8886b0f9604ba00ac0150f4f1fe406a80c90e5d1da642c8768802b00543c447a58a7e28722dbc505081a16da3cdc2f505fa239c27f81ad13591e263fd80d5012112de32d864a818b0bdc19c409181921cca00ac0150122031442c87bf096e) (q (ReplayFast.packedGroup 6 0x15e214fc29f02be25da560c36d06d60f6255dca5b0af52ae63a985aa956b186438a4aa785e20bcc2cc47598dbe180447f86bd04861d641854a5f87160e3c255487b8ea21b3c3aa868300a60e8c0ea82190af1211e023801f03ad06260c481ce90171c0c36b46e18742113c25340438b5a1d243aa874b128e242c30f890710f22b1c13d804305920a842f585e9158a2afc370470387a60dc41ea4459957e185c14287030e1612541db897907a60dc422c46e19556169c54f856b0bfa18a4142849d1581010e02182cd8b5a1d5430f804d021e02a4085806f01061d2c483827b0e92251c56388790ea21b3c341857b03aa15e40eb8517030a0b342c0823d048a0f540dd801f0a9f180c33742cd830a09ec4a38919059a19043708a5f0c06007c0ca83d906ee153a320c66f0e122a5c0dd42cd830a0eec07083d50e8206ec26986350cdd0a5e05d80f10c7a194409040438b5a1d2c483827b0e92251c3aa861f158e21e4555897d12322a7c3148297154e27ec506810f0086011c55682cd0486091430142cd908e0a1432086170d7a18a413d85a7059a17f443d80f10c06240c4bc880b156921ee43680dd0776038c1ea887505ea101c43d8325068612bc1fb42cd848e17cc129802b05992a9e2d68749128e1d5430f8ac7155621e4550ca9f155d2a5e1568a470bd6204655f8494901709ec40884c507721d0214bc5ad0e92251c54f874b120e09ec3aa861f158e2aac4be818b02a909ee17482e507a905560878047141a21e430b86bd0c52246455d8aad1016240c0aa8978831716b43a58907140e1d5430f88790e92251c5638aab153e18a432886170d461d44367869f04f6160417483bb1542048414b8277055a16b43aa861f10f21d244a38ac715562a7c30b86a30ea21b3c3a58907140e18a413d82e915420a5c34f85810ca20eec09083b7050a190434180f10216011c5538ab9031523062d08501118109ee5038aab07a60f5422784a509420b942bd8a970dad062e002812104f6062c0e7429d853a0b3a564c6030e121252423c8390be6211a563cab113fa0422562c16305a52b0e0af814502112b0636b870b092a240c1b88978957f0ee421683d29577281c408462782ca189a21bc3b90892120c21b4ab98486063c0c3829704f5181e21a860693fb05144fe4ab78c2e18a435e860307760f4c1ea8ab586e20c2a558c13b027a17aa557c65d02dd181e05d860695570e441c785e695530ba41758740954f281c314860307760f4c22784a10dae15ac2f34627809a0ea4313480b8212043c503806f008e18a414286bf1022190440580f09547122c4fe4aa1907a14cc2a286d6907b15ec2bb83a110792a7e1578a8d8ade17a2408c8110b02090c12283d5060e180a408ca5f1466204450d4a5f8322066430183bb0e8213441ea484194661374408c3030dad202e1dd83d307aa0556227830a802b00544008819102e297c42087ff151a1ee40aa85e30bbe17042e180210aba1ff4144829a82ab059c40887db0bc6177c2e085c300420df41c484bf097604d42048155093500864058020949b167452648419002297c3ff8a8d1082200a546c7b90be217bc401881102ce2a3254ec56909e92a564c8869302a12a363ed829b051202463fe8091049619ce06a870c8123094c0d5809087e303a424383f085370a6c11e82d10d5e246434f89471322096c13a82770bd617a407080e50432062c21a8121037219cc32a4a6981921f6a531c53d0db1297e3ed891b00560246064870c80430034008870c802b00540108091109d01b620e806c81231fec48d802b0121295e14c82d8804300843d34a5385420b3a519c52f0986135a503c3b908920f4a500c56b0a5e15da4fec2b10bd52696187850109c9244626b81cf098206cc27a48e1926215da3f3c22d07311dc62e085510bc1128e15089fc8043005401084a310851d3e006874e8947216c3e687710fce128a3b8c59f0be217bc43988cd02ce0a8416986af0d66251c324867d0ee2232c46881ff114e014c36e48ab85c20b7415f8992913f06cc06e826e90e3167c2dc46a190e21a82442c00d155121e601a8033021521ae18f856909e5217e15282a70c1d0836379890d09b1009e4838a148043009c00a802110be0834251c59f094616e242fc839108308344354021804220dc2cf85b90ed2128e2f1889f12350d2601581b08043008425183488ee30a844df44a38ee2128a3f9c19709ad1b7612381d5036609ac06e810a8947177c2c885e30b3e246c2dd85b9031a138c01584a30d6619f40e781b301ff099c1358157017e03fa251c5df054217042f1852d0dba27f420e839500a6075c33d897d143a20bc2ae84a2872b0e543f447718bbe1644150859f123616ec0c68409081a00ac36e86b30c9219f40eb81cf00a606cc50388aa8dbb0b4c0b382cd859a1fca1a4c349108a178c2ef85c10b861914150855d06fa206c4fe86af128e26fc2f58a01108d0d262f185df0a5a17042e182a10c8a15742ab881b109227f40cb86b1109625f41a48a1d107d1916420800d00221cb22dbc167110a0b4a1a4c59d0b6d009e2f785f1002a0084013883710a2217c1a4885d1502059c123859f123606341f880dd04d209ac14c81b305a624440e743f1876e05441f586f90c890d262f885ef10c6214442f81670b3e07fc42b888505a6) (ReplayFast.packedGroup 6 0x1a0c3a4869f12322be43368001008e211c56a810b07aa25e409c858101e2048412c82768cdb19b42d8874b120e09ec3aa861f10f22c7447f4af9962e2be45594b1d8b621d2c48387550d0600141dd819f07aa21dc1854b0f8b621d5430f88790e96241c3a489470d3e246450689fb021e2aac581c04704f61b7c30086430d7a0c2c1ea89790b020eec57e80f1028604fe09f827695fb01340238aed05560aa44ab4af9809a011c57c8aad0fbd2be6026804701920354556872c8c8316c43a5890704f61d543418749128e246445f86df0dae19b454f889115ee013455981d703aa067c42383d50b02190254bc04d021521ee2d8874b12461d443678afb16362bf2302c23d15da0aac30486048f531d4c38b8b030e96241c3aa861f00de2be40b0887a8c5716c43a5892316361ea42678a97161e18aa58dc4550a821742315c5b10e96241c13d8749128e2aac146862b0a62173c1ec83d307720eec2d887550c3e21e434186df0c02198c35e8b1b0ccb01345598b0d108e199258dc5b10eaa1a0c0b78b0d027227e2315c5b10e96241c13d87550c3e21e43a886cf12461a0c2e88afb089a2c142b6857b0c561b5c55986e500a60eaa2b6c5b10ea21b3c57d87550c3e21e43a4869f0aee18ac2b6851d04862c6609d813704f92c5e1238b1584a62c4e0d781ad16231c1c06487dc961f133c2d8874b124611440b081650ba21504298887b8ea61c5c581874b120e2bfc3aa861f10f20f64503887a96070e2c1c784a690f71d5434189570c0221ec35e8b0c952f133c2d8874b120e1d5430f8749128e2a5c2a085310b9e2c0a332c7550d0617fc332819f10ed2c2e125872c96072bfc1e98b0107721af4555860095ff0ba417283d095f309ec5038b02952f16c43a589230ba2114422a85b10ea21b3c57d8afc8f5316c43a886cf0e96248c4838749128e2be457f8b0b0a8214c42e78b070f52225445f85b10e96241c3aa86830e92251c48c86df0dae19dc3848b0f153e2ac4557804d03aa075c0c281bb047a2a5a587c895117e180435e874b120e1d54341816102ca2bdc43d83d9161b211c1854b0b8f5222fc2e88451153e2ac4584caaf160b02a42bd4aff8b621d44367874b124614ec2e88451089a115457d8afe93db27b43c24aff8b621d2c4be8ae5120e1d5430f887904f618aa57cc5b10e96241c3aa861f15f22bfc2a085310b9e2c14583c3b907a52c1644a88bf1607180435e8b01941a043c1ec804706152bfe57c88bf0b621d2c49185d108a2115457ec5b10e92251c54f87550c3e2b343a886cf141a043c448804d002215ea57cc5b10ea21b3c3a589230a761744228844d08aa2be457dc38b072215d257cc5b10e9625f457287550c3e2b34483827b15f12b962628ae48c5716c43a886cf0eaa187c3a5857b0aee02a42b68139026e27e408583ab008e18aa508c52d0b9e2844275462b8dce182412283bb0c5515b60b78aaf0cbe15b436b4af98b621d4436787550c3e28344fd810f008e01342bd857707561b9c37286e30c121b5c06f856d0c2d1f2e2d385cd0f950a7e264850109cd0a7614585b1053e26643aa874b0ea2058c485861f120e248c367829d0ba617542a08531089a2b2c410c87904f6255a3c0c8270f0220844ab4af7917e22543d4895695eb005433949138b5a244c1674af38b860082339c6730fb5272e2d089ca8ce703243394af194b6275a577c18f0c1227fe02389fe831f063c0da81ce95db096c4da825c95d719940cf4adb82c6183a44fc89f02192b66023819903ad2ace0eb818503a92a0656c84f494870134488c1bb03a9181611e860f0c0a06dc12f48c98ada15da44fc89f03a9005600a878891231d5430f8749128e2b1a431c2ab04b9210651988410a7a1b5a42cc1bb039d17de24e85f69017037c4fd47cb859217e23a7c53d0a5e134c36f88ff07760f5235cc5770af60864008ca4307550036464800d00221cca00ac015059904be097882883d706ac0f544a3914e140446842cd8fde055606480d50e7904be35c84a2808722dc3a74015802a010c0aa87bf0bc61f2c2d587490eaa1d444a386830d9e177c09787bb0fa20da42ab87d3032e280416647d18b8617043e5800d15650b363e5812f059a177c2e085850b22178c29687c90eea1f0c2b1857b03ae2b6c1be80a70bd611fc03884bb0fa10556021801502aa21642ef858d0b0a17042e188910b5a1d44367874b12fa1d5434187490df2178c3b4837d0a5a155c40e8861032e15dc43b81cf09ae218c2b48857036615f448884fd063e0c9419d885d097e2a041f442cd855e17a40c5c219039d05562d88749128e2aac3aa861f158e21e454f82cd0c621c3c314874b120e1d44367815510160a842f1852d0315202e13d8aab0bd617a455f84950ad60edc405418b90f218c4374857b15820eac5578a0c82ab16c43a48947153e1d5430f8ac715560b343a5890704f625f40aa81670315010e0218ae295d30ad4159862895cf122c2f54ae58322135a571c7e115c3032456fc0d510a92b760268163021d010e0218ad695671f2c2e085c315652b6e14c82ad0f7a099c1298ad9836606340e74ad7875a1eda41ec57b107a0ea43144ad5839e00640ea4ad38c061824314856d0db12b46554823d10752b3e22484a8959b00d4019810c8087010c00a4ab98c9a2ae2565c38b0722)))) (q (q (ReplayFast.packedGroup 6 0x24e60d089e6924f00ac06d48d1848e099a467c24d1371230e0a680fc8a6f29dc13382690382276a040c537010122fe12782ec891f1b64247860e81c7039c071890e917b08fc1208602916f163c1fa48b58bce24c42ba41eb83d6246a43dc7f30a9221ae48687630ba5211e24385e6904f1be44a383e910d6179a3f9c5490fe51f2e3b086f108ad1ea62cd879f917a13e2323c3d50c8e042a3cdc2fd0caf13542be83d08a3309dc05d827504ee146409086570dbd1c8e2a18a488d7b06b44af88e68cdb167450741398fee035409c466b8fbe0354396466581aa1c02121c45104861742302c38b071a2b2c34d83368adb196c37944a5875205944dd442f8a76014c17e842e88af0edc5254431855a08f44df8939148d0d3622885d10ec21bc4393834c885f11441d185d106721b343b043c1923600ac3cd434d9236063426b834b8afa292a19ec53b05fa174c3b0830b8de21c9c155ca1909a90aa62288926853b12ec19e84b884871d8437883d883131a2c2d641398fee032438f4137924604762a185d2810f0c7c19b408189861fca000cae300022b5a03fc139028a12a2000c00115ea020409b8243116e1e7c2a188291156210c29d88cf035a1504298852d0b621d4436787530da21d5430f86830e9224644448189023a021c026810b021e075407080e9015206cc03f88cb11a2211c264829f0b4227744534087869e0b2445a88890f3a0a745578087036e2b5214ec8b51112043c0238aac823b16c43a48919069e14b43a987550c3e1a0c45a88890f3a01bc336829d00de0d3c11e86d1116a22243ce82a9023a042c0ea80e907810aa655981b5020a097a14ec79d116a16c43a48919069e1d5434188890c3e01bc33687530e2e120c25441898a8214c42d887550c3e1a0c3a489470d3e24643a588b511121e742e7829d0312013408581d50c82096421685ea83130a741a7823d059219b421784310cb209dc0c482a9155d0a761a7844b00de19b2121c5b10e92246445b879f0e96248c2e9828d105222ac421834f047a17443a886cf0eaa187c3418947059222d4444879d04860aac14e857b06da19042178659154206260878109008e038430289b503110a7615583510696232422b829d0e090aae0268b05021d0a7614282ab01ca09ce023810a848722dc3cf85b10e96248c2e9828d105222ac42188b511121e7425285b10ea21b3c3e5413781022bd409b887283e7090c2628658826f0a2c2d887551216294a040caf5053a0204139407f80fe21ea040c5410a8614ec298852d059216c43a589070eaa187c34187490d3e21e413d80810f520f4c1ec858107720eec17a81f30c0204dc35e866483e7209c45f88c3035a13aa09bc3d90dae0d4c300865f0d121af4580816f010a0d3458c830b000607ca040c5b10e96241c13d85410a8614ec29882c90eaa187c3418749128e1a7c48c85cf08a2113455583530c1a04dc344866b0caa020c040804d1566075c0f9819f0e46211c1ea413784f621e436b8afd0ada197c1ea816f0b0204ec09b82768adb09ec36b865f10f22bf42b6804702de2bae09c810a8adb09ec43c86d70c022bf432f86bd02de0d341854087847a021c2b64863898613522b6c2a915d90d3e11e80e510c50d364fc813914190aae1a7834d047a0aaa139c2c90ada16c43a886cf15f61d2c48387550c3e21e413d827290f7013455985ff83ae17fc57542ab85562bb22b6c34f0b621d44367874b1246174422a844d08a20b2443d8b050ad90a7614e8af495fb043c0848a0d16052be60e781b304cd230e26488c295bf1b64262860894071de43f289568e4716041dd8722853b0a744fac6270fc500060008ae2939b114453648a38dae2ba4546895691232ac407281088f9715ac2bb475982ce0b5236dc25304962b7a000c00115ad18e64be8907060e066450d42738b621d2c49185d1089a114458d87510d9e09cc582887a8c5f0ab42f446278192035439542738dae1c2436f86630b6222443a589070eaa187c3a48947104205bc1578a0d13f6043c2f58047092a0edc4bc80e30eb101ae0b182d480032bd43e5800104e616c43a589230ba6150c414853b119e06b429885410a5a17543aa861f0d061d244a3869f12321d4c45a88890f3a1fbc58b8843047a280c03586270c8210b44ac4627847a189c225866d15fa05840874273851a20a413988cf162e06b4421823d0b561d243a98919128e1b4431c852d13220ab407485e904b6232c2b488d103662a0c264829f063e13ac45382f500a60cd21e0c79d036e234444d829f13ea229a08ec23d008e041430283c1023a18ba336c23d15fa228c4ab4639851a2c5c42185ab0e92246411e88b511121e7433684a5055a096c0da8638894b16ac3a589230ba21d4436787550c3e1d2448c823d08a6112c57e84a5021d19b64a382ad0c5715ac2f44273851a14ec31585ab0e921d2c4a3897d15ca09cc31c46418db6115a31cc749128e2a7c3a886cf0eaa187c34f8919116a1e744488b09116a22243ce89fb021e0374023804d147a18a442186850c06091c0f982450176038c13e88cb05322732139c4c30ad618e413985e88c57169c2e685f6894b12942bd40018b621d2c4918b1b0c5627942e985d50a8614c4228844d0b621d244a38b0f155616c43a5890704f6180435e86df0cae190c32087550c3e) (q (ReplayFast.packedGroup 6 0x14ec26e4b7d8bba0e1c2ef4a5980a229625b5c2ad04b519fe2d8867f10ed2d86301866f03751a2e2d4868b137d29c653885a88dab1b5410148bb85fa22ea5acc0d51616094a5a1c45107b11a3e2a481970d1d086e2f5821b0bcd041e0b28106967f248c2e845c98b9204a414146538a4a194a569c4630bbd2ade053810e8cbb0a8c424416d8cba05b2554c1ab0e651a4e086869304c12a760d98a9c87872aa41e146b9806e1ae2512c04d14490c9e2cd83269177065c45d4a218a0e2882005c00f0015044e2d181128acf00fc02084f6865f11442ea875b128e211c37c83b7090e0fa43b086f107a21d9438b832f137e086c4e78143072200d425484a701521d1a2b0c56106b6159a1e1c38f07852a1613d8ab691472aac45146b995961ae222cc38f08b124f62d0893c944b0ea45b54a0387222b4a4fbc03313ed0e761c7839c93070e445a1432b87160caa240c38f0901243e01b890e81c700d4071448f871e123a3f5c38f15091bae35686ea80e30e3c038437b93060dea2c3c7eb140500560e48014804b161c01249ab8a0626aa05ec2410179002e2e4800a934b169451248c58b362cfa44dc4c9134901b62cd806c8e8700e444d408d811a1d0a392c5a50e49055606b8154875b03341d64305918a0c12194c03f06512c662e38b7c92bf09245b0473b80821cea2b8c0410ae123ce2c2858b12be23cc1404a8b821a28b40e649f7809a011c5ac4583948e1a742c140b38872126a032c0b300c9278e2aa85dc8eef27dc08444418d660b4a1b2c5550bc50ae60ad8441093104ae15c81fb050d002e095825100160d943bb8b89050d25d60df85a314f5071e15b824d04cd018628485a3037e0c9403084f9046e08c40e34061837e142403089748b0f143c4f140618b2a161c0df850900c129ee28189da92ab15442ee475d874614ec2e8875d0ec21d8c3b2848b0d9a1b3c38b8575095a15ac2b78165163122d629d845308962d0c45a41c78b2a071a312c23b12a90c9e26484f311ae0d6c290862483cb010419341c794ee2a2c04d406794f6019c0f0402380462d0401681e509d2087c26481c6973b0bf41554b6f8b3a2dba5b6ca7b16d928862cf8a210b7905a61d2816909592e6e1d2833896db2db40f04b99805a0c6a5cbc7f501aa2e3a5c3c0d90e391bfe06480d50dfd15b617e83a30ada285211dc03d007e09aa0efc1df14f608ea59cc0bf04d1078e0df826a80c32e1c13381e300c229da4a4c53b08a215dc4a485d0927b0c9454d893d07e925ae20e896a8e2b0edc59c8451090e1d8438a876f0ba2129c2b98846972b279c4dd482981ae1c720f5c7ef03d620a25c9c02b17052e4617a8978971f1c6406487f4971b17144424b8b8fbe03243354b81834a2e025c4c22703f52e1e01d803f03c52e1615b82da95cf2ba4573862889db15642764b838e4203243f84b818e7a03243f74b7f90e62d4606b87e2867713d419d84fc80d301a408b44f18046045a194c4f1065129ee0ef80b103c11c961278724944306fc2838b3f09ea0fcc2ca826a935713240d482ef09f1044e28385bd037e29ec123826b16a2044c1f98744822706fc123826b007a141c2de89551442044c19389ab09f206942c68aa696a3091c0df8916910b092414147ed8fda2212591cb23094d26162cd8b5084cb26141324a11918a15442ab830493c3052c4f044fb8b42142419284fa912f16b43a58923120e11442e88a11139911161da889708892df62e285c900190e161c4838496f709045bccb6904bd2dd62bf8b750b5d2dde1d184a695bf130c56f426d846e08c453b809b01ea09b2514c52d145114de2d1853696eb23dc26b4b73814e15ea5b8c0a7014a12aa5b7c4050b792db6011806696d70594086864b8af61b3c325490f836e06d44874b698396042a07ec15901f907fe2cd81fe96cf17d45264b6585fa191a5b1c68303a92d86125885491e30edc4784b5f82ce2d6a5aec3b507a12d6e22884a896b322f43144b578b020fb25aac5eb12c212a2470c8e10bd125760ea895d04c11a6e2bd869b0671041e026810696a7141451049b98b3a26e25a8c5070b7924962e9892506251ea627f84c90f512d3e2cd84ff0b791206244848112ad2ca60bb817114ee2ca25a6c50d0b712d2e15282a712ad2d2602981d4968f14c42e94b45882e16f25a1c56f0ad6255a5a0c0230056078259fc50709f52cf61da83d28adb15b419c4b3b8a760bf412149b9881a26e259cc6f114951d762e8875d094d2cde1db8b358a7611445258b338de21d842e84b318a1610742de4b2f9376174a596c90714952cae14782ce9653264c16d4b2787f60fd40ac80bf01f92c0634b876f137d189649d8b0109c901ce30b862500e52c961d184aa964725341e84b21876e0fa2531c52f14c52c7e57281f0963b0f141f04b19890e01c444d8b0f85f20cca584c16905a52c1650c87be86570ea41954b0381d2291c2c083ea89b715f426d4b01805e0c6a36dc81d03421b6c3f04afd8b36141c2dc4afb874615e2550c53f0aed1da63b4881c93bb03a44ee81d702ba19e433d82dd123225f414c84d70afe291a529c23705c128de3418876943303440638854941f10542dd49dd83ae28b408649db899213e23c7c0dd08fe1e3a16aca3705a926ee1458ae2937314442de43c187821f8a112c22503f5257e12881270505) (ReplayFast.packedGroup 6 0x112422785b717c60fc40728c231132223444082b9881a0ae25f1c24910761f7c3c38c23019203540738893154d26be3398939135e094a584c2490b3e246c55b802b16120b4c35986490cfa042406e826b176306cc0e74b098fb60324600446d82ce1ebc58486b30d6e192438b846d021d253e1d4894f05a51ebe0b387af05a52b8661380d501920bbc1ca8721081a0fda55bc91b179a26be0158b108f5f1adc38b8769895a269435786b10d66251c48386490ed11a4e01a8033006e1a4a3b4cacd07b22b041728c388c7b22f457640ab81560a8415182991892059c55c863d0ed21ebc2d687550d22187c22381fd05420a640b38999156e043c04f89ae956f059c4cc85ad0ea61c5c52f87550d22187c227844703fa0a9415382a10532043c55b89af935e2b844474ab7802e01ca4d7c5c504920a042f081e717611da662480ab05420a8c14c87690f5f213457182470b8a1fe42fe8c048ed3059c55c85ad0eaa1d4c30f8717095a2adc3d7463d81560a8431e84470bfa177c2e287688c7b31240b38ab901560a8415182990b9a18f44268ae310662a242e289af17c52f3612388f48c7b059c2d687530e2e12a424384ad0e96241c1c987550c3e0a9c15082a30f5e029c086899901e20a54352863c8f5f059c2d687530e2e12a42438a5f0e96241c1c987550c3e0a9c151830590be18fc62740ab81561fe44948c48815731242fe8929113a1ebc055883302ce0b4c35786b10d661adc4a3868d0c921c5c4d28c3b060a111c62385e315c614b461c828918990c160b386b70e2e30ec4d286af128e12b41d48c38815702ac5e68304925316b40b38928989f03c40a84c4d840a027c0874ab98f5e2ae45664c4b928a094c05f802b0e61312653d8ad6887f0a6415182a10f7a1efc12685c5171a17742ef8b7d087e194c5ec46e98aba1a82311c6230dd113b628684ec988f17142ef4c398bd230e42f54c458742280a621cb7102193106023810e987f0eec3a04c3d86060f6261dc44f074212b261cc48b130530de2e28c3502522f62265c4cb09cd30d6238855d0bc130ce29e8ade9863120c2f54c1786e2305a57cc29915f130be028890e985b140c2744c2b8ec2136e39386f109b60f4228cc0c70a3130a614789cc984f1fa44dc87f08bdb033438e4391818e1c721c7c391071e17b25accb590fbd30962438b768f1f1e3c2f541538502054c1434c23930617a20a9c153025930860f287a8857318b44ce89d10b2e0ae260fc0cd0fbd11b605384ac88c31184236474784921d1a4d8c501099226c260ec035006e09825decbbd0641306e58d898298330c0c4b78c1786ee13720b6c0a902d9250e1248942982b1554609c35d176a1c02608c569036613da607c8bd04b530360d7870c981706bc396483785460a8441b4c09866a196e32d8750980f241c50b4c058bbe17743298304980700f401f8093012a2ca45e182c4980309342e2823b154d2ffe0a183ea959f2dc40ea42b985720a0a4d2c483159d093e2cb824f13492ff60d2872a97df1d4c38b8749128e2fbc3fd4bfb94e2273a5fcc0cd0fdd2fde06689d897eb03343fd4bf3819a1fda5f7c32f08a22fba5f8c7f908361fba5f7c5eb059612a2174c2e705d2223424383e897db02940b64beb806a00e41f74be9818e03443954be791be1bfc46a47478b8a031c0688aa6871b0e343a347a1806a00e453787a097cb217c1694be38bfa177a397c0c701a21cba5f0c5c50bb929ee0668327818e034438e42c189fe0c9a137c5a303820b041374519834a1cba09fc13f0a3100962ca81bf004a29ea5efc02d09d12f665da8bd884db06fc1364bdd8bc62f6e2ae87d0935f0c143fc41a3834626ba5ecc35d0e612f4e5da835d0e310d563ed83550ff9276e27f89da804b140c012473b89fa1cec27a430588c611c4182446d88da2f4a53dc1bf049e29ea5ebc3c90b31093e12782ee97ab2ed41ae872097a70d745da8012862f0c6418b8bd186ce0d74176471f86ba2ed438f4bcf807a01041fd4b29807a00fc13248cd965222aa1fac8cd08d61fba1aac4630aaa008207ec0fd07e901861aa806094e70d5453949e186aa2782136c35504d92ca61aa8b288a6f0d5429b48ab86aa22aa03ec35500f9264e1aa899294ef0d5453b498186aa260208ac35502290b0e1aa82c293130d544c4474586aa1d1204dc3550135019e2818066935700b41f04067899226ac0128066870b13243b888d685af0b5c134431b8b82170c182402980520e1418d4bcd8b82278a5e5c8ed11c6102446f4bc98b8a17825e3c8d90ab220aa1b6c4a906da12aa5e2c40d0c5911be237846108da1fb25e1c24d04d52f062f885dc977f17bc2dd4bbd91fe1b1a3c9c1750f252eee29d8a90977314c44514bb783662daa5dac0d50fd92ece2a1828f0ba504ae09582828c87190c45c4bb18a5a080a37fc487139d0d7e223890286930d2448d435d81921fb21aac35d06be0d5437f87ec96670bf429d8b3307a12ebe0ae8af4942716945094b6b847a2daa5d6c92712352a3e17e8a8f0b5d2eae12080e104bd21be2d0886e948308f45208b6a929b253450a4b6f8bde11ac2ef4b4596de2d140f24ba9883a10240f24ba7828604225d2c15d05a52e8e0d989a0974306641838b88973f014c17e81d50cf6241c4be82aa945b014c0ea8a2d0215088e11183989713))) (q (ReplayFast.packedGroup 6 0x17ee16786af0d621acc4a389230cfa17a42e985690a5a14ec2fd8b968d33246c0d58b8e8d27312409c82a317160a84571824d0532027c2cd89451236099c03680dd017e00ac0d98a2d0e011a362cd8b4f16621a165d482c08cd700cc56080108c8700cc01b81d48bf7166c27f84c9150224ea2dbcc1f0f79165e15282a70c521a141508b4b1306280426187350e6e18ec4be8b1e8023013402980108a6b2aac4988aca812302443ed45338492239a19ec151067913b639787d688db0c741a144418b422af21f8c0c703790f2e46e806d11510c1617e853b10d62e22162c507130a2ea43a242c3889a175215cc7b90fb2167c5df841d0f8e17bc52687cf076e254c3e9891b031a0bf4123887118061f243e18775079a06cc0e084ef05520ae44a282c5029e2bd4223846708ba0f443e886ed0dee1bcc2cc89470d0624341e585eb03a2137426c80b9091a012c61942b9879a0eb401580bf01b50aa64a189e7018600ac17842958f7e1f645c6802b01821cc213cc7db034a1c720f3c1a7181907362d18a3e837b06f40d081a50e0d06f63fe81ab0e1906065db8b40826f24644a38b6b153a17a206fcb2b051e04dc358409f813e267a055c0df015505a63608b0c813f06f46248929013e1e9a043c0870f8d027e0de809f031a29ec0f38ae303022b5c0b382531236162c2cb824b16b2073454a80dd02d2035438682ef0e420ffc4dc847f0e0217ac4b08b2482d329ec0b481bd03ce2b8c0c08ad7013e06343c4891b16b20734129824b02ce0f343ed8c2701b600b414d888f09da2e5c13c888d0892113c5844279929a1bba0c0c1e718920a5457181bd013e0634129858b0b2e092c3358a9507e203740c080d505de1c841fd840d0b6e1c020c0c169059229ec1e68181002a111c13c429592e6027a0f3c0f1013d06f604f818d01e2246c41b4169813e06346248169172a0aa20b4c2a113ce2b8a078c18d13cd027e164809f01e21e220a8c28f135e26ea078c2c9079a06f453d81e705320a841518ae3049203c462587bc81e30b241e681bd03ce0a8457182a705460a64228809f02ce03c45af84ad090e05440538169145e0b0c15c882b052a20920a8cb5f090e11440b38a5f054e0a8c0a8828f0baa1d9c3b0861f0de22b341c9830482a32d7c243816705422b8c151829908a2054416187fd105626e437788248587092449c8253101e1ffc015859d04d203e4386415196be121c0b382a115c60924151829905920544415881b0b3a09a413380dd03660a54412805315150a562ce840d0bf505461508ae30492094c01581ad052a0a6432e87190b3e2ce2078c24908a21c4438d8713128e187c483892315562bfc1c985d50ba20a3c129802b1626281c53f815107b22e3c07883730a6a27020f7c0c11109079e62484510552079c1458ae30492094c01581ef0ce609e622087ae83df24e458841cd890e1a620dfc6fd0bd506f653d809f039a06fc14c82a3054209e40fe81ef037a114415cc28f0baa1d9c4858758837b1ed4476884f10ce16b412387490eaa1be430f82b911be2f9c24380dd17de09a40de8a51005623ca15cc2470b4a26b4134427985422b5c0b38ab90f1209e4419893915c507be3ec8c290fad073653d809f03de2b5c0e682b9103230a440b42b982ce0ae4228828f12a2175215cc16715720a9415388a1118e23b42d687550ea61d4434187170d9e269441e8c3b03ae14cc0268956839b19cc0b38ab9039a09e43d342979856174214ac4510a7617444a487650bca1c5c5af427988a2059c15282a70b5a2a443a58753120e1c5c57f89a5095a14c419541cd82ce2ae415282a705420a8c46387b511da20d43fd884f10ce16b412387550c3e1a0c4cc8299052a1aa4142809d009a041c16181cd01ba161452e41ef94f6027c0dfc1bf15ad079e14782a8837f059c55c8977113a23b449984510d5e1ac45aa894f128e248c2418b1b187102ae3bb82d2813f267c0558c4908da2b840b3809f15c60a2416886af0d621acc35b869f128e241c3248717071e2a8c4df89a5037e0954084829704ee09e42c0824503de0b8c1e9864301e106fe0b3828905a21adc38b89a50d66192435789470bd22a8c1c786b1120e2a7c61d889908820a6c5c5409f813e17140b382d30d6a1b3c349894f088e2bc204fc2490b8a07f40b382d30d621acc35b868d0c921c5c087810901ba0ae44a7844116e2027c22384870bc214b410181e711260a1c0608769027219ac0df8bc28ed32f143ff42b982ce1acc324810901ba1adc38b8c3b134a2b34357894704921da415c8b8b0b3e09ac5f1c1bf02710ae62e284470bc203745e2883b0ffe308c2db884b01ce20fc15c8844978b09242e2859f1236300c01581b1154e15442ab800b06b91da635b871702ce1da2349c1670d66192408480e50d6e1c5c61d89a50d5e251c35889070d2609ec611446d815611b4570c29905460a8457182490b8a2e34060866b0b3e246c601802b154d11b60558c49111a11b2220c16700de1924220488d82ce0b4c35786b3128e19244df85eb08fe043c084806f009e03745708809102a2f14407446d989202ac2368449089e2234584c9330d5e1ac43598947120e19241c78aa30bd22a7c44cc56b10410b8e3f280c901aa0b8a446cae30b8a09240b38b0905a61abc35989470c922b3408489af01ba) (q (ReplayFast.packedGroup 6 0x17545a3806b089a208215cc035059217e414d85ab0eaa1d2c3a885350d0625f449186cf057216ac3a5892316361d4436789070e92251c04f89770bd217ac0ae815f02c615ac2b7847f058a14ec55f8af685732c6c5d982b885ab00cc5f642d1806a1f5c01a872e858b2a1c2bd844710c90ae61628a0105710b16472865d048e168c48d818d15f10ae615282a30a762a1c34c8ae50af6113436f86770376075401980a70b2d0a6e01a87a684cf2fd43ec41db88aa151c2e841538b4a27ca01ac035013e0f343468138815718f43f4406d8a1a069c5b640358156239404f806d0bde2bf401a40ab813e01b401a81530bde2bf405588ae82a7027c01a826705fa040c04f85ef006a2bf452688db02a6212c07481db15c62644603869483b717bc57e86650fed054e57e859f10e22f340a988310a7e076c571828905c60b3a0edc24713ce076c07f42678bde2bf45f987d482a7091c2cf82990542099c57181db13cd02ae288896a80db02ac01a809f00da2e5c57182a1006a169c04f849d02a623ac2cd8507058a26144278ba9179608f41db8649148d054e57182a1137627bc29d8b2e80db2e5c12481c902a6144420e806d136e23ac425853b02a224920a9c7890492072429d8151067a22bc1628925107d02ae01a809f15ae108406689850fed00d60a980ab006a027c1e685ef0536107404c8814853717bc21f881482a702ac04f80350bde0ae4571815305121f6c3fe846b16de0e541b28af282a7027c01a85ef01560ae457182d5079a0b440a987ff020617343ed829b08d62eba168c5ef05722b8c1508103102617341e6841d10120bf43ed846b15ea178c0ae852d05a20b8e18586b28573171433282b90bba177c5be845d01c50b5605587b90156027c01a85ef084216ec2cd8814857317145f083950aaa177c22e802082a7167c5df40ab806a027c05585ef083a02643fb841d16de16145df405580aa188c1d540e38ac6149412482870182054a055c09f006a02ac1e685ef087e1fdc2358b6f0ee2178c2e185570e3d02ae04f80350bde0ae405580e315c60a243f4882508d62dbc1ca807d06ca170c1ae87008177305441240ab915a1e5444080ab013e00d42f7849d017620fc15183130d5e1acc48c869f128e19f456c80e315c608f41a78b6b132217ac5238277036a038421a8ac881c719943f440bb915a1e5c3ca8881114a02ac081809f006a17bc2d3859f10e2144c52683cb0cea0edc05d82cf008e013435786b10df2251c16a8ae3153e07cc2f580e309260e3453742d5848e0aa427780fe857302ac01a809f05aa027c01a85ef05720b8c1738ae305121fd4417846b16de0e541b285c317a50b9e33287f485c70a8c04f85ef06261fd4357846b188e2dbc48c894715c6163c4c885eb01ba03a423f89d511b10ae617182fd054609540298103013e00d42f785cd079a18141738ae3057211ac57a85e302ba14b4169893f0d361abc0cc83a712322b4455642b9911e0e5426a85df0572177226ac5c10b861fb21cac4670aba178a173c0530c0a0bf42e285df0bba111c296893f0d3606640c883a7173e0f640db86f70de6187c486810b0d3227a2171c2fd0546014c16786050d621acc31c86cd06720cd4173839505c50b565cb85ef09aa0b543428ae305121f7c40d846b16de0d942f185c30aba1912342c6650fbd0b5602981030bde17341e687df08d6311c5b78af50bc617042e1815d0c8a0b542ae81971035135648d818d09a902ee05d82ce8ceb0b242cf8c03048e0a64150826715c613bc154443f8d0a258a15cc5550ce902ae04f80350bde0ae4055843f0faa17bc505858516de17742ef8b7d0aa219d622e87ec887f3084204896281570ae404f80350bde02ac21f859b141519962358c46887f144c4d340ab813e17bc3ba87c30f921f1c3de87d3087e19943df80ab05121edc3dd846b17ba2dba332c5c516de1eda15cc09f006a17bc2e682c90b3e199421f8247149a1f5415c80fe8ccb167c50546498b061a5c260876f14f213ca05dc0bb0d6518f606486648c370354390461382be2b6a2fdcab31221135617e88770c3619ea01ac0350f110e5616786b30d9a014c17e83390ae62592171c6b112fa1abc48c82fd074e13542bf8aec8177192433e86dc815708f416786af0d621ad448c869f128e25f43678a0116d624dc4c8827504ee17a42f581b513fa10d405d80ab0a7a14fc30940ab943a15ec0cc83a7073e280a01ac6730a6a312409c809f079a1a4c1ca868d172e14ec470856f0bf6174422680ab05a6057c0b182e3183600d4019803712ba1e12055c6af0d6224644be8699015630743c240ab8d6a1b3c2bd86b112fa2b945d086b30cfa23842b785fb0ba2113458d856b013e127405586df0dae1b6433b86e50c7a290c1d545fb813e12743b387610ec6242c34186f10e4e1b3c1698ae50af6057c0b1866b03aa00dc0448675037617ec34cc2e505d6135231ec6af0d6224644be8ba115ca1824070824104b917ee3ad87671232242c34182d315b2057c0b1863d0c510e5609c8c490d26027c1e6868d0bf60a3c1ca853b0d3220ba1cac395013d02ae470856f0ad6014c17e893f0d3606441cf83a70d6e174422686d912ae18240af80aa8d6f1d6c3b38761128e242c36685eb05a60cd43f5815f0e850e5648d806d031a00ac5c7893f0729) (ReplayFast.packedGroup 6 0xdd426e465d80a20752169c2ad05a519262aa86e8828f03a41db87490df20fb454c87550c3e246412f8a47036e051c54b8038841b083450b4645890e0edc54c8b2d0df5190e39485d08c7b166c5a946238d821b9a30dc5c70b31184e24383ee8c0b271404387cc82830ac40a08276855f2fa43e04275855e09d410a85e8880b101458e45fd930e285a2fcc3b70bf2123436c89050d8a03ac19083ec8bf30edc4e783e901d62ef22ebc3eb07d203b401c45cf835e0bc22e4c9df035e0bba165c2cb02d50bee02482fb067116de1cf83a71845132e2a984ca8b4b11f43f445978b5e247c523448f891e2a622b8c6c90db102ee412855d017515362278c3c8a8f064430145398192186a292c49d0bf914662d788f71739144e5e687da89eb03a45fd44ef832e073a276c7fb08d2238a230c13b174d11665388b20887f035453f8720886b11542a685d6871f26cc09c438b92720c4e58880d50fb90a1e2e1835c838b171c14341698fc209e44f3412d801e002439840f5965203345c681c5018e03443ab816901ea04b2186cbf90f9906fe24381be861726ac1f0830d17a107fe0ff8138837f2c040df8b0285cf0f742ef42878a4a0a1a071c55501c50a86150880c85c7153429c86de85ab00d404388d301ae1fe2167c2cf11a90b1607489190df20b12169c94712321e3c4c842d1955220d2167c0d70ff50b165ab8a46806b00d415cc0d7054f032c5c342a181ae1f6a14dc0d70fe109964958876833f03a448c81631822098201ac035059900be01782ec82bf012c61740878536057c0cf8086844b2b44429419f85422b8a0afc29b02be021a04fc2e505d6136444a4087810e16b43aa861f10f2021c2d6875512162b143a489470e96241c30f809f093a01ac2e6819e82bf04e4124815f05320a8c33981cd1715078e2d181e282d317141248281171a05a41298b29005603041b14169979a08941324163928e17a20afc06b0b9a021c0e48163053616b404f87490eaa1d2c24e894712161a0c48382e302d20b4c562815f058905a614c82a3106e2e344f3802b01821cb20b1c087039201ac2e6809f093a05a414d85ad12ee1d243aa874b02be058c4a38683120e0b8c16242a594de0434029804d007105a61508ae30272168c1528299013e00d41238087039201ac3d385ad0eaa1d2c3a8861f0d06241c4be86cf05c62b2c1678053009a0a9c5cb84c912860ed40b442a79596217c338806b0b8a0a941538299093a095404382e70616296c15c42cf84aa227c2fd86710c2505a656e83d50e0605a442f428997be222a053c53b1739021e04386b3128216b4168408782da033418987bf05121ef401a87d700d6029c167809f093a05b43dc877508d616ac3a487530ea224644a386d10d9e2dac4c88a9f036627f43ea82d3071614b42f0858d0b0a021a0b6c3270f6d021e3e4877502da0b542bc856909ea13f42848086871716ac3a886cf156205b42bd42cf813e029c03583cd059e0b442d5875512160b4c0ae8a7b13920002167c09f014e00d427685ab0e921d544a3829512161a0c1c782d3093a279c0c681d715620b5214ac94715190a2e4a38141828217aa0d1c50303450a2653d809f014e01ac01a83cd0fae0a543db846b0b5a1efc2e6875512160e2c167828905150e2e5d28af4852b01ac053829480230e2c019801087e30acc443416d871605b21e5c2eb15bd008e0d4802280030724000426d8b4609b21aac38706a90e362648c2c807300e41c640258b1600921cac46508c109be126826e86d317145e043658ae22d1219ec24716150c4e03580a714f60a562e28035013e12743eb87b708d616ac3a487550ea2251c48586cf05a61f243ba85e10a5a15dc2bd856f156205b20d1c4c903450a2e5e687ba814f0a8c2db80a705422c12053c0a700d60a6415082950515029e1508b0505a201ac04f85ab0eaa1d2c3a8868312fa1b3c053430b88d6119c22e87dd15121fb2053c299049a0a9c0e280a685cf14fc572819710b1029e2e28283093a1edc3dc846b0b92178429686530af630dc5ec87bb06d2155c3e98197039e075c3d280a70d71071606681c485c700cc01b81d50ef90a5612681cd17e507165c680c7165203441b0812d012e03d40e2428b8b9a0a544f3419f8bd62b0c1624151917a0972035c06b0f11037e17a819e80d7037c035829b0b5a1d243aa874b128e242c30f890712462aac2f585e9163615ac2b78ac515862afc410406b80d60a8414585ad0e96248c5d986db00d6037c14582e3049207240a842e38b5a1d2c4918b1b17660a9c1528a6d089a24e42d6874b12462d1c3c0816313310a2e15182a1053200d4571884d0492073447440df80d600d417184ed15ae037c489828b1431037e06f80cd12721f72171c06b05460b8c2d6874b12462ecc2db81c915ae0fc448d42e3854600d43eb884d0a32246a035c06b0f110b162f485eb0ade116215ccae50af606ec33581d4833f111c4b7406b8ce6312401a82c90bf2027c24e82b9053616ac3a487550e961d4429a89471216187c341890712461b3c03589770bd217ac167815d08fe0b142e78aff0c86058c0af8abf183501ae5d984cf05460a94153806b05962b3462082e303aa075c559819f0cce06ea171cb1b009a014c0088be50af615e436085cf161a2bfc1e883b9183501ae15382a51636))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2448c87910062013c085810f01520ce417f82fd117a1eac12d83e70f590316001849d0f321e4411d87a3008200c401e823d069e26445b58959055a18bc40880e108fe2afc10c87090e160fdc3288285080e04843cb827d009e147408786d70152031208fc0030012003c38e80190f460254049808b008200fc01e8a6b12be19943da811f0f5a16841ff85930b1e13f4140852b0731047e2d6874b120e000c004800f0e3a05e400c87a308fe047c3cb82dd080e010401d803d095e0d0c17a87ad07aa0ed44ce411f8b5a1d244a3874b120e179c2b480190f46010401f87ad15061eac29d8518823300ec01e840b02fa045a00cc00f00120064053c0870e550226004800f01070eb438e4019800616b43a489190012003c3a589070e3a08ec066812d01d20d7c00c87b512fa26444af8083014e1eac4d489f90efd020e2d6874b1246000c3a489190012003c38e823b019a04b4074835f00321ed458d86f9153212341db83ed0eaa1a0c30f80890106046200cc23b0012003c2f98c470031046604a8041007e1e443cc87ad064213dc36183990a2a1b5a041c23b0df22a64216847f0012003c38e81790f2e0edc07483ed12320b2424e87910f3200c414e85f30f6a1154249811902c60acc3d685090efe020c15241198f221e642b58570811316b4004800f0e96241c38e83e3087d015e35482908033264442a40038012003c38e80cd0476000c120823f0b02109c3d1812d0b5a1d4c38b874b120e1d5430f8749128e1114004800f0026006410d85eb056a095c2b386eb012a024c045810b0092006c3cb83d5080625a200cc09301160254004800f0df6002400780130476000c120823f0b0204b422285a7079a10a4043878d047616b43aa874b0ea21b3c4be89070c3e1d243c8879900320f4c3bf84a118820a5441640038012003c00985ad0d921cf400187530e2e015c3da845116b612b4228823b0b5a1d244a3879100622a1c241848b06de197a02bc009001e08ec2d686c90b4e111421484270f461d244a3803f00ae215431789590ad211fc04485930b120cec09c4089807a011a02bc009001e004c096823b0b5a1b2439e85a7088a10a400184270ea21b3c3a987170e92251c48c87910062022402b8449093e12ac1d486af01ca0ad412e40578012003c00985ad0d921cf42d384450852000c21387530e2e12a423f85ad0e96241c3d1803d00ad02262d6874b0f461d4c38b8907007a14b45e48447095211fc02bc3d3076a011e4e5813880071114004800f0b4e1c7400180d70851000e0968003020a08ec0708009001e004c0b3878d02c2059421387a30b5a1d44367874b12fa241c3aa8683088a00fc3c8879908061cf400c877f0f5a27c43d58639121e075200cc03b007e25c43c18a070f3200c400b81e1031a069c3d5853f1436135c2bd836b060e0f2a00bc5090271000e11d85ad0e92246422285a704ba097c00186c90851000e3cc8009001e004c09681650062058410b82850d520a640b3878d084e1e8c11d85ad0eaa1a4430f87491232111404a809301160cb4201873d023e1ed41398a6b05262e3408c80bd02161e6401880890d12185c310823b0f22000c023890e800700fc01d877f00ae25c40018019002e08043c14273932208ea08fc1650f3205840b3878d047616b43a58923120e1d5430f803f00761e44004800f08a20e4c08f86b1051a1c1c4b8877f04e6243a08fc5ad0e96241c228839302c21e640b28031042e0a1435486550c62059c3a48791023e2a1c4e6843705c60a42213c4450012003c2d383e31052109a2b3c165188511162f685670b5a1d2c4838749128e00240078093008200f438887a307ee11fc38d871d02aa274424c83d30872111238dc23b04aa0104004803d001e252c5938b3d0e791c46004800f14fe1c6a2f6c567025a16b4004800f00261c442f687a28e231c443608bce888b024c0458095047625645358585088a1c7e14c875e8bdb1d5430f87490df208ec004800f0bda1c6e0aa871c8e23024c020803d0b1204522f6ca9901d2287a0bac11702ea1c722b3c00f001217b21f3c1450ea61b443a489470476010401f87910f3200c454185670a0614043d1877f0f2e123407583e702be16dc19b423b8f0e08ec2d1c5a302711bf661a85df13c6118c1b3423b8f0e002419e823a8df720a44b446ed8e56002400786e98e3a021c0aa46e18012003c043873c8ccb17cc33246dd812a024c0458009001e1cac04386db92d21b2606b8009001e1c72360c5a102711ade0528336849b0adc12682808d6b1d942e846b3869e01bc49b874313851ac622885d48d5f1b8434dc9830bcd1a5e17082dd046a262234ac5c50be2177a349c16101ca27ea346c5430af50a561598294823b0a3408e465f87522ee2041c69304be1a34041816f15aa22f432f4693842e1a3654b8aae827b03943aa861f0e921be448c810908c204f447740118022043a2fec2530b2a0a2215dc5fd0f4907164c18aa08263092415d8131038a04aa103c53b055507ee103821d03f51a1617082dd057e29ca33ac53b069919ae1d284a68ccf248c4cd4443899228120a1c443148903ce1e480f307f501a6278806881df097c12d814301dd040605f81008223044405f88c28c93192440f43e18b621d342bd437586ce2ed41ae82ed05e20f82102c54b040a) (q (ReplayFast.packedGroup 6 0x7e60fc8553042113c62d181c689932bbc0ea804d0c1d020e041814688db0dac1848623075510d62b48216885f23ec08e44298a1e0c5210fc21f0385108e00b8428827f16b43a589230e921a7c48c823d051a0ab44c885d3058610d409f4411823216621fdc0cb09910e560cb87a481e70c94079430b872a0c2a1dac399042d0ece5b58991037203842a742f181260a0a10ec21d05e10dee1d3874286c70c3c28584e486c303a44c840b585ba087c0a680b50115000e001868486af000c34b43458006233218ec0030b9d0b4e00182d2805f000c01742a980060aa217dc0030e8d09b6001826c80c3000c03042f3800629ca178c00313c10bb600188be84e7000c1da424f80062a9a11dc003115508060018992837f000c176413980060bca08ac00306c103f6001898c818b000c1b140a780060bc204dc00306ad02560018a768127000c4c4408b8006026a041c197151d010612780f709e100fe08c833b09d100f62458ab1095100ee2da83f680330e7c17d401381fa0fea004c57d0c85000e0048003012a010401f803105c60804007c1e10a4e0e62004c6c90012003c38680950126022c4b4808300321c04009800f0012029a009c1bf0006024c0208009007a003c2f8873300761cc400987210822167408a40138012003c0df801308a20edc59981388077002400780030be21ccc0df8013085e04e200cc08b012a024c4b48009001e06fc009800304761b8439585f10e66006420684230e4219143984019803206fc04583b30006010401d800906f6142c2364083801e00240418009001e1c340628721000601b4007800901160254049896900321c6418e82730e02002400781bf00261c7417e8053074610bc19c87330d9618540c6819704a61c1c2c886fc84e7000c20684f2818b002400782730e0208ec0458095012625a40df801300060d1428585b90b0a191438e87330bba177c2a880c4868b002400782730e02022c0df8019008200ec18e84f707660d1227bc089000513ce0df80190116010401d83b3068509ce1f18103037e000c1968425052506fe001823b012a024c0458009001e13cc2048415083a108439089690e021cc407483b7037e1c34139805316ca1c620dfc003001e0024279808b012a024c20a8969010e06fc39544f380061b742fa829385c616ea001c0030f6104e63d582930271133631e81388887110c09c44c98b9204e209bc1370271067e0cf81388883110409c4099813204e20f1c1e3027107360e68138895f261409c44a192ea04e20d1c1a302710e361c68138893f1e7c09c4445936204e2160c2c1027109be137813884db09b409c4025804a04e221fc73b027110de3168138870b0e1409c406780ce04e2030c061027110a649e8138884f288409c441b89f604e2089c1130271101654d813887ef235c09c43ed969e04e21f3c82702710ed629b8138870f226c09c429f853e04e21bfc93b02710d9e460813886bf2a0c09c435b93be04e21acc99d027107060e08138864b0c9409c433b89fe04e2171c59b02710a962818138853b140409c421789fa04e20f0c4f9027105d62798138825b133409c4119899204e2036c9530271006603680030f6200240078019082a1cf4043878d0bea04640ba877e823301b400187b1084204b40078009082a1cf420487a3076e08ec07482170f2e014c1398b650f5500660018009001e0784007806d00320dfc1c380030f6217d425f81790231085e036801906fe0e0c00187b1008200ec20e834280db00641bf838300061ec4020803b00da1e5c1a280898a0a04e2036c009001e004c1d180890476000c3d8808b012a024c036896900320e1c1c184050f4603a4296835b042e1dfc029864b02150a4e00187b1008200fc2cd89da80db0064004800f0026022403682930f6a15743c180030f62021c3c685f10f5622ec0b3877e85271eac043878d007e00ec2e6842f0ac225c43bf406d81120cb408180030f6208ec12a8041007e01b4140c7a9027109ce00187b10476095402081c90f521eb210bc003042e1ec200cc0030f6200643bf835b042f0254020803f07320806462813883c30b5439541bf8bea05d600187b102cf2bf409c40318a0e04e200cc00f00121bb41ad835900061ec404a839902ce1eb42cd850509fe1e5c3d58031003217d42dd403180061ec43d685050f2e13fc3d58175025a014c11d859b0012003c2da801916ce283c3d1873d01d20bf41db8646803308ec3d68175025a000c3d880950126022c3c8879900620024007801309320e8c00c87a301d2121c21881bf14d60ad41b487b50a761d7451288b482eb000c3d880930076002401e800f131e004c24c83a300321e8c243817508361cf417e83b71646111c2288a090f6905d6004800f007a00ec0ba4167812a0d6c1cc8041007e047e27b81388233002438e40c588c611c41b34049889a2c1a001c08b012a024c36d83cd0dc2000a00cc041007e00f443740038f1a08ec00180190f46046409685ad0ea61b443a589070eaa187c3a489470d3e2464062811f053217ac44880030f46010401e847f07ee101c3cb85ad0e96241c24e87990f221d244a3823b0bd21d5430f891900622044384870b0e1e198c0b3816f050a043c10c8049181d059e38480030f46010401e847f07ee101c3cb856904761d4c36887550c3e) (ReplayFast.packedGroup 6 0x291c1a785eb0c5e20442fac56b0aff14ac385453597c613c2285c24b17ad128e2d4874b0c7226840c8874912322eac3aa8683090a1d443678907140e17b42bd8c450aed121602681d4836f16c43a5863912fa1d5430f84a3036e2da451941b78b621d4c38b81b7036a142c2f788ff02c217d42548c3b090a1832285c5b10e96241c3aa861f07761c0c50386930a9d081e4be8907040d1416483897d0cad011602281d6840b00bc4aa414b85aa21ca0a0c09505b501ce0d9831f042d00764a3869f051a14fc0cb872310f61a3c10284dd0afe028c54f801d028201ca046c24905b60b74179808d0296171c13f81fb13cd0c260cb853f035a16ac30c87490eaa1d2c39c876f052a1a0c4be857b03ae13741d183a10752006c18486bf0be511b604a817f000506b62d586190eaa1d2c39c868312fa06b2198c2db05ba05cc17941ad8a7e065c0eb84dd0af62dcc00d833108d9053e0d6829e8053046414f802909d503de0a780f6829b0adc1ab82db029a0802113c17302fe022a07bc2270115017e20e840903c9010607b817d022e010402f80951425139612385a30b310e162a18a86862f1824207412f8ad205d2082c0a50bb100be51c81a7020a169c16a802f025e200a017ca39005e04142d382d5070a063418b858d0a0a2fa443687c100a60cec16084e5063e0bd419a8a370da51416082812f8be201b2017c105070a28e42e185c10b1a142c09784e506ba00ba1c3c5f10b0a119c3e88363884216ea097c105070a16341b14105820a06bc51c4105825e04142e085c309ee21f404d8a3510060e1c06387c0870f0e142e085c309ee0e1c4368505147104be51c81ad05aa0c5c2e28087025e216a264c535099104fe29a813e8bf314d42fc460f8a6a298a09dc5350275183629a890482bf14d40af43cb8a6a0f2a0b5c53502d5180629a89f68beb14d445c45f38a6a2b9a2f7c535121d01ce29a80728bdb14d43a745db8a6a20f22ecc535155d173e29a8aec8b9314d454245a18a6a2ba22cdc53512ad15c629a86408ac314d4420454f8a6a20821a9c53506a514de29a86008a5714d430645278a6a1b5a287c5350dbd142629a8630850b14d414245078a6a18a2251c5351369128629a86d8881f14d430743b58a6a2ab2196c53513d10ca629a892c861f04dc3a4426b89422f8c39281e4820b28e40d3810514d2079a131c4fd081d04163d38105147206bc0c685c504c62154063867f0f7d098e08287a7147206342c2858d04c609ac05c80c70a6a19fc2d487bd0f861d243aa823d055a24644a38683134217ac12e81d7028a057a135c1af031a0bbc60589a10b5e06cc3a48217128e15a43174263894604143d3832d061e28e40d785c10b0a163c2c883b50066014c02883ad0b521d243a58947120e2a7c135832904c609a405f871c84c70a6413185e90bd615ac23f83ff0a061c8406387ce8a0709ec1db87030fd509ae2c2858d04d50ed63d38a39035e06342e085850b1a16a43aa868303a206cc135c26b11a20bbc15e83b484d716142c88916820b0c3c082829d1161041651c81a7020a0a744044105947217140d78105018e140a082c1ad035e0634082829d0f8d04162d8874904d6089414e85350b621d54341861f0e9224643ca8857104a20fc4ff823d055a09745b581b503ae041451e426b8b0a164414e8701017e2e8c13544a3861e0c5c46984a31472069c18b880d035e1cf406387cd0a0b063433f430f9472069c1c2818d062e170c2e085c50b1a1734272802f06ba031c1c0830f15ea057406487e90a0a205c51887d68a0b16a43aa861f0fb628343db44e3836623421c2c5c10b8628e427185db0b0a155c1ae8bb5070911be2f88b4c86372a7c55183a306660ce40288742812f025c41143178b22094c01585070b82170c015831709c606342828a3506ba0084374872b01a61f4418d846f0bc50c6e2f8867f06350c5e2828a350b82170c18b85850b1a139427485570bb2063401080d30b721f4433f8a108a0b17042e183170b0a163428284e509d2155c2ed802b06ba0e1617783848a0b17042e183170b1a1414275802b053a032c38045078196026a282c5c30b82155c1ae8bb50a070a7438044f78d420d745da86e886870ebc1a14413810e189a1fdc3a309ee0ce21adc1a712d90d062288543167d0c4617180890b79019614e841307f60c441ad83470682069c0d780d300c912762ce84090b75103e23385e2831306242f3430b861611942ef42cb8a761ad209dc13b059505360a7814c81e7103c079430b88260c2a1fac46507e911e624e847888eb127423a4473893a11ca212c49d0849126624e849888ef127423b44bd897a267a25dc4bb133d12e625c899e897f12fc4cf417b82f6267a0bfc17f133d05ce0b9899e88bf117c4cf445d88ba267a259c4b3133d05f60be899e880310044cf44b5896a267a205c40b133d101e203899e883f107c4cf43af875e267a24bc497133d12c6258899e88d311a44cf446788ce267a235c46b133d1196232899e884310844cf45018bea267a204c409133d105620a899e82f305e44cf44ff8bde267a27ec5f3133d104e209899e89f7155c1c3430b8b1e17042e1830a83c31b0419281e089f3014c19b84f78cb616ba20ec41d133d13ce0ba83f70a420e3a09bc2ad026d05360a6814b132d08463608325164d))) (q (ReplayFast.packedGroup 6 0xa8e27e830a82b31b040ac428381ca0a2c245814884f313f42f1426d8ce2103a10cc21913a60e7419c8333009e1d0a097c52d09c2137c097857484bf081c3a54259847a185212bc241187d093611f85a10b9d08761ad84428407179c2f482b50929078e01785de839700bc20840b3853202542f585e9013a12342498c1a810705f420f804105ba0b8415f8095016e020c05984be816b02d416d419993d60874126414797c6005c0a34159878a100c0ac418b86e60dbc19c4159864a0d640ac892e830b04b430d417b882e0c420acc159093105be04e809482c714040b34153876e121c1f34099883a026200ec28d0c9e1d6c3b387610d221c9c00e41518b462f8c00b88d1028f0afc04a82f314cd04f60f28216821b091c0f141018be216ea05cc0c5022a026c23c8374814b259c37a88b0811f018c20f811680bb2f8c136808f03ba0174052408f97c6168c052808f048e031c0d28153018a04e41cc843e814b091c139408382f60ebc25e40198032021c032c2a70fdd006619387b701d216b43a4891913221f8412487550d06187c4a387e5011a00643fa89a90fb6020c3f780650fd2014c0868ab1014a21da041c3270f6e03a42d68749123226443f0824900321fd44d487db0eaa187c37c87e51532124c04180a582162de430081cb05660982041c3270f6e16b43a486f91532124c3aa86830fca020c052860103ad0296159818b02c5020e19387b70b5a1d543418877028d006605287dd064e1edc07485ad0e9224644c880190ff61f843a5897d0df21f9404683e30a922a1c05c81970fe602045ba8c170afa0fac24680830ae102e612487b704aa279c13c81010172032c06080c305061fba052c3270f6e03a42d687491232264400c87fb0fc21d2c491897d0eaa187c37c87790fca02340fe80a50ba62a1c14886a70d521aac330813d0fea054449c87da827b09243aa861f01d226a43ed810b021204f4026816e82a303a4572815103322dec304415189ae305c2be84c30a5612341f540a581d21d2448c89910fc209243aa861f0df214ec2a087f51352042c05287db009a014c1de848d052a175a00cc3270f6e03a42d68749123226443f0874b120e02342e280190fc613f42ef844714fe0fd200cc3270f6e03a42d6874912321d4c368875512161be43bc87e505460b140b1826111de0864249848d158a141c4c18039003205420afc3070bf1028617e8a8f145225ba046c487014213d412c8459011a099a050c259059e2fdc4e380e90b5a02343a486f90c25023624385ad0e92251c2f3868b0df2095c1f182e90ea61c5c3a589230eaa1a4448c808d05660ab4151815f06e20284229844b030a0f9432c851b06421b14250418597d60fac12f83bf06421b0c36386a50a4e19dc28e85170ba60a44101818503720654301415f85660ad401c408d84b2169c2fb83a50b521d4c38b8487164a057434582ad05460a6404682dd10a1023634582a305320db43f1815f011a1f6a1b6c487164a057412c868b05460a641b682dd10fd0db6228815484b316a43a886cf0ea61c5c1f7868b05660ad415682a30532121c2d3836d06e20ea4223857b0a5a10a412c837717921efa12cc68b05460ab424385a90ea61c5c15a82b307de0db41b8844707521d44367857b0a5a09645e48800885314942f143778a5a2f2429687e10f26207429f8861005e17820d4c1a908510dc61b884a884b30f8c2d687490df20ba43a886cf0ea61c5c3aa868307de173434582b3056a0a8c243836d096a0ea412c8579094e15ec5fd83eb0a2e0ddc1de852b0e0a116a1b6c4870e921be45f583e305d21d4c38b89470ace00e45328847130605ac1b64567890e1d2437c8beb0ea61c5c310445b88b6129a1f7c48701d216b43a486f907de1a2c4a383eb108e0acc15a8beb0ea61c5c3aa861f0ace00e41de83e305d21d4436783a513060ddc2ed42578b02095c1f543a5956a3092051c9e710cd028605080a309550dc605484a682bf16b43a48947137e16b43a489190df21de43a986d10fca251c24387170eaa1a0c15a862307d616041df83bd04be211c0da815f0c4e0e94335833903ae0dc400f856b0c19189e3f2815f0ef21c5c36883a316ee260c1b883388c470a8c15982b50b5a1de43a984870e2e1d5434180e904b212d4310c16b164912d62438ace8963032c06c809a88db16a43a48947137e1fc42f584830bd215a455187530da21de43f28be3153e15ac61187430656106c58787e887f3168c3ed8be311a1000e27e800308da05cc17982da87ab09c4000428387f216b43a589070092248c3a489471232021c3f187e5163617d405287e10fe20a0c14c86170b0208fc25883d485070a0c16d827f0b8e07ea1fcc5ad0e96241c02489230e92251c48c80870fc61f9458d85f50fc2029425a86170e3e0fe225ac0870b5a1d2c483804912462c6c05287f10eaa187c3bc8581047e0f5425882b50566095c082c109020a042a258c5ad0e96248c58d8749128e1de43f285eb0bd211fc2b580470c1a0bfc3f440a58eaa187c3a489470ef21f94074813d0212042c05285d913060acc2f443f98fca1fc430b8299050609fc2e381fb05b212c425a83f88c2f17ac2f4825d0ad605142958aa48beb08f41a782ad12b218bc52385f5092918562d688f908aa113415685ad0e921d2c48c8947120e) (q (ReplayFast.packedGroup 6 0xb6c114822d042e13043fa820d85fa083207ec42d048e167c13580fd01fd10b62d382d50a02169c1c38b510295067617e819c86270b543f14283896e0ed20b9c173062501a6034831283fb07f41414345868a0c4a0a6c14d0625025e0fe809683f307e4189434983fa0d22098c1fd026110a64f18312882f1114189435786ae0c4a208c1fd1229103e26583128347068c189440b8a660c4a095c1fd0255002e0fe800a87fb23d418941df83fa077a1fcc6bd062501f603e83128403080418943f795120c4a03ac0750625082e105831284130824189422f845e0c4a1fac1fd0ac90fbe2aa831287d7154c18943e783fa158a03bc077062508ce1198312836307f40d8423983fa08e203cc07906250f962ad831287c71574189421384260c4a1eec559062506ae0d58312834306841894235846a0c4a0fbc2b7038e02d446740a9864602a207ec1c1044d03ce2e18ad280c707dc18940598d8203cc1928063002e016407e43d18b521d2c4838a06870f104c3f1433f91be236443a8bc7005e13f42ee4315818e03440df84ea85bf14b42bb4265811216e20a0c3a30282060e1d1857b0306296211dc2ad0b5e0c943a4820f9232251c5b585e903df06cc21a4173856e171448d82a9035607bc09c41418e861424587850e81430c5430287c105be028448d8003005606c411d817302fe08040a040a181421ef20afc9a30f4902864e3820f0fae0c5416f87d30b561d2c4be8749128e246405087cf02be09942ef8c470bc616342c287bf0a5a2dac3178a1d036615a43e38325042d057e132818d062a28e42ef40a1841e1f5c18a82df0fa616ac3a589070e920edc0508979120613442238c470f7e051e11e874081430edc10787d7062a0b7c3e985ab0e9625f43a486f90eea1f0c5198c190142051c62385e30f7e14b40f9815f09b9051e18a82df0fa6083c3eb80a10b561d2c4be8c1914661d2437c87750f86111c233896f0fa20c1c49a8146862b13f415d414789ae13142fc4025828e0092107c20f057718143e0420f89fe083c16f87d2841f13fc10782bb062628245ed85de8577083c18a84150f9a10243e7841d0f8e13fc2ef859104a6063415d420f862a10543e6841d0f8e0bf420487cf076e13fc223820f070e0f444f186f3062624341ca81670f710c5627f8265100d0b7e0f18205041d099623587b6841f11742338bd8838714b42a18b1309d5062e0d7829d0629060e19187430d8601440c5852680ff251c24582b500fe0a2c558814882b7122c52c850882af117c1ed414f88060aca09ec0e9132904ce0a78312822f2ed41ae82ee81ef021c46540d78be20b8c08185b90b760224454805301ae16442e2825315c606340eb86790cf61a0448c890712fa193436886b30306105446540d79152133c2ef8b7d0bba111c1ee82cd084a0bf422e83d917aa1bdc2aa868312fe075a05cc1970746099203dc8a708a222ca034c0690a02045c06583cd02aa02e2034c06900f604cc23b84b3052501ee06b8069027a0b6c06580d907ba12c405c80c50b7605fc2c580f700f6239c2af820e827b032c100817302e202e2034c06901ae04f41718258827b032c05cc0d907ba02e2034c069022f11dc06480d5013604542394069847601a416682e1046608bc0e182dd05320d5c24e8b8b022e032406a8139018a0bbc11182e3042d045e23d822315c608f43f883b7022e160a034c3ad08ee0eb41ab815705be0b8411982dd0402056c03487b6822f0b8c04c84c1027901a6210811700d212f419f85be87b70f6c23384ec87b7003423587ec8787150c2bb4025804a073218cc48917fd02a605486b685db11840824049809215fc40840e781ce1a6a135c23b0625019e1358be300cd05d61ed85b505c6046418c803b02ea0bb4294877a877f046427943b18a4205d21d2c4510ba1002617e853b00122cca1bdc53b08f906760298a9306f60ce20c3c18703390c2e2968be082af0b7417083fd02ae0884045430182fa13f416e42a784320354064813905de031401882e307ed086610c87f902c6086418087fb0ff20a9c3fa853b0fde114459d85d10f96309a180c7f905f317c40b341018b3a102408042d38fde096620a85ba84331fd410c87fb039209643ef851313ca0a3418942598a761f9419387b7054e1fbc548825884bf16a417e825e84331fd42d68749128e086427e83bf0fbe00643f882ad047a1f943bc827112b218bc23f856905f21edc2d687490e961d4448c89070d9e096c0d9841b0fd20c2c3f7836d0a5a178c169830086170f141d242d3888e0fd425982fd16ba0b4a180c99101c20d3c483895908fe2a7c27e82ad05c208cc189853f0af60e6c1cf83a70b6e12ec185840f08660fd44c581f30c110be627e817d081612e416e84bd08ce0ff41d88981086d08661df87df02da00643f882ad047a1f943bc85ad0e921d543a587531232251c0b0897d0da2264412d89590c5e03840d985690ad6106c3f4821905fa0c0417c83c2877f072400183f90532025404e846c81a7034c42143bd895a10b425543af88920f421d2c40105a50e7604687ce86ef232c046884284cb14fc1324375874e15ea1b9ca010a550a0e2c6812d0bba2df42b1416182c20ad4141410f82ca2dcc087436d8b5e1d2c1adc9070a310c2e4ac842d0be90afe27e84650b82177a159c3c50421) (ReplayFast.packedGroup 6 0x248c58d84a1010e251c48c8aef048203841768616807f00943fd802d0ff216b41a0874a806b248c2a485d0804b00d43ef806d006a1f7c2d18025079a021c3f18535056e05cc07a807c806b017c01687f90b5a1d2c4be89070e92246401285c50b9a0f34124803f188e0c2c5be8035088e11d43cd843b087210f43f4829914fe0f4c3f885810d820c94484403f805a1fe4048803f00be16b43aa861f0e9200943f2877900321fc436082fb0f6e0584251806f036d024627e80ae80bf00fc0e48255005a1fe42d687510d9e1d4c38b86d10eaa1d2401285c50fca1de43fa811900321fc436083670fd2250c02f80870fc613f41d18091088e2aea048c295010e0f4403f8a5500ce060c2b58afa80cf1d0c4e1816a80bf1714623820516fa10ec3f6403f810e00943f187db0b8a09c401687f904920e2c0b480c3018204ac0c280190d821fc2012c0870fc61f8401284fd007e08643ed802d0ff21fd41e680670b1a161426a826307c6065c0af87e900be1f7c00c823b0fe1019e01284fd007e08643ed802d0ff21fd42e683cd0bbe177422e83db07de04b40cb815f0fd2017c3ef80190fe21b0411d405f89fa246c0418411175900fe01781e3040a2df422e87ec804b00fc3ef85a300be1f6c02e8219004a019a02fc03f0fbe017c3fa806d823200bc48d84e501860c7202fc02d0ff216a43a4894715462a7c3a5897d0fbe1f944b983d10ac21f7c2d1802d0ff21de4283809d13420254271403f805a1fe43f2877904aa0ab411e80190fe21b0401f85ad07e21d243a987511232251c36886cf04b609744ac89fd186218bc31581b301ba11fc2b4805f0fea05043f480470b2608ea02fc1c90fe21f943bc836706be1fa418f815b06360bdc287403f805a1fe400c87f10d821f6c10c85ad02320a9418740358ff6311c2ee8b7d08ba0f6c10280e2805b00fc03687f500be1fbc01a87fb05c616e404487e9005a1f6c2d382d50fc6009c0cb853f117604041b187f10f6e0d2402989dd0fbd017e171803f12421edc013825902f61fa403687f5005a02e43ed403f806a1fec2d385f1062500d601f87f507da017c19d811905c6009c2a1802d006a1fbc1d2875b0ec6054c36787f10cda169201ac06d07da0cec1718365006a0a0202fc41d082a017c160403f8b4e0c4c04887b7099a1fa401f850116762762048c0910fd205ec18881ff0fde107459b87f0812300fc01687db004e065c43b867b0cfa199c39c828f06f614043f1403f85c600b43ed80270b7202243f4803f0f6e014c3e2802d0fb6009c33d867d12fa1ce41ca837b05a500fe2dd85a706c62cec5f8403582ea0efa016c5a70626058c01682f90ff500b601a802d0fd21fd459d8064805b00b4171811302f61f7c3f789b9144608a43db402d8a2200b43fd4035806a058c01f87fb05c611ba01fc1a7019a1fbc01f809113ce1f82066c50d034e0d94171811907da01b401d83b106fd00fe0d384510baa1d84378803f05ea2d0a05fc1210ca2141a055c451090e0cbc4df84a906e2086c09d4091851a009a03ec9e70822249a034c08711a9013e58983dd09d5009e01383ad064e009c56b402d85c628ea013c02d004e022417185b8804f02ac01682b9059a024401382530b22013c22384510bbe1e22027c069004e279c57182530b2200b405f84cf01220ae4166804f0bba177c2b68053054e0d52027c0090f11009e05f82b9059a0bf40668091031a06ac0d0807d142a009c37987130eda243426c84dd09820bac261804f0a761e22027c2a915c615b45bb8a9f0a7a00cc027807080fb024408182b9005a01a406685bb084a0b3422384510f121a5403e85df15ea0d14064817101e6163c08882ef09320ffa066c2b9005a0244081859d084a0a4a05fcb97005a01b2034c2b900d100d601a87e280d3169c16a8387029500b615c85a7005a0b5403483c101b501a615c802d00d207ac4214069805a2e2c2f882b900d2033404882470b3e246c55b8b15035603f439980bf119e0b5c57a40fd8cea2e5a06dc839010e210a066c103019a17c407e40cd819a036c3fd40fd806a0aba06dc02d01a20cf406382b901222c545fc80fd0e3100b606d802d075a0e4456b40db805a035406887b6805b077406d81ab13ce2b8c113808703ba036c06a87e3005a024411381dd01b603542f8822f0fe207fc3c484510a762cec59a8243167e22043ca83b906061c4c3b682ad094a00f4611422f876e2cd43c4402d83ba036c5cb802d035600fa113c2b903ba036c06a87ee83bb0ae406487ef03ba092c58a8b9683bb024406481dd044e07fc114c6450fe1089e04380c9149d088e2f8878883bb021c06481dd149d083643685f11165077604880c916761fa206dc10304aa0ae404880db02aa06fc17780a7082617c4399864508a21c842ce80130b6a10341fc870100121c6207ecb3b099a1c02057c0870fc50246048842d0525024621684150842107424e80af012202aa057c5390fe102461668035070e10b407e809103420cc411982e1044e02bc11481dc827b1704214407d80fa28242ef80db07c60fbc14340fd95ae102407e8053041a0924571813d17150836171842d04a600ac0c68b1500a6072402f82cd045e0d5c1708ae3043e04f4424872d041a030c2608599042e14a4111422f885a094c0c68b1500be0b340bc8227045e)))) (q (q (ReplayFast.packedGroup 6 0x260c45180bf0afa18ea05fc1e903da0c5a055cb970a7e0e943b28717094a1d6c4a3869f051a02fa052c103015602920a1c1431165059e05787a705aa27d4111816682871e9c16a89f50a02010405981e30d2a177c2e083e706fa050a105c5a10bd5022627e808902620c020ffc5eb0bd211fc2b484408133082c11685c10731022627e817d06020b8404b8221058d00d600b84fd042a00d42c785dc804b0b544fa802501321e9a01ac4070421009615c87a701122e5c10c81c914f607fc10e80350f3a0074571802513cd00d65cb81970a7e11441d2834d052e0b2c01a875b0ece2e2c17283070c3a1c5c33d8393094a01fc2f784ee843b1f3438a87ce84331e9c0448b9705aa27d429f8a7b015e26e456b815117160864465843104372b8c5c089e6843311441d2875b0ece1d843b286f90de21c5c3d08393094a115c10c828d128e1a7c0b080bf937a0ab411e8483017d08665718b9313cd050e1c48142842b10140f5822b03c1022616a89f50f4e02241718a3b0f1105660ae8742819b0c94023c94712320ab44ac8991019a011a091c52b0c1a195405ec1230179043e227854b0429004e1e286c1064a100c0ac800b002504265ba84d713da0f2a032c10902ca0192084c10901c20cb4304810f07520ef4307417b80fa05ea032c32d0d2601920a5c2fd0746052c19983230d8a183c2bd421586061412010c3e30041083e2ef85dd01aa19220a1c0b30285082e2ee8b7d0a420f9a104cbe116fa0f9a0cec8df080e1004459819d11a900861f78020815f02bc40b420581421f620afc12502bd07ae2918521080905c609481710022024c105827e83c702cc2f141dd8166177a098c5c5188e04c45f041d98166010457a405f80be17220e9c7170da201dc1d186ef05ee129c0b2848100cd06e64a38919056a2ac40a0814904c218ac24881b50c1904160828ab113f505d624281b50bfd01262d5874b12462c6c4838749128e24641b082ad069e25643158048800f001c0ba41b785e20494045417f82fe294a0ccc2b7170a07dc16e85850331050e03e84bb028600420d8c5951456067e1258732820f0a14083804d01c2182c0da819103a5049e2c885de80ef014c1fd407580ea01dc3998251024e0bc202cc40300b20aca0c5c3df1731061611e8596822f2ed408b835d027304e410b418380820b820bdc091018905e601a890082ef021c07e417584fa181c2f5417180ea00420b6c1970b5e1d5434184b70ea21b3c3a5863912fa1d244a3853f0f4a13bc4418ae502020eac35c86e71562202c304416b954614fc54f816987a2176a023c47f01ba011a0afc011041209fa0aec05315d6283209ac31f064a23c443a4011826a00420adc469002101d603a801080ef01dc008415782ee004203cc079002105562388010825304a40084125824a0042093c1270021019e03385d8809309ec024410590f204120a9c2eb0c2100ee2d9803a82970ee41d74141856a0a2a09dc119031504be01387a682231174088412b848e0732090c1d9043d047604382cc822715e42bb83a30a8622ca003c215000d02d612388d1016a09a2088c4fd06f1042e13681b882030dac1b784dc81fb055400840598832016205fc275017e09da07bc5ad033e1d2204cc501013103d60b8801081e7237c046884e81c7117c00840d588c60042067c157002103362c48593041d01a6034887e8193232c074884281872f8c2d18624818303dc43a40b388d60042057c0af016601f40f340b3815e009401340af84a6092c386809181aa004203ec0c9002101be046880e80d7033c00840658652042a02fc32d13f101060bc8010807f140424e402d83a22dcc1d54025805606c200cc2f50ea21b3c3a986d1072e04ba008c065004a1fec01687f90fca1de42d687490e96251c491803f00d61f8c03e87e100be01bc3fa853b00321f7c123835b0fd200440be8273083e08d402082d901661fc2008c0250ff600b43fc85ad0e9601ac3f1806f0fea248c29d85d1088e01f43f082190fb6017c3a48947153e2c6c3a886cf0eaa187c1e687b700022b1c0ae80110af5006601287fb005a1fe42d6874b124601bc3fa853b0ba2113403e87e100be2c6c3a4894712321f9400c823d055a185a037c02500fa1f8402f87fb005a1fe42d6874b12462c6c01f8749128e24643f28b170fbe006411e82ad0c2e11340378a8680fb00fc012806b005a1fe42d687510d9e1d2c49187fb0fca09c403e840b0fe901f658d853b0c9e1744148844d06e61aa2037c0250ff600b43fc85ad0e96248c58d803f0ea61b44483874912321f943bc852d0a7614c43fa8119162e2c4c10e829f09d60c543ef87db0fd20bd43db834f126e014c1eb859b074e0ce202fc0250ff600b43fc85ad0e96248c58d803f0ea61b44483874912320e94296853b0a621fd408c8b171626087414f84eb062a1f7c3ed87e905ea1edc1a7893700a60f5c5cd8586807f00943fd802d0ff216b43a58923023a1f840b680870fc600fc2a187510d9e1d5434187e5150e2c6c226805f0fbe168c29a81c70fb606cc3468577090a2d241d5856b0a6e1b8a02fc02d0ff200643f880250ff605b42a18a87007e16b43a58923023a1f8412487510d9e1d54341861f0e921f943bc83c30af615ac2b7839b00be1f6c4d487f506b61fa41038407064a005c53a405f889a) (q (ReplayFast.packedGroup 6 0x1d443678025120e1d244a387750f7e092400987cf008e0b6411b82f3046204940db827f0b8e07ec12940478532024c31585eb013a140a009c0090b5203c4009403f846e0bcc1188497116e06da01cc003001227945cb40379402048a01aca91059900c608e89f48057000c0048b970a7e003e54880fc8007000c0078039059d003e0078009005616a43a584fd000600245cb853f06b60b3415f84650bc612c41f3402b80062e5c29f83a307c20022012c059172d003e0bb800300722dfa001c009172e14fc0078003032e29ec10285a9035a1d2c4be89a10d32007601b816c8007003c00e80250006202440c87ff054613f40cc808303b1000e012801d000622cc0a8884e80070074012800f00062e2a012c02b059e00ac4598819001e00245cb853f14f608142d487490ea2005c367803511be13d40128030806b1d241928013008e0634051402b803a003c27e8255001200ac4048089040a16a43a48919007e203c1b08034807f13f41928047006b2004019c0b3188d00ae00e800f09fa00240bf833101260a6404c802b040a16a43a4891903fa00cc42b818516d622a40d986c1042e01f404882ee806713f40fe8331053200242d48749123205fc0498255002e00d4018885d03022e0a018c2c5063e03da015c4fd02fe05f406380d11302023c380401d82ee21b400e88390056091c0bb880302562f8c2d180ff002e078420d812d0fcd00ae0bb8be8803b05dc5bf8b97001229ec2d587510d9e1d2437c800f040a05dc401886d0a7e005c09a801d10ea13d407b80258bca15da00ec01700122e5c2d5874b12fa241c12a853f080e1b0459382ab0792029c17a805b068d004e3a5897d0e92251c5cb853f09ba135c17a84c10061003e00981c900560d24007801d107e1e1441d8845004a053c421402b83920d24007878510760094069400f801216a40078755006600dc5b14013802600fc02a87ff12361044015870c80ab015402e8b8b048e01f4061405d9716246c0d2807d00c21c0202ac05d183d00fe0098177100620e45f482bb16fe2e5c29f80090b521d4436789d70e92251c37c874b02ee1e2c43483d1021e00fc43a848701ce1bfa01fc24702ee21b40e68017021a2f8c07c841b17fa08b40ef40138f1200240468255172e14fc53d803f101220143be880f0f7216ac3a487550e961d440b086cf064a275c0238801002620341e8810f038900fe53d8009011a00fc02a829b1195015602a879d01960364356405584aa00245cb8055031a064c0cd89e715ae16b43a487550ea61d44112861f0e2e1b3c03280598ade2a8202ac25500122e5c29f86c115ae16b43a487550e961d4448c894702c225f436784d713ae130426282a900aa215c02c885a80ab2dac54f810a807f29ec00485a90eaa187c01f88790ee900fe5cb853f001216a43a886cf13ae1d2c4be8699021e1d543a48a7b07a22b5c0b081c4807b05dc4fa403980122e5c29f836c80372e5c0cb80090a7e0c242d4816d0c321d543a587390d0625f444181d709ba040400d4031802e101c1928423068e0f2402d80a680372dcc00d8054803b2e5c00481970a7e121c2d487490e961d440c486f9128e25f4367856f137e007426b4025972e065c004853f07a216a43a487550e961d444a3869112fa043c367816b15ca020426e83530aee220c18386890ade07d436a400f972e065c004800f061100764eb857d07d20c6401c400f80122e5c29f85a90e9625f434c83d10ea21b3c4eb810f0e92251c5198561114602142f94009972e0b544fa87a7001e07240cb803105c600f4280803f04b20b34020818305ba025c1108239015a02dc00e830500120a342238ae3002212ec094849a803b0b544fa87a7007a14045cb800f00620b8c012803f0a7e010416e8299030607943ca801d15c623844f381f7012201f42b48121027100f615c8b97001e00c40388b3b007a0c32038cb97001e00c42e680250a7e229c03d83a505961d8430e872706961fca018c2d513ea1e9c0188501001e2e5c0cb80250a7e29ec1498205082a0b3449f814280632e5c00781970f4e0b544fa8031014a29ec03883a311061cd439f8739128e1a0c36680ab0fb2213c02989c30b3e07440d988d1038e0a6404a8ae3137e02745518a9f0e8502ae5cb800f0746220c39f86830e6a251c3d382d513ea29ec0cb80250be2256c0f282e303fa2b5c02981d10366085c2b48099016a211c42240718062003c0e4802500e10296018800f172e072401282cd117601c61a4883e8063003c53d803115ae00f605c8b9680631e9c16a89f5006229ec0078b97004a22cc10687c70526256c06b843115c61714173403185aa27d43d3800f172e009416688bb11661e54440820d14f62b5c0188ae30b8a0da412481310ca60822018cb970a7e08f415683f111c215ac018888313ae0e8403889590ee61db434e8639076900c65cb81970e6a1cfc39b89190d0618e4141400f8f4e0b544fa80af02c60ae45cb8167001e2cec1d180af0a7e086c1468a48801f059c2e680af0f4e0b544fa8025172e14fc453807b074a1d84378803d107e167c12381cd08ae0af445484af006204345f1842707e6003a01ecb970a7e059c1d287650e2e1d84378875b128e00944408795015e1e9c257803d014a1f1c252839301562b8c4f3818d09b6292c2a68b07060e) (ReplayFast.packedGroup 6 0x18d2025c01d0c6d011e00e84c6807f26a4001403987d6000a01bc551000500d62748002806706bc001402d87ca000a015c5570005009e2738002804b13ac0014021834e000a00fc003023222cc0898053138615a403981d4803b133c001401b80960cd2001c2b900060b32003c63f003e1822001c007003a000c48d807d0379001e003801d003616a43a4800300420892003c01b0b521d244a38003004a001c5c583fd012201f43178a410b2a162c17781ee800f006c5cb80070b521d2400e87510d9e1d4c368874b120e1ffc046880f029603344044025803a000c5718021871619ca00ec01b000e169c00e83cd023a000c01388690f1621fc29280250041009e624801b0b521d5430f802710f200aa013c027003616a43a5897d12e6027a015c027000600942d1802b123605cc0d5807d10a900ae00d85a7003a001c00185f7029a219a013cc49003616a43aa861f10f2006c2d4874b120e09ec015802580362e5c00385a90eaa187c3a886cf0e9231241e8874b0c7225f44838683128e2a7c5518027005a158401281910bda0eec12289d70ed615342a7402d8cde141c02685fa804f006c5cb80070b521d244a38aa307a21d2c62486390ea21b3c48c8a4113220384013402b9716001c00d8b9707a216a43a58c490c721d4436787550d06187c3a48161052a041c2518655017a009e0da8007172e17bc304860f13ad00962a38560804321442e2820e803f06d411f80ee803b000c01387a7000e2eec5cb40078006009c003401b800604ba00bc15f0401001e3d382b9059a00740038b97002e16ac3a5892303b61d44367897d1282010415c811d0a762794543869915ca111c226801b14f60f5200dc00300ae000c5cb86870a56130c2b5851f119207c2003ca7b0082005c15c8003000e007c00a801b0166228200fc041056e0fdc067801f05b2004c10081250021006e0038255172e005c2d5874b040a18e44be89070eaa1a0c3a4894700820ae400a84470166033c1c987b310ce145454f801b15ca14145b0860311fe0c0c242850f0a0e0ac4558849113fa046c319401b972e14f42d58749128e2a7c3a589070eaa1a0c30f8ac707b22c1c2a784d3096d001e2d58749000e228400f8224800f08140208007003e213c3d9801a803f13f4019401b803e000c5cb85ab0e96241c00d85190041007e0018017172e16ac3a482950e9618e43a986d10eaa1a0c30f86f9003e008400dc0170b561d2414a87530da21d5430f89470572047400d8104802701e4009401b80062e5c06e80e501d2067446f83590792024400d401f8a5e14f417e80531526298419c83a715660564304848e800f2e5c00b85ab0e96081431c89070e92251c34f89190572000c00a844701660e4c3d9884f10ce26445b582ad047a0d3c31781b5000d005e00b801d857204741c3401794f60ae408e801d172e2794001853b0b561d24543844d08aa1d2c4be801f0522005c123835b004a1ee40a887c6804b2e5c2d58749128e2a7c29d874b12fa1a643a886cf12461d5430f82b9023a21e456381050aee03742d18c1b02de09a200bc2b9023a00745cb853b150e2e5c4f280030a7616ac3a4844d08aa1d2c4be801f052209c400b8b8a803f2e5c34c80030d4e1aa4334852b098628cc431856b0c76007c0c34017972e16ac3a5853b00060d6c01287b90f7e1f1c11981a11482005c53e4025972e16ac3a587550c3e21e41038307079e2b8c5cb853b0b561d2c4be86990e92251c48c8a9f03e60eca00ec0030f1202cc00e40219166008427e811108ce04f460940219166044405d8278803b13f40888279024e0ff4010401b833e0b441294013963201d2004c08b00c609fa001c003079a00ac00e806b138d000e5cb8013032e000c004853f006a29ec00e87cd151e006a00ecb970a7e002400985a90e9625f434c8197035a00744d0401b94f62e5c29f8009000600d400985a90ea21b3c012868d02f2065c3a5897d182e2b9434c87550d061f343ba844d0036158433786e5037600b2009c00300122e5c009803704be0a8201bc2b90026000c0048b970a7e10bc2d4874b06b6086a009c2b914f600f40018009172e14fc01a8013100a1df440687b90b522a1c4f280410e921d2c3a8844d08aa0a3437c8947120e1b3c4008025006e203c02382d9012e15ec50085270d861b9419083ab14de027406e80e9011609bc3ff4037972e14fc0048003006a00f453d8013101a16a43a5820705ea279414688010082202420386c1064a00dc27882b7119e03ec0e082d9011602c41a14037807a29ec0098b970a7e00240018035101a1ee44f2828d1002092454384550b521d2c2268207060e1d44367802512fa1d5430f8749128e246416487ff020a0384513810880272e5c29f8009000600d41648013114e1f340a888fd051a16ac42d87490eaa1d4412489470c3e1b3c01280370192041201bc041002e101c360832503fe00fc52b4013972e14fc0048003006a0b24009879511021f1c2d48a8713ca1d243aa874b0ea2113422a828d1232251c30f897d0d9e081c42b8025060e14d441f80370209004e164800300122e5c29f8039051a05445c58a870b52113422a87490eaa1d2c3a88919128e187c4be86cf0d32009410383070026041443c803781ca03840848193006d004e004800300720a3402085a90e96))) (q (ReplayFast.packedGroup 6 0x27f4006803901661782006c2ad005e10ac22e85b71575002e15c8005059a021c003886d0b561d44367874b120e1d543a480db001600e40598bc88017092414a894705720b34043878b10d200bc215845d00562f2452d887505be15ec1ba856b073e260c28182b5156203b40a08148800f0ae41668087100616ac3aa868301b61d2414a894712321e2c035809d0102023c032818f10ea0edc0038851055a26440a3862b01d627f4051804d0a0e0654022400785720b3400384f70072008c02a40098006000400282b901b60b34043807b00ea2fa405085ad0e9224640048851026e0d8436080c08013008403d8097057201d402d807501060204059805509ee001e0058114800b13f401781dc8003000c15c8019000201a453d82050592213c40c88a1000a16ac3a48755128e0a5430f868313fe063c003818d096e0cb40824007857223542d587550d06063c4ff87530da21d2c483861f0e920a5445087b3001e22cc0298a6111fe1b1c506815d123a02a402f400580820ae446a8205059222843d980990b561d243aa874b1232187c3418907000a22cc0298a61000e111c07180cf1316003400e8029076a02144334007802a004c00b8011001a084a002c74b120e026403a806b004a00d45c8809e80032e2c0018019007a010407e800700d619cc0008005031a00cc03e8a7b0e0219fc3984005870a111c00d400180820ae403a8a7b000a0004223815b150e062c04a400594f616ac3a58907059209c4048807d04f600243ba80050f8d00262d5874b120e09ec3a482950eaa187c4a38879020a03a401b8700800f03f40038543001216ac3aa8751150e1a0c3678447078615a4013818d0066073c0d9811f00fa0bba013c04100370ae44f38a7b00010026004807d00b100264028007027e279c400400780820ae403a809900ba009c01a852d07060bd453d86730b561d2c5438907088e0004003802500b5001e004897917a900162d587510d9e1d543418749123200141db802d05221a9c35486a50036001c01f860b0e8203ac025825d0a620dd42d040078b561d2c4838006805b16ac3a589231636241c3aa86830e9224645a382c30a4e0d4c2878007003623fc0238256803708fc0da865d0b42096a003c2ff12f100162d587530da21d244a3891900860a4435386a30d8a1aec191801b000e001412b804b06a200b2021c5ab0e96248c58d8749052a1d4c368894712321d5447e8b4705861284293850f0d8a1c241918203003615cc19b80510b42082c284814504ba09040dc403f847e0904305401b85fe006a01bc0490b561d5430f805314c21d2c4918749128e246401b82910d4e1a943628323014a13e417f83a7049a182201bcb1b11fa2d1c16184a10a561b143858323040615cc27c4017846a024c00b402d8ad6080a004c0e3001100ae36083c70115009603c80888007000c3d3402381be01ca00fc2ef093d003e0358075004e00d417a838307ea25e40f588de80070ae400780db0572003c00182cd0b5a1d4436787530e2e1d543a4802f0a4a021c2ee85df10d21e2c2968039088e0a54215807f0bb5003e0018019001e031c068872d011a1c84062809b022a16b43a886cf0d82019417d870110aa2bec52085690366045a007c00317160064164802f011a003c2d687490eaa1d4437c86cf003e029c3d082e9005a058414a83d10046296c2ed40238b5a1d2437c87a10e96241c3aa86830ea6111c06a815507262f5428a81d3065622a44bd809d02ca27fc2f784c8803f0b2400c800f0b5a1d4436787550e922b5c0b0801f0a5a01e423e85ad0ea21b3c3a4879511020a540b4401f805e01d4360850b0b5a1d2c48380190bc201942238aff0726007c01280d502aa008a012c02f0bc2111c2d6874b120e0f6417a8025031a19fc02c40238b5a1d243aa81610ea21b3c34188090f2a304c14a89ff07a214540c7860d0a8a176a00fc02f0bc201d402783810315003e04682b911121e741bb87cd0b621d243aa87530ea20a540b086d10e2e1b3c007852d005600dc021842b0bb5003e15c880d0f3a00bc2f08065088e229c00786ee803301ec01f80210496008c0df8060801f0594033400380060ae41bb805701e5000e001852d001e16b43a886cf00f211f4459400f800614b400740038156099c2d687510d9e1d4c36887550d06213c360806f0006006400f80211031000e0358003007e0192037c0750112026403788b3004a206417a8076815703f402bca910a8601d404c8056801304a40b8815701ea024c004407980ea01ac10a406f834201e201cc02b006e13da016c06f0ffd003601680390019029e1ce87bc814b16c40298c08803322cc3a886cf0ea61b443aa868300ea02341d188df0d82007c40c807b00f2006401a40118252004200ec01d02e9000e0d8800280bf007402f40198032000a036c06d0005028e00e8152809f013c001409f803a0cfa04ec417000502665898002812f068c00140958386000a047c13b0005022e0e58002805f00bc00140298052000a044c133000502160fc8002810706a4001408189f6000a03dc2a5000501e6221800280eb04640014073871e000a038c5fd000501ae14e800280cb0d9c00140638676000a030c38d00050176207800280b70a24001405983ce000a02bc8970005008e011800280ab1dc4001404d803a) (q (ReplayFast.packedGroup 2 0x1f40108033003d0016000808f05c6018c03a82650b7a01f4001c0c505de00ea000c7a7000201b415c80010062091c2d1825300fa02440c6817b00b2045412785ad0b961d540e38683176100063d380030002001400482b9059a00bc04380db10d21e2c2d587490ea224644a386cf000e21b400588511322) (ReplayFast.packedGroup 1 0x50002018c43889b700ea246c03e803300050016002800105c6018c15c807500e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2375156 : (runProg 6 (evenMask 217) (s2375156,get4 s2375156 0) p2375156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h24 h28 h44 h51 h52 h56 h58 h59 h61 h63 h64 h74 h81 h90 h92 h94 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2375156 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3983,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1097 u24 24),Z2250,Z3318⟩,⟨⟨(R u7 Z304 7),Z4079,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1495 u94 94),Z2383,Z3514⟩,⟨Z543,Z1728,Z2676,Z3733⟩,⟨Z807,(R u101 Z1936 101),(R u57 Z2928 57),Z3901⟩⟩,⟨⟨⟨(R Z61 u10 10),Z4003,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u71 Z1163 71),Z2268,Z3351⟩,⟨⟨(R u7 Z336 7),Z4099,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u63 Z1557 63),Z2439,Z3591⟩,⟨(R (R Z621 u5 5) u14 14),(R Z1788 u51 51),(R u101 Z2729 101),Z3773⟩,⟨(R u90 Z901 90),(R u56 Z2025 56),(R u121 Z3039 121),Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4040,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1251 57),(R u101 Z2313 101),Z3427⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4121,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1590,Z2488,Z3635⟩,⟨(R u7 Z720 7),Z1865,(R u56 Z2767 56),Z3833⟩,⟨Z961,(R u57 Z2083 57),(R u121 Z3136 121),Z3945⟩⟩,⟨⟨⟨Z186,Z4059,Z186,Z186⟩,(R (R Z1366 u28 28) u59 59),Z2361,Z3473⟩,⟨⟨Z496,(R Z4148 u51 51),Z496,Z496⟩,(R (R Z1658 u92 92) u94 94),Z2579,Z3674⟩,⟨Z765,(R u101 Z1898 101),(R Z2801 u120 120),Z3876⟩,⟨(R Z1020 u92 92),(R Z2164 u122 122),(R (R Z3209 u94 94) u122 122),(R Z3964 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3987,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1105,Z2255,Z3322⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4085,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1502,Z2389,Z3524⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z1734,Z2683,Z3752⟩,⟨(R u1 Z821 1),(R u101 Z1941 101),(R u121 Z2937 121),Z3908⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4008,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1172 71),Z2275,Z3384⟩,⟨⟨(R u7 Z343 7),Z4106,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1564,(R (R Z2458 u44 44) u64 64),Z3602⟩,⟨Z635,Z1814,(R u101 Z2740 101),Z3780⟩,⟨Z906,(R u56 Z2031 56),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3927⟩⟩,⟨⟨⟨Z156,Z4044,Z156,Z156⟩,(R u121 (R u90 Z1268 90) 121),Z2330,Z3434⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4129,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1606,(R u121 Z2516 121),Z3652⟩,⟨Z728,Z1869,Z2771,Z3858⟩,⟨Z970,(R u121 Z2106 121),(R u121 Z3150 121),Z3949⟩⟩,⟨⟨⟨Z190,Z4065,Z190,Z190⟩,(R Z1390 u92 92),Z2370,Z3491⟩,⟨⟨Z503,(R Z4159 u51 51),Z503,Z503⟩,(R u37 (R u1 Z1677 1) 37),(R Z2591 u122 122),Z3696⟩,⟨Z778,Z1905,Z2806,Z3880⟩,⟨Z1027,(R (R Z2191 u44 44) u59 59),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z3968 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1127 u94 94),Z2259,Z3327⟩,⟨⟨(R u71 Z322 71),Z4089,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1521 u14 14) u26 26),(R u63 Z2398 63),Z3534⟩,⟨(R u74 Z573 74),Z1752,Z2693,Z3758⟩,⟨Z868,(R u37 (R u7 Z1974 7) 37),(R u121 Z2941 121),Z3913⟩⟩,⟨⟨⟨Z88,(R Z4012 u51 51),Z88,Z88⟩,Z1213,(R u37 Z2285 37),Z3390⟩,⟨⟨(R u71 Z366 71),Z4111,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u63 Z1569 63),Z2471,Z3615⟩,⟨(R u74 Z685 74),Z1831,(R u56 Z2755 56),Z3811⟩,⟨(R Z913 u81 81),(R Z2060 u120 120),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3934⟩⟩,⟨⟨⟨Z160,Z4050,Z160,Z160⟩,(R u121 Z1280 121),Z2341,Z3443⟩,⟨⟨(R u90 (R u74 Z480 74) 90),(R Z4135 u51 51),(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R (R Z1629 u28 28) u64 64),Z2551,Z3658⟩,⟨(R u71 Z742 71),(R u37 Z1885 37),Z2784,Z3862⟩,⟨(R (R Z993 u24 24) u52 52),(R (R Z2138 u44 44) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3953⟩⟩,⟨⟨⟨Z266,Z4069,Z266,Z266⟩,Z1447,Z2375,Z3501⟩,⟨Z519,(R u101 (R u65 Z1703 65) 101),Z2630,Z3710⟩,⟨Z787,(R u37 Z1910 37),(R (R Z2856 u120 120) u127 127),Z3885⟩,⟨(R Z1044 u5 5),Z2198,Z3303,(R Z3972 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3997,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1148 7),Z2264,Z3333⟩,⟨⟨(R u71 Z331 71),(R Z4093 u51 51),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1553,(R Z2432 u127 127),Z3577⟩,⟨Z599,Z1758,(R u37 Z2710 37),Z3763⟩,⟨Z880,(R u101 (R u71 Z2000 71) 101),(R (R u121 Z2945 121) u122 122),Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4035,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1231 u120 120),(R u101 Z2304 101),Z3403⟩,⟨⟨Z387,Z4117,Z387,Z387⟩,Z1581,Z2484,Z3619⟩,⟨(R u7 Z710 7),(R (R Z1844 u44 44) u52 52),Z2762,Z3828⟩,⟨(R Z940 u51 51),(R u57 Z2070 57),(R (R Z3100 u92 92) u122 122),Z3940⟩⟩,⟨⟨⟨Z182,Z4055,Z182,Z182⟩,Z1358,(R Z2353 u14 14),Z3460⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4141,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R (R Z1653 u92 92) u94 94),(R (R Z2565 u52 52) u58 58),Z3665⟩,⟨(R u71 Z749 71),(R u101 Z1891 101),Z2797,Z3868⟩,⟨Z997,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3186,Z3958⟩⟩,⟨⟨⟨Z293,Z4073,Z293,Z293⟩,(R Z1471 u61 61),Z2379,Z3508⟩,⟨Z535,Z1724,Z2644,Z3716⟩,⟨Z800,Z1931,(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),(R Z3897 u14 14)⟩,⟨Z1058,Z2219,(R (R Z3312 u120 120) u127 127),(R Z3977 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3984,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1099 u24 24),Z2251,Z3319⟩,⟨⟨(R u7 Z305 7),Z4080,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1496 u94 94),(R u63 Z2385 63),Z3515⟩,⟨Z546,Z1729,Z2677,Z3742⟩,⟨Z810,(R u101 Z1937 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3902⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4004,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u71 Z1165 71),Z2269,Z3359⟩,⟨⟨(R u7 Z338 7),Z4100,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u63 Z1560 63),Z2444,Z3598⟩,⟨(R (R Z623 u5 5) u14 14),(R Z1791 u51 51),(R u101 Z2732 101),Z3774⟩,⟨Z903,(R u56 Z2028 56),(R u121 Z3040 121),Z3924⟩⟩,⟨⟨⟨Z141,Z4041,Z141,Z141⟩,(R u57 Z1253 57),(R u101 Z2317 101),Z3430⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4122 u51 51),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1591,(R u57 Z2493 57),Z3644⟩,⟨(R u7 Z722 7),Z1866,(R u56 Z2768 56),Z3835⟩,⟨(R Z964 u81 81),Z2086,(R u121 Z3137 121),Z3946⟩⟩,⟨⟨⟨Z187,(R Z4060 u51 51),Z187,Z187⟩,Z1384,Z2365,Z3475⟩,⟨⟨Z497,Z4151,Z497,Z497⟩,Z1659,Z2580,Z3689⟩,⟨Z775,(R u101 Z1899 101),(R Z2802 u120 120),Z3877⟩,⟨(R Z1021 u92 92),Z2170,(R (R Z3210 u94 94) u122 122),(R Z3965 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3989,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1112,Z2256,Z3323⟩,⟨⟨(R u71 Z319 71),Z4086,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1504,(R u63 Z2392 63),Z3525⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z1735,Z2687,Z3754⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1962 7) 37),(R u121 Z2938 121),Z3909⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4009,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u71 Z1174 71),Z2276,Z3385⟩,⟨⟨(R Z360 u24 24),Z4107,(R Z360 u24 24),(R Z360 u24 24)⟩,Z1565,(R (R Z2460 u44 44) u64 64),Z3603⟩,⟨Z644,Z1817,(R u101 Z2742 101),Z3801⟩,⟨(R u90 Z907 90),Z2033,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3928⟩⟩,⟨⟨⟨Z157,(R Z4045 u51 51),Z157,Z157⟩,(R u121 (R u90 Z1271 90) 121),Z2332,Z3436⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4132,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1609,(R u121 Z2519 121),Z3653⟩,⟨(R u71 Z733 71),(R u37 Z1876 37),Z2772,Z3859⟩,⟨Z973,Z2112,(R Z3155 u127 127),Z3950⟩⟩,⟨⟨⟨Z247,Z4066,Z247,Z247⟩,(R Z1391 u92 92),Z2371,Z3495⟩,⟨⟨Z509,(R Z4160 u51 51),Z509,Z509⟩,(R u37 (R u1 Z1678 1) 37),(R Z2592 u122 122),Z3703⟩,⟨(R Z779 u14 14),(R u37 Z1906 37),(R u63 (R u56 Z2808 56) 63),Z3881⟩,⟨Z1028,(R (R Z2193 u44 44) u59 59),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z3969 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3993,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1128 u94 94),Z2260,Z3328⟩,⟨⟨(R u71 Z327 71),Z4090,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1523 u14 14) u26 26),(R u63 Z2401 63),Z3572⟩,⟨Z581,Z1753,(R Z2696 u120 120),Z3759⟩,⟨Z871,(R u101 (R u71 Z1988 71) 101),(R u121 Z2942 121),Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4014,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1219,(R u37 Z2287 37),Z3395⟩,⟨⟨(R u71 Z367 71),Z4112,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u63 Z1571 63),Z2474,Z3616⟩,⟨(R u74 Z691 74),(R (R Z1839 u44 44) u52 52),(R u56 Z2757 56),Z3823⟩,⟨Z917,(R Z2061 u120 120),Z3084,Z3935⟩⟩,⟨⟨⟨Z161,Z4051,Z161,Z161⟩,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z2343,Z3445⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4137,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R (R (R Z1631 u24 24) u28 28) u64 64),Z2560,Z3660⟩,⟨(R u71 Z745 71),(R u37 (R Z1888 u5 5) 37),Z2786,Z3863⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3954⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4070,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1449,Z2376,Z3503⟩,⟨Z523,(R u101 (R u65 Z1704 65) 101),Z2641,Z3712⟩,⟨Z794,(R u37 Z1911 37),(R u56 Z2862 56),Z3886⟩,⟨(R Z1046 u5 5),Z2205,Z3306,(R Z3973 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4000,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1149 7),Z2265,Z3335⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4094 u51 51),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1554,(R Z2434 u127 127),Z3578⟩,⟨Z615,Z1760,(R u37 Z2712 37),Z3764⟩,⟨Z883,Z2011,(R u121 Z3027 121),Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4036,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1232 u120 120),(R u101 Z2307 101),Z3408⟩,⟨⟨(R u1 Z398 1),Z4118,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1582,Z2485,Z3620⟩,⟨(R u7 Z713 7),Z1852,(R u56 Z2764 56),Z3829⟩,⟨(R Z943 u51 51),(R u57 Z2074 57),(R (R Z3101 u92 92) u122 122),Z3941⟩⟩,⟨⟨⟨Z183,Z4056,Z183,Z183⟩,(R (R Z1363 u28 28) u59 59),(R Z2354 u14 14),Z3467⟩,⟨⟨(R u74 Z488 74),(R Z4142 u51 51),(R u74 Z488 74),(R u74 Z488 74)⟩,(R (R Z1654 u92 92) u94 94),(R Z2566 u58 58),Z3666⟩,⟨(R u71 Z751 71),(R u101 Z1892 101),Z2798,Z3873⟩,⟨Z1000,Z2145,Z3192,(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4074 u51 51),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1472 u61 61),Z2380,Z3509⟩,⟨Z538,Z1725,Z2645,Z3718⟩,⟨Z802,(R u101 Z1932 101),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),(R Z3898 u14 14)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2220,(R (R Z3314 u120 120) u127 127),(R Z3978 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3985,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1102 u24 24),Z2252,Z3320⟩,⟨⟨(R u7 Z314 7),Z4083,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1497 u94 94),Z2386,Z3519⟩,⟨Z551,Z1730,Z2681,Z3746⟩,⟨(R u1 Z814 1),(R u101 Z1938 101),(R u121 Z2935 121),Z3905⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4005,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1167 71),Z2271,Z3372⟩,⟨⟨(R u7 Z339 7),Z4103,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u63 Z1562 63),Z2450,Z3599⟩,⟨Z628,Z1799,(R u101 Z2736 101),Z3776⟩,⟨(R u90 Z904 90),Z2029,(R u121 Z3041 121),Z3925⟩⟩,⟨⟨⟨Z153,Z4042,Z153,Z153⟩,(R u57 Z1254 57),Z2325,Z3432⟩,⟨⟨(R u65 Z424 65),Z4127,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1603 u127 127),(R u57 Z2497 57),Z3645⟩,⟨(R u7 Z723 7),Z1867,(R u56 Z2769 56),Z3841⟩,⟨(R Z966 u81 81),(R u121 Z2093 121),(R u121 Z3138 121),Z3947⟩⟩,⟨⟨⟨Z188,Z4062,Z188,Z188⟩,(R Z1388 u92 92),Z2367,Z3488⟩,⟨⟨Z499,(R Z4153 u51 51),Z499,Z499⟩,(R u37 (R u1 Z1666 1) 37),(R Z2588 u122 122),Z3690⟩,⟨Z776,(R u101 Z1901 101),(R Z2803 u120 120),Z3878⟩,⟨(R Z1022 u92 92),Z2185,(R u63 Z3231 63),(R Z3966 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1115,Z2257,Z3324⟩,⟨⟨(R u71 Z320 71),Z4087,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1509,(R u63 Z2394 63),Z3528⟩,⟨(R (R Z571 u28 28) u44 44),Z1749,Z2688,Z3756⟩,⟨Z864,(R u37 (R u7 Z1971 7) 37),(R u121 Z2939 121),Z3910⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4010,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u71 Z1175 71),(R u37 Z2278 37),Z3386⟩,⟨⟨(R u71 Z363 71),Z4108,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u63 Z1566 63),(R (R Z2461 u44 44) u64 64),Z3613⟩,⟨(R Z647 u69 69),Z1818,Z2753,Z3803⟩,⟨(R u90 Z908 90),Z2048,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3930 u51 51)⟩⟩,⟨⟨⟨Z158,Z4047,Z158,Z158⟩,(R u121 Z1274 121),Z2335,Z3437⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4133,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R (R Z1627 u24 24) u28 28),(R u121 Z2525 121),Z3654⟩,⟨(R u71 Z736 71),(R u37 Z1880 37),Z2773,Z3860⟩,⟨(R (R Z991 u24 24) u28 28),Z2117,Z3158,Z3951⟩⟩,⟨⟨⟨Z259,Z4067,Z259,Z259⟩,(R Z1392 u92 92),Z2372,Z3496⟩,⟨⟨Z512,Z4165,Z512,Z512⟩,(R u101 (R u65 Z1692 65) 101),(R Z2593 u122 122),Z3707⟩,⟨(R Z780 u14 14),(R u37 Z1907 37),(R u56 Z2810 56),Z3882⟩,⟨Z1030,(R (R Z2194 u44 44) u59 59),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z3970 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3994 u51 51),Z35,Z35⟩,(R u7 Z1145 7),Z2261,Z3331⟩,⟨⟨(R u71 Z328 71),Z4091,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1525 u14 14) u26 26),Z2404,Z3574⟩,⟨(R u74 Z583 74),Z1754,Z2700,Z3760⟩,⟨Z876,(R u101 (R u71 Z1997 71) 101),(R u121 Z2943 121),Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4015,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1222,(R u37 Z2291 37),Z3397⟩,⟨⟨(R u71 Z368 71),Z4114,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u63 Z1572 63),Z2480,Z3617⟩,⟨(R Z702 u94 94),(R (R Z1842 u44 44) u52 52),Z2758,Z3826⟩,⟨Z919,Z2064,Z3095,Z3936⟩⟩,⟨⟨⟨Z163,Z4052,Z163,Z163⟩,Z1341,Z2346,Z3446⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4138,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R (R (R Z1632 u24 24) u28 28) u64 64),(R (R Z2562 u52 52) u58 58),Z3661⟩,⟨(R u71 Z746 71),(R u101 Z1889 101),Z2788,Z3864⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z3955 u51 51)⟩⟩,⟨⟨⟨Z287,Z4071,Z287,Z287⟩,(R Z1469 u61 61),Z2377,Z3505⟩,⟨Z525,Z1712,Z2642,Z3713⟩,⟨Z796,(R u37 Z1912 37),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3895⟩,⟨(R Z1049 u5 5),Z2217,Z3309,(R Z3974 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4001,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1158 71),Z2266,Z3337⟩,⟨⟨Z334,Z4097,Z334,Z334⟩,Z1555,Z2435,Z3579⟩,⟨Z618,Z1763,(R u37 Z2716 37),Z3767⟩,⟨(R Z885 u26 26),Z2022,(R u121 Z3028 121),Z3921⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4037,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1248 57),(R u101 Z2310 101),Z3424⟩,⟨⟨(R Z410 u10 10),Z4119,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1584,Z2486,Z3632⟩,⟨(R u7 Z714 7),Z1861,(R u56 Z2765 56),Z3830⟩,⟨Z948,(R u57 Z2076 57),(R (R Z3102 u92 92) u122 122),Z3943⟩⟩,⟨⟨⟨Z184,Z4057,Z184,Z184⟩,(R (R Z1364 u28 28) u59 59),Z2358,Z3469⟩,⟨⟨Z493,Z4144,Z493,Z493⟩,(R (R Z1655 u92 92) u94 94),(R (R Z2567 u52 52) u58 58),Z3668⟩,⟨Z758,(R u101 Z1895 101),Z2799,Z3874⟩,⟨(R Z1017 u92 92),(R u74 Z2156 74),(R (R Z3206 u94 94) u122 122),(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4076,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1473 u61 61),Z2381,Z3510⟩,⟨Z540,Z1726,Z2646,Z3719⟩,⟨Z803,(R u101 Z1933 101),(R u57 Z2926 57),Z3899⟩,⟨Z1076,Z2221,(R (R Z3315 u120 120) u127 127),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3986,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1103,Z2254,Z3321⟩,⟨⟨(R u7 Z316 7),Z4084,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1498 u94 94),(R u63 Z2388 63),Z3522⟩,⟨(R (R Z567 u10 10) u28 28),Z1732,Z2682,Z3750⟩,⟨(R u1 Z817 1),(R u101 Z1939 101),(R u121 Z2936 121),Z3906⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4006,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1169 71),Z2272,Z3382⟩,⟨⟨(R u7 Z341 7),Z4105,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u63 Z1563 63),(R (R Z2456 u44 44) u64 64),Z3601⟩,⟨Z631,Z1813,(R u101 Z2738 101),Z3778⟩,⟨(R u90 Z905 90),(R u56 Z2030 56),Z3052,Z3926⟩⟩,⟨⟨⟨Z155,Z4043,Z155,Z155⟩,(R u121 (R u90 Z1265 90) 121),Z2329,Z3433⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4128,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R Z1605 u127 127),(R Z2511 u51 51),Z3651⟩,⟨(R u7 Z725 7),Z1868,Z2770,Z3854⟩,⟨(R Z969 u81 81),(R u121 Z2102 121),(R u121 Z3149 121),Z3948⟩⟩,⟨⟨⟨Z189,Z4063,Z189,Z189⟩,(R Z1389 u92 92),Z2369,Z3489⟩,⟨⟨Z500,Z4156,Z500,Z500⟩,(R u37 (R u1 Z1672 1) 37),(R Z2589 u122 122),Z3691⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),(R Z2805 u120 120),Z3879⟩,⟨Z1023,Z2188,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z3967 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3991,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1126 u94 94),Z2258,Z3325⟩,⟨⟨(R u71 Z321 71),Z4088,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1515,Z2395,Z3531⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z1750,Z2689,Z3757⟩,⟨Z865,(R u37 (R u7 Z1973 7) 37),(R u121 Z2940 121),Z3912⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4011,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1210,(R u37 Z2281 37),Z3388⟩,⟨⟨(R u71 Z365 71),(R Z4109 u51 51),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u63 Z1568 63),Z2469,Z3614⟩,⟨(R Z651 u69 69),Z1819,(R u56 Z2754 56),Z3805⟩,⟨(R u90 Z910 90),Z2055,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3933⟩⟩,⟨⟨⟨Z159,Z4048,Z159,Z159⟩,(R u121 Z1277 121),Z2340,Z3439⟩,⟨⟨(R u74 Z479 74),Z4134,(R u74 Z479 74),(R u74 Z479 74)⟩,(R (R (R Z1628 u24 24) u28 28) u64 64),Z2541,Z3656⟩,⟨(R u71 Z739 71),(R u37 Z1883 37),Z2778,Z3861⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z2122,Z3178,Z3952⟩⟩,⟨⟨⟨Z263,Z4068,Z263,Z263⟩,Z1393,Z2374,Z3500⟩,⟨Z515,(R u101 (R u65 Z1698 65) 101),Z2624,Z3708⟩,⟨(R Z782 u14 14),(R u37 Z1908 37),(R u63 (R u56 Z2815 56) 63),Z3883⟩,⟨Z1032,(R (R Z2195 u44 44) u59 59),Z3302,(R Z3971 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3996,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1146 7),Z2263,Z3332⟩,⟨⟨(R u71 Z330 71),Z4092,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1526 u14 14) u26 26),Z2415,Z3575⟩,⟨(R Z597 u92 92),Z1755,(R u37 Z2703 37),Z3762⟩,⟨Z877,(R u101 (R u71 Z1999 71) 101),(R u121 Z2944 121),Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4034,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1225,(R Z2299 u61 61),Z3401⟩,⟨⟨(R u71 Z370 71),Z4115,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1580,Z2483,Z3618⟩,⟨(R u7 Z707 7),(R (R Z1843 u44 44) u52 52),Z2760,Z3827⟩,⟨Z922,(R u57 Z2067 57),(R Z3099 u122 122),(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z164,Z4053,Z164,Z164⟩,Z1353,(R Z2351 u14 14),Z3449⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4140,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1642,(R (R Z2563 u52 52) u58 58),Z3663⟩,⟨(R u71 Z748 71),(R u101 Z1890 101),Z2796,Z3866⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R (R Z2142 u10 10) u58 58),(R (R Z3184 u58 58) u64 64),Z3957⟩⟩,⟨⟨⟨Z290,Z4072,Z290,Z290⟩,(R Z1470 u61 61),Z2378,Z3506⟩,⟨Z529,Z1723,Z2643,Z3715⟩,⟨Z798,(R u37 Z1913 37),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z3896⟩,⟨Z1051,Z2218,(R (R Z3311 u120 120) u127 127),(R (R Z3975 u14 14) u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4002,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1161 71),Z2267,Z3339⟩,⟨⟨(R u7 Z335 7),Z4098,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1556,Z2437,Z3589⟩,⟨(R (R Z620 u5 5) u14 14),Z1765,(R Z2722 u61 61),Z3769⟩,⟨(R Z889 u26 26),(R u56 Z2023 56),(R u121 Z3029 121),Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4038,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1250 57),(R u101 Z2311 101),Z3425⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4120,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1585,Z2487,Z3633⟩,⟨(R u7 Z716 7),Z1863,(R u56 Z2766 56),Z3832⟩,⟨Z952,(R u57 Z2080 57),(R (R Z3104 u92 92) u122 122),Z3944⟩⟩,⟨⟨⟨Z185,Z4058,Z185,Z185⟩,(R (R Z1365 u28 28) u59 59),Z2359,Z3470⟩,⟨⟨Z494,Z4145,Z494,Z494⟩,(R Z1657 u92 92),Z2573,Z3670⟩,⟨Z764,(R u101 Z1896 101),(R Z2800 u120 120),Z3875⟩,⟨(R Z1018 u92 92),(R u74 Z2161 74),(R (R Z3207 u94 94) u122 122),(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4077,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1494 u94 94),Z2382,Z3512⟩,⟨Z541,Z1727,Z2675,Z3722⟩,⟨Z804,(R u101 Z1934 101),(R u57 Z2927 57),Z3900⟩,⟨Z1095,Z2222,Z3317,Z3982⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2375156 ok2375156)
